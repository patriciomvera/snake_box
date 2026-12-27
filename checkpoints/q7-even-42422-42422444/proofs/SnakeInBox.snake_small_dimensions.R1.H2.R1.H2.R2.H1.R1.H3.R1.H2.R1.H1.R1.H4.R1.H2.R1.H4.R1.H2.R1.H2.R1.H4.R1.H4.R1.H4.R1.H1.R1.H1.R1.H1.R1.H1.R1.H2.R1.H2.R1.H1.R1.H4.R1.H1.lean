import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s25831 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125356808634426) (lf 286725) (lf 286725)) (node (lf 103915460059277) (lf 7969786148149640167432) (lf 103915460059277) (lf 103915460059277)) (lf 1679437) (lf 8523817079)) (node (node (lf 1695889) (lf 9150611981338590085174) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 999900281742016524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 679955) (lf 3219847)) (node (node (lf 10404224882845128286226) (lf 1103492968507588616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691405471) (lf 7674755344256643710998) (lf 106115691405471) (lf 106115691405471)) (lf 7181492323) (lf 3244351)) (node (node (lf 15235113123) (lf 134705745100848) (lf 15235113123) (lf 15235113123)) (node (lf 1026930679425286276) (lf 909834889216999492) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1630361895557480490) (lf 3473785))) (node (node (node (lf 1409392645) (lf 139651667968076) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 7969876220142187741192) (lf 4228259887) (lf 4228259887)) (lf 130306155323533) (lf 206716307161176)) (node (node (lf 1187977) (lf 9150639005135377612858) (lf 1187977) (lf 1187977)) (node (lf 9076626847213796245654) (lf 7305658332095684329492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66526963769417) (lf 3195149)) (node (node (lf 10537361549) (lf 1103473178103300116) (lf 10537361549) (lf 10537361549)) (node (lf 9371810785588483047582) (lf 1044931881579446308) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1603336999258325028) (lf 3227975)) (node (node (lf 56628540203047) (lf 1103500669115629636) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 999917876880851032) (lf 48933166964805) (lf 48933166964805)) (lf 15906676909) (lf 139648446742556))) (node (node (node (lf 1122313) (lf 139654620758136) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 6272559594774731063308) (lf 16040452263) (lf 16040452263)) (lf 7449731143) (lf 2007277)) (node (node (lf 12013723795) (lf 123158993305676) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 1071957876316946452) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14094516378) (lf 3326235)) (node (node (lf 1826975) (lf 1103478676735262756) (lf 1826975) (lf 1826975)) (node (lf 141300197695665) (lf 1071957877524906022) (lf 141300197695665) (lf 141300197695665)) (lf 128108608643239) (lf 3342687)) (node (node (lf 58827831877675) (lf 1103512765085892696) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107668906183) (lf 7969930296323065118788) (lf 128107668906183) (lf 128107668906183)) (lf 140203773485263) (lf 109961632350236))) (node (node (node (lf 95118293049477) (lf 8486529189186280128556) (lf 95118293049477) (lf 95118293049477)) (node (lf 483379) (lf 7453160222693544607756) (lf 483379) (lf 483379)) (lf 6510223437) (lf 140203773386943)) (node (node (lf 3691241495) (lf 139653412798566) (lf 3691241495) (lf 3691241495)) (node (lf 12684992669) (lf 6494019608349008805910) (lf 12684992669) (lf 12684992669)) (lf 1843297) (lf 3457325)) (node (node (lf 123158188507292) (lf 1103496269055787046) (lf 123158188507292) (lf 123158188507292)) (node (lf 14161633475) (lf 1071957878195994672) (lf 14161633475) (lf 14161633475)) (lf 136904835916005) (lf 3342703)) (node (node (lf 1053944579064422562) (lf 6272568599774962565128) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560262138234951729288) (lf 974899) (lf 123156845821996)))) (node (node (node (node (lf 1204357) (lf 112163071557696) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 891813890416492552) (lf 130304007577741) (lf 130304007577741)) (lf 5167996997) (lf 8523800679)) (node (node (lf 113261375897744) (lf 105565599039546) (lf 113261375897744) (lf 113261375897744)) (node (lf 101717107957911) (lf 828744804740546580) (lf 101717107957911) (lf 101717107957911)) (lf 6376071191) (lf 3318163)) (node (node (lf 10671595675) (lf 134705744773128) (lf 10671595675) (lf 10671595675)) (node (lf 140200686117023) (lf 828753601236353050) (lf 140200686117023) (lf 140200686117023)) (lf 15369789635) (lf 3408193)) (node (node (lf 6778363941) (lf 134703731900490) (lf 6778363941) (lf 6778363941)) (node (lf 6912811079) (lf 1071964475802632260) (lf 6912811079) (lf 6912811079)) (lf 131407411962027) (lf 3219847))) (node (node (node (lf 4630814725) (lf 1917034) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 7969885227341442498568) (lf 7449468971) (lf 7449468971)) (lf 1062963875027697804) (lf 136905775456473)) (node (node (lf 1712273) (lf 123158187999296) (lf 1712273) (lf 1712273)) (node (lf 12886417590) (lf 7969759133148945661972) (lf 12886417590) (lf 12886417590)) (lf 136354476007624) (lf 3162383)) (node (node (lf 12684861581) (lf 1103490770289606676) (lf 12684861581) (lf 12684861581)) (node (lf 21475369022) (lf 972878685588357156) (lf 21475369022) (lf 21475369022)) (lf 130307497435301) (lf 3195211)) (node (node (lf 1324114369164197927) (lf 1103496271203270726) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 48933166964745) (lf 130857454469230) (lf 48933166964745) (lf 48933166964745)) (lf 7449960551) (lf 8633850931400998748188))) (node (node (node (lf 9664798852) (lf 102266124582956) (lf 9664798852) (lf 9664798852)) (node (lf 4362477613) (lf 7231790286609372577804) (lf 4362477613) (lf 4362477613)) (lf 14966989007) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 9150621000632472748108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 7674737328758622568468) (lf 105015911211163) (lf 105015911211163)) (lf 630813) (lf 3211559)) (node (node (lf 12819095703) (lf 1103492970386636836) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 7969786166841337839658) (lf 1597507) (lf 1597507)) (lf 135805324288199) (lf 3457381)) (node (node (lf 102816082665643) (lf 6051162634893771505672) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035269) (lf 8781623064364780814404) (lf 128107132035269) (lf 128107132035269)) (lf 1144045712696983758) (lf 126454307012636))) (node (node (node (lf 774704907479523460) (lf 7527136373262611120182) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282388627) (lf 828753600296828940) (lf 12282388627) (lf 12282388627)) (lf 123709085573321) (lf 1153061708313116862)) (node (node (lf 100066162565266) (lf 9371981940512506298464) (lf 100066162565266) (lf 100066162565266)) (node (lf 35738356244511) (lf 855785094336987158) (lf 35738356244511) (lf 35738356244511)) (lf 123710025179345) (lf 3244337)) (node (node (lf 1335331) (lf 1103512761730449446) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 7969885249331675054128) (lf 55530505183301) (lf 55530505183301)) (lf 1117020816129425608) (lf 3457393)) (node (node (lf 24741897609229) (lf 828747002958528520) (lf 24741897609229) (lf 24741897609229)) (lf 12175328513094859710530) (lf 2007267) (lf 136350985551916)))) (node (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 127555697967112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912724082885) (lf 974903)) (node (node (lf 5435957261) (lf 112162668904506) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 7674521155976508391444) (lf 135802102669479) (lf 135802102669479)) (lf 7986733127) (lf 3514795)) (node (node (lf 12550660251) (lf 1103478675124649996) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866543) (lf 999900282681540634) (lf 140200551866543) (lf 140200551866543)) (lf 15504007331) (lf 3547567)) (node (node (lf 125905692565637) (lf 16443572408) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486173379) (lf 127556637884486) (lf 127007486173379) (lf 127007486173379)) (lf 1071986469458690218) (lf 3408255))) (node (node (node (lf 13221568645) (lf 128657893703776) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 7969930263337716285448) (lf 11879702699) (lf 11879702699)) (lf 5436465227) (lf 9445854497302812360920)) (node (node (lf 1812111379) (lf 136352327729216) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 855785094202769428) (lf 136352328261814) (lf 136352328261814)) (lf 136354476007624) (lf 3293455)) (node (node (lf 4228112411) (lf 1103512760522489876) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 855785095410728998) (lf 106115691389105) (lf 106115691389105)) (lf 9003074083391570215076) (lf 3342667)) (node (node (lf 127005875298467) (lf 1103512763877933126) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 8191246185913173721150) (lf 48933703852041) (lf 48933703852041)) (lf 7449927727) (lf 100066027552796))) (node (node (node (lf 13422952585) (lf 112161729380396) (lf 13422952585) (lf 13422952585)) (node (lf 864788446912544912) (lf 7969660049559096819724) (lf 864788446912544912) (lf 864788446912544912)) (lf 16040714443) (lf 1720444884563509310)) (node (node (lf 237589) (lf 128657893703776) (lf 237589) (lf 237589)) (node (lf 855787295844155546) (lf 7969903248337021779988) (lf 855787295844155546) (lf 855787295844155546)) (lf 15101321423) (lf 3162411)) (node (node (lf 15100797085) (lf 134705745002532) (lf 15100797085) (lf 15100797085)) (node (lf 5033746499) (lf 7674728333653995716650) (lf 5033746499) (lf 5033746499)) (lf 131407143526567) (lf 3457383)) (node (node (lf 129205167038635) (lf 7231754255613330292744) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 1044953874094030918) (lf 128106595131529) (lf 128106595131529)) (lf 1144045712428351662) (lf 9150638988642703196188))) (node (node (node (lf 253969) (lf 123157516910646) (lf 253969) (lf 253969)) (node (lf 3422855189) (lf 828759097855049740) (lf 3422855189) (lf 3422855189)) (lf 123709085524113) (lf 17249067201)) (node (node (lf 100066162565266) (lf 1103463281693196296) (lf 100066162565266) (lf 100066162565266)) (node (lf 69823216705591) (lf 972878684648833046) (lf 69823216705591) (lf 69823216705591)) (lf 17248821471) (lf 3424565)) (node (node (lf 11208532131) (lf 1103500667370799146) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 882809992917844030) (lf 125907840311491) (lf 125907840311491)) (lf 136355080093896) (lf 3391859)) (node (node (lf 1351104630041640972) (lf 7231871349203642138632) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 13893214411) (lf 2023635) (lf 112162400469046)))) (node (node (node (node (lf 872488965) (lf 1671244) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488437388) (lf 1044939576281907208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 112713566560397) (lf 17114783975)) (node (node (lf 9731940489) (lf 125356808634426) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322647) (lf 6493992585651732906004) (lf 135802505322647) (lf 135802505322647)) (lf 794713) (lf 3227913)) (node (node (lf 15944730714125) (lf 134705744805900) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084410014100092207262) (lf 7969759141945038684196) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1876069) (lf 3293509)) (node (node (lf 1026915284114751620) (lf 1103496270666399806) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457663258823) (lf 972891881070067792) (lf 126457663258823) (lf 126457663258823)) (lf 15906726117) (lf 94568469331996))) (node (node (node (lf 11074183301) (lf 139653278580836) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 5534689831825006821388) (lf 11745452199) (lf 11745452199)) (lf 5302214727) (lf 9445854496202495295672)) (node (node (lf 10403094675) (lf 8633995070778330677320) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 936849887495585812) (lf 34638576050203) (lf 34638576050203)) (lf 14161633435) (lf 3162395)) (node (node (lf 6375858207) (lf 1103500666028621846) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 936849888703545382) (lf 106115557171377) (lf 106115557171377)) (lf 13208400242012121219142) (lf 3342673)) (node (node (lf 126456052375714) (lf 1103500669920936016) (lf 126456052375714) (lf 126456052375714)) (node (lf 110514274869385) (lf 7969885260326791331908) (lf 110514274869385) (lf 110514274869385)) (lf 110621361574202983892762670) (lf 9371783744745506291740))) (node (node (node (lf 9887797121270329483268) (lf 128654404042796) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105564995960976) (lf 6051207673089068548108) (lf 105564995960976) (lf 105564995960976)) (lf 8781650092566125297862) (lf 141304358887615)) (node (node (lf 10000416900) (lf 128658162139236) (lf 10000416900) (lf 10000416900)) (node (lf 12685107373) (lf 828747003898052630) (lf 12685107373) (lf 12685107373)) (lf 140202833862815) (lf 3309867)) (node (node (lf 15101075613) (lf 134702523793446) (lf 15101075613) (lf 15101075613)) (node (lf 15235326147) (lf 891813893100847152) (lf 15235326147) (lf 15235326147)) (lf 9076870068535266394310) (lf 3457387)) (node (node (lf 837765199746654370) (lf 6272559592575707807752) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668906121) (lf 24696963120) (lf 105564659515436))) (node (node (node (lf 647215) (lf 139650191573046) (lf 647215) (lf 647215)) (node (lf 20669825044) (lf 891813890684928012) (lf 20669825044) (lf 20669825044)) (lf 1008921229322158224) (lf 1157564758855778496)) (node (node (lf 5972860937) (lf 1103478674856214536) (lf 5972860937) (lf 5972860937)) (node (lf 96114251527134608856891438) (lf 7969849206241004863510) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 1153045214564909264) (lf 3359035)) (node (node (lf 11476983971) (lf 1103490772168654896) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 999903583229689918) (lf 125907840311429) (lf 125907840311429)) (lf 58830516477995) (lf 3375481)) (node (node (lf 130304007577771) (lf 7969759126551875895304) (lf 130304007577771) (lf 130304007577771)) (lf 15772262603) (lf 1728691) (lf 136351656640566))))) (node (node (node (node (node (lf 548869) (lf 126456320278586) (lf 548869) (lf 548869)) (node (lf 130303739125901) (lf 1044931879700398088) (lf 130303739125901) (lf 130303739125901)) (lf 44535388921925) (lf 8121147495)) (node (node (lf 1433759) (lf 9371972910223507357750) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 127555697999884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1728707) (lf 3227907)) (node (node (lf 1270031589472165906) (lf 1103496267042521096) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 140200686117051) (lf 7969903249436533407766) (lf 140200686117051) (lf 140200686117051)) (lf 7181459523) (lf 3309887)) (node (node (lf 8338730055520019054755) (lf 1103512762401538096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 936856486981271620) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131407546245323) (lf 3506553))) (node (node (node (lf 2483134469) (lf 1835104) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 1044942874816839688) (lf 7449485359) (lf 7449485359)) (lf 130305886822541) (lf 25233924214)) (node (node (lf 11879456905) (lf 7527172407557188288576) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 6494019607249497178132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8120967257) (lf 3244301)) (node (node (lf 12684861595) (lf 1103478675661520916) (lf 12684861595) (lf 12684861595)) (node (lf 9371806279240076607646) (lf 882806693040783396) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 128108474425541) (lf 3293511)) (node (node (lf 1324087980348203042) (lf 1103503967650562116) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 40136939708425) (lf 127557845844056) (lf 40136939708425) (lf 40136939708425)) (lf 15906480301) (lf 6715389547731715719196))) (node (node (node (lf 4899020805) (lf 7084369473998944649260) (lf 4899020805) (lf 4899020805)) (node (lf 16040583343) (lf 6493920523659648335884) (lf 16040583343) (lf 16040583343)) (lf 7449862223) (lf 2007229)) (node (node (lf 14161207443) (lf 128656551526476) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 7969849205141493235732) (lf 105016045559979) (lf 105016045559979)) (lf 122059885199514) (lf 3227941)) (node (node (lf 10671579287) (lf 134702523777060) (lf 10671579287) (lf 10671579287)) (node (lf 17248559289) (lf 7674728331454972461094) (lf 17248559289) (lf 17248559289)) (lf 135805726957799) (lf 3375461)) (node (node (lf 10994520702001000833058) (lf 134705745477726) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 119310502125705) (lf 1044949475913236548) (lf 119310502125705) (lf 119310502125705)) (lf 140203773485231) (lf 112160655638556))) (node (node (node (lf 112710479093893) (lf 8634103141776224976940) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 7674521151578461880332) (lf 3959873587) (lf 3959873587)) (lf 101553310987325458780586000) (lf 1153061708850118878)) (node (node (lf 253975) (lf 136355146301546) (lf 253975) (lf 253975)) (node (lf 864795044787617948) (lf 7969759134248457289750) (lf 864795044787617948) (lf 864795044787617948)) (lf 6510338129) (lf 3522861)) (node (node (lf 1008911880251736208) (lf 1103500667102363686) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15235375299) (lf 7305793455477668479024) (lf 15235375299) (lf 15235375299)) (lf 128108608659657) (lf 3375473)) (node (node (lf 1417261) (lf 828744803935240200) (lf 1417261) (lf 1417261)) (lf 8560262142083443753096) (lf 811059) (lf 125355869110316)))) (node (node (node (node (lf 1335429) (lf 1572928) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 936849886690279432) (lf 103915460010125) (lf 103915460010125)) (lf 42336231399437) (lf 1040503)) (node (node (lf 1187857) (lf 7527172404258653405242) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 7010438369321756573716) (lf 105015777091751) (lf 105015777091751)) (lf 7986683975) (lf 3350935)) (node (node (lf 102814874558611) (lf 1103512759717183496) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 891813891624452122) (lf 105015911309487) (lf 105015911309487)) (lf 15369789603) (lf 3440961)) (node (node (lf 6778298373) (lf 134704134553680) (lf 6778298373) (lf 6778298373)) (node (lf 12027736546106405347394) (lf 936857586492899398) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 131407411765419) (lf 3416479))) (node (node (node (lf 9463472261) (lf 2031736) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 1044943974328483848) (lf 4228243495) (lf 4228243495)) (lf 1062962225558880396) (lf 141303956185273)) (node (node (lf 14027202705) (lf 125357211287616) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 828759098391920660) (lf 136352328261814) (lf 136352328261814)) (lf 15034163400) (lf 3211535)) (node (node (lf 846763051944411276) (lf 1103496267847827476) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 21475369008) (lf 127555698196516) (lf 21475369008) (lf 21475369008)) (lf 9003074085041039229124) (lf 3244363)) (node (node (lf 10847144912193109418018) (lf 1103500669249847366) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933703852101) (lf 7969876249829001691198) (lf 48933703852101) (lf 48933703852101)) (lf 8523735147) (lf 9371720694350722990108))) (node (node (node (lf 109960827576452) (lf 105564659515436) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681342992) (lf 7305577262904345001996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16040730831) (lf 69826438225983)) (node (node (lf 1220629) (lf 9150639015030982262860) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 8191246162823429537812) (lf 102816351084699) (lf 102816351084699)) (lf 1826911) (lf 3227943)) (node (node (lf 14966579351) (lf 1103496268921569316) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 1044931881982099498) (lf 4765294659) (lf 4765294659)) (lf 135805324288167) (lf 3539301)) (node (node (lf 129204361732267) (lf 6272523563778688778248) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455598217) (lf 8781560015069509140550) (lf 114912455598217) (lf 114912455598217)) (lf 1144045712696983726) (lf 128653330300956))) (node (node (node (lf 918820095555379332) (lf 105565330604086) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550824099) (lf 828755799320117260) (lf 12550824099) (lf 12550824099)) (lf 123709085556937) (lf 1148553160883421374)) (node (node (lf 10604437650) (lf 9150621013826612281444) (lf 10604437650) (lf 10604437650)) (node (lf 69823350956091) (lf 891813891356016662) (lf 69823350956091) (lf 69823350956091)) (lf 15101321433) (lf 3309873)) (node (node (lf 2617548835) (lf 1103478677137915946) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 1044943977012838448) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 136355080093924) (lf 3482023)) (node (node (lf 26941055082509) (lf 6272631650169745866760) (lf 26941055082509) (lf 26941055082509)) (lf 1486246156383649867) (lf 2007251) (lf 139649520484396)))) (node (node (node (node (lf 1597603) (lf 139650862661696) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 1071957875511640072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 130306155323595) (lf 17114800375)) (node (node (lf 3288473609) (lf 8633995063081749282874) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 1044917586854330388) (lf 135802102669463) (lf 135802102669463)) (lf 6375923735) (lf 3383707)) (node (node (lf 12550627475) (lf 134702523580428) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866527) (lf 127555698114586) (lf 140200551866527) (lf 140200551866527)) (lf 15772442819) (lf 3178821)) (node (node (lf 94569074278532) (lf 134706147819630) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263121064130) (lf 1071965575314260038) (lf 113263121064130) (lf 113263121064130)) (lf 1071986469458493610) (lf 3441023))) (node (node (node (lf 10000375941) (lf 126459138850916) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 1044949471886704648) (lf 11879702695) (lf 11879702695)) (lf 5436465223) (lf 9445854497302812360888)) (node (node (lf 1812127763) (lf 139650862661696) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 882806691967041556) (lf 16644571321) (lf 16644571321)) (lf 14967005387) (lf 3326223)) (node (node (lf 6375596059) (lf 1103472078725873686) (lf 6375596059) (lf 6375596059)) (node (lf 12953575609) (lf 882806693175001126) (lf 12953575609) (lf 12953575609)) (lf 9003074085041038983332) (lf 3178833)) (node (node (lf 127005875364007) (lf 1103496271471706186) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 1044949475510583358) (lf 114912455614661) (lf 114912455614661)) (lf 8523735087) (lf 9371765730346996776988))) (node (node (node (lf 1155085) (lf 9150503889449974857772) (lf 1155085) (lf 1155085)) (node (lf 105564995961004) (lf 8191020978444014092300) (lf 105564995961004) (lf 105564995961004)) (lf 14966972615) (lf 1720444884026638398)) (node (node (lf 85771907383428) (lf 136354475212896) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 8191291198819703324692) (lf 846779546229620890) (lf 846779546229620890)) (lf 17114603743) (lf 3195179)) (node (node (lf 15101075615) (lf 1103512761596231716) (lf 15101075615) (lf 15101075615)) (node (lf 13356277955) (lf 7969876238833885413418) (lf 13356277955) (lf 13356277955)) (lf 135805726941383) (lf 3359083)) (node (node (lf 102816082649251) (lf 7453115184498247565320) (lf 102816082649251) (lf 102816082649251)) (node (lf 128107668971721) (lf 1044953874765119568) (lf 128107668971721) (lf 128107668971721)) (lf 9372022478413690945710) (lf 9372062967922403770396))) (node (node (node (lf 647185) (lf 125356540198966) (lf 647185) (lf 647185)) (node (lf 20669939748) (lf 7969786150348663422988) (lf 20669939748) (lf 20669939748)) (lf 1008921229322191048) (lf 17249018081)) (node (node (lf 1543675913) (lf 1103464381204840456) (lf 1543675913) (lf 1543675913)) (node (lf 69823216705567) (lf 999900282413105174) (lf 69823216705567) (lf 69823216705567)) (lf 15101272273) (lf 3473717)) (node (node (lf 11476967587) (lf 134705745051690) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 891817192172601406) (lf 125907840344261) (lf 125907840344261)) (lf 136355080077512) (lf 3424627)) (node (node (lf 1351106279510409228) (lf 7969741112153366380552) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 129206509478091) (lf 2023603) (lf 1490998)))) (node (node (node (node (lf 1409359877) (lf 125358016593996) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 7305793433487435923464) (lf 1433647) (lf 1433647)) (lf 130305886871693) (lf 17114783927)) (node (node (lf 1187981) (lf 128655343566906) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 828752501322055700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8120901705) (lf 3293449)) (node (node (lf 1946378261) (lf 1103512759985618956) (lf 1946378261) (lf 1946378261)) (node (lf 9371810785588751548590) (lf 1044928583044513828) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 195719848542276) (lf 3342661)) (node (node (lf 125355869642884) (lf 134705745215550) (lf 125355869642884) (lf 125355869642884)) (node (lf 126457663250626) (lf 999913478834339920) (lf 126457663250626) (lf 126457663250626)) (lf 15906726093) (lf 100066027552796))) (node (node (node (lf 13221666949) (lf 136354877866086) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 5682263784414951669772) (lf 12819226795) (lf 12819226795)) (lf 6375989323) (lf 2105589)) (node (node (lf 12013707411) (lf 128656283091016) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629418) (lf 972878684514615316) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 14899888330) (lf 3195163)) (node (node (lf 1302683) (lf 134705744887830) (lf 1302683) (lf 1302683)) (node (lf 12953559225) (lf 972878685722574886) (lf 12953559225) (lf 12953559225)) (lf 13208400242012121219110) (lf 3162463)) (node (node (lf 126456052433063) (lf 134705745363024) (lf 126456052433063) (lf 126456052433063)) (node (lf 119311039013063) (lf 1044943978355015748) (lf 119311039013063) (lf 119311039013063)) (lf 140203773485287) (lf 105563585773596))) (node (node (node (lf 95118293082253) (lf 136350985551916) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995944592) (lf 6272568601973985820684) (lf 105564995944592) (lf 105564995944592)) (lf 1712209) (lf 141304358756543)) (node (node (lf 85771907383428) (lf 136354743648356) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 6272631657866327261206) (lf 12685107357) (lf 12685107357)) (lf 17114587343) (lf 3326251)) (node (node (lf 15101075601) (lf 1103489671985922086) (lf 15101075601) (lf 15101075601)) (node (lf 13624729795) (lf 936849889374634032) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394278) (lf 3260783)) (node (node (lf 1053937981860438178) (lf 828743704423596040) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769540) (lf 202317522141232) (lf 109962706092076))) (node (node (node (lf 1216014783430770704) (lf 9371954895824997842998) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1499191) (lf 909828289194442764) (lf 1499191) (lf 1499191)) (lf 1008921229187940496) (lf 3162371)) (node (node (lf 153937533648916) (lf 134702523547656) (lf 153937533648916) (lf 153937533648916)) (node (lf 96114251522628260181950494) (lf 8191210135125922136086) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1859683) (lf 3391803)) (node (node (lf 12013854883) (lf 1103492971191943216) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649893058) (lf 127556101013566) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1630363545429098570) (lf 3408249)) (node (node (lf 103915460059301) (lf 828759097586614280) (lf 103915460059301) (lf 103915460059301)) (lf 15772278987) (lf 1108019663920054450) (lf 139650191573046))))) (node (node (node (node (node (lf 548899) (lf 128655343566906) (lf 548899) (lf 548899)) (node (lf 103915728511141) (lf 855785093397463048) (lf 103915728511141) (lf 103915728511141)) (lf 5436448843) (lf 991351)) (node (node (lf 1695903) (lf 9371981917422762115126) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 7969876222341210996748) (lf 105015777091763) (lf 105015777091763)) (lf 1728659) (lf 3252619)) (node (node (lf 1270046982769172498) (lf 1103500665089097736) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 140200686117047) (lf 1044946174291296278) (lf 140200686117047) (lf 140200686117047)) (lf 15504023779) (lf 3350935)) (node (node (lf 1351717) (lf 134703329247300) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 972885284000301124) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 130307900137643) (lf 3539321))) (node (node (node (lf 4630618117) (lf 1867876) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 8781532959386884407304) (lf 3154468903) (lf 3154468903)) (lf 1062963875027697860) (lf 206716307161176)) (node (node (lf 14026940553) (lf 109964048269376) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 828755799856988180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8120901705) (lf 3260685)) (node (node (lf 10537312397) (lf 134702523645972) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 891813892295540772) (lf 1581121) (lf 1581121)) (lf 130307766132933) (lf 3342663)) (node (node (lf 1324114368627269666) (lf 134705745264708) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 48933703852103) (lf 1071975470918910040) (lf 48933703852103) (lf 48933703852103)) (lf 1067481769849749676) (lf 94568469331996))) (node (node (node (lf 4899086345) (lf 100067101294636) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959783715651750) (lf 828743704692031500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027448523) (lf 1941693)) (node (node (lf 12013756563) (lf 136353133035596) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 7453367392674450538516) (lf 105016045559963) (lf 105016045559963)) (lf 794701) (lf 3309861)) (node (node (lf 12819095707) (lf 1103489671851704356) (lf 12819095707) (lf 12819095707)) (node (lf 17248559281) (lf 7969876236634862157862) (lf 17248559281) (lf 17248559281)) (lf 131407277777095) (lf 3391845)) (node (node (lf 10994736874783114616866) (lf 134706148212846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 128106595147913) (lf 8781587035567761784900) (lf 128106595147913) (lf 128106595147913)) (lf 140203773452495) (lf 123155772080156))) (node (node (node (lf 112711552835717) (lf 9150638997438796218412) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 7969732107153134878732) (lf 12550856883) (lf 12550856883)) (lf 114912858317001) (lf 1153061708850118846)) (node (node (lf 450583) (lf 139653681234026) (lf 450583) (lf 450583)) (node (lf 1564735) (lf 828759098526138390) (lf 1564735) (lf 1564735)) (lf 53332690018385) (lf 3178801)) (node (node (lf 123158188507280) (lf 1103503965637296166) (lf 123158188507280) (lf 123158188507280)) (node (lf 8338874188302428700867) (lf 7674728336952530599984) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136904835915977) (lf 3408241)) (node (node (lf 26941055131685) (lf 7010438362724686807048) (lf 26941055131685) (lf 26941055131685)) (lf 1663051) (lf 1666396739890462770) (lf 126455380754476)))) (node (node (node (node (lf 1597573) (lf 125357211287616) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 972878683709308936) (lf 130303739076749) (lf 130303739076749)) (lf 5436448837) (lf 8523800631)) (node (node (lf 1140957193) (lf 109963645616186) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 7305586274501646270484) (lf 105015777091735) (lf 105015777091735)) (lf 5973270551) (lf 3449251)) (node (node (lf 10537361555) (lf 1103463281961631756) (lf 10537361555) (lf 10537361555)) (node (lf 105015911309471) (lf 936849887898239002) (lf 105015911309471) (lf 105015911309471)) (lf 15772475619) (lf 3473729)) (node (node (lf 10773348923200854310916) (lf 134704671424600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007083520195) (lf 972886383511928902) (lf 127007083520195) (lf 127007083520195)) (lf 129207851638955) (lf 3359103))) (node (node (node (lf 10000343173) (lf 2080894) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 7674755336560062316552) (lf 7449468967) (lf 7449468967)) (lf 1062963875027648652) (lf 141303956054201)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 7969786154746709934100) (lf 136352328261814) (lf 136352328261814)) (lf 16644833497) (lf 3244303)) (node (node (lf 1302559) (lf 1103500665894404116) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 828755801064947750) (lf 106115691421881) (lf 106115691421881)) (lf 9003074085041039229092) (lf 3260747)) (node (node (lf 100617059360931) (lf 1103503967784779846) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120437257) (lf 1044942878440718398) (lf 44535120437257) (lf 44535120437257)) (lf 7449960527) (lf 6863008536317934354460))) (node (node (node (lf 109960827576452) (lf 7527172396562072010796) (lf 109960827576452) (lf 109960827576452)) (node (lf 106114751783085) (lf 7453151215494289850380) (lf 106114751783085) (lf 106114751783085)) (lf 13893198023) (lf 1720444884563640414)) (node (node (lf 172051) (lf 125359358771296) (lf 172051) (lf 172051)) (node (lf 855787295844221098) (lf 1044943975133790228) (lf 855787295844221098) (lf 855787295844221098)) (lf 8523620447) (lf 3309863)) (node (node (lf 14966841503) (lf 1103500666968145956) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 972878685991010346) (lf 5033730115) (lf 5033730115)) (lf 128108608413863) (lf 3359079)) (node (node (lf 102815948431523) (lf 6493884492663606050824) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107668906181) (lf 7969930297422576746566) (lf 128107668906181) (lf 128107668906181)) (lf 1076488969238724782) (lf 136349911810076))) (node (node (node (lf 918828891648401540) (lf 109963377180726) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 7969759128750899150860) (lf 12550824083) (lf 12550824083)) (lf 114912724066449) (lf 17249067257)) (node (node (lf 12215050386) (lf 9372063008604333998182) (lf 12215050386) (lf 12215050386)) (node (lf 69823350956087) (lf 909828289865531414) (lf 69823350956087) (lf 69823350956087)) (lf 141302345490641) (lf 3375413)) (node (node (lf 2885984291) (lf 134702523826218) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 8781541988576371720240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108541542600) (lf 3539313)) (node (node (lf 1351106279510458404) (lf 6493992579054663139336) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1486246156383641666) (lf 2007219) (lf 102266795671606)))) (node (node (node (node (lf 106663500726404) (lf 1638472) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709976289488486540) (lf 7231979435594699227144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 114912724082829) (lf 16712130791)) (node (node (lf 5435957257) (lf 9150503897146556252218) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 8781325800401094754324) (lf 105015642841239) (lf 105015642841239)) (lf 1777753) (lf 3178761)) (node (node (lf 837756402579759250) (lf 1103490769752735756) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 140200551833775) (lf 828753601907441700) (lf 140200551833775) (lf 140200551833775)) (lf 15772442787) (lf 3195205)) (node (node (lf 125355869642914) (lf 1103489673596534846) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177416278210) (lf 936859785516154954) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1062978719843958954) (lf 3473791))) (node (node (node (lf 11074117765) (lf 128658162139236) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 1044953869933281288) (lf 12819243183) (lf 12819243183)) (lf 6376005711) (lf 9445854497302812229816)) (node (node (lf 3422773267) (lf 9150639008433912496192) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 891813891221798932) (lf 1531963) (lf 1531963)) (lf 14967005339) (lf 3408153)) (node (node (lf 4228112407) (lf 134702523662358) (lf 4228112407) (lf 4228112407)) (node (lf 12953575601) (lf 891813892429758502) (lf 12953575601) (lf 12953575601)) (lf 1892455) (lf 3211601)) (node (node (lf 100067236438178) (lf 134705745313866) (lf 100067236438178) (lf 100067236438178)) (node (lf 119310502125765) (lf 8191327250706466537534) (lf 119310502125765) (lf 119310502125765)) (lf 69826438324327) (lf 7084387479601361141788))) (node (node (node (lf 9887652997286160605188) (lf 123156845821996) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 97318457409680) (lf 1044916486805815308) (lf 97318457409680) (lf 97318457409680)) (lf 16040714439) (lf 141304358953183)) (node (node (lf 85771907383428) (lf 139653010145376) (lf 85771907383428) (lf 85771907383428)) (node (lf 855786745484361882) (lf 8781623037976501747732) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101321375) (lf 3244331)) (node (node (lf 12953297041) (lf 1103475378334548006) (lf 12953297041) (lf 12953297041)) (node (lf 13624713411) (lf 855785096081817648) (lf 13624713411) (lf 13624713411)) (lf 135805726941351) (lf 3391851)) (node (node (lf 129205167055019) (lf 7674476113383164837896) (lf 129205167055019) (lf 129205167055019)) (lf 119311039013001) (lf 7449747505) (lf 100067101294636))) (node (node (node (lf 385055) (lf 128655075131446) (lf 385055) (lf 385055)) (node (lf 20669939732) (lf 1044931879968833548) (lf 20669939732) (lf 20669939732)) (lf 941365585509941392) (lf 17249018049)) (node (node (lf 5972877333) (lf 1103472077786349576) (lf 5972877333) (lf 5972877333)) (node (lf 69823216672799) (lf 127555698081814) (lf 69823216672799) (lf 69823216672799)) (lf 17248821465) (lf 3522869)) (node (node (lf 12013838499) (lf 134702523875376) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 936853188446388286) (lf 112713432342661) (lf 112713432342661)) (lf 1925227) (lf 3473779)) (node (node (lf 97318390292645) (lf 6494019600652427411464) (lf 97318390292645) (lf 97318390292645)) (lf 13758980291) (lf 1859795) (lf 125356540198966)))) (node (node (node (node (lf 2483101701) (lf 128656551526476) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 7453367386077380771848) (lf 3288719403) (lf 3288719403)) (lf 130306155323589) (lf 16577781943)) (node (node (lf 11879456909) (lf 136351925076026) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 1044925283435839508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 729161) (lf 3326217)) (node (node (lf 1946329101) (lf 1103464382010146836) (lf 1946329101) (lf 1946329101)) (node (lf 9371810785588751548574) (lf 828759099465662500) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 195719848542244) (lf 3162439)) (node (node (lf 1368103) (lf 1103490773510832196) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 127557308973136) (lf 1646665) (lf 1646665)) (lf 15906726061) (lf 1277980))) (node (node (node (lf 13221798021) (lf 139653412798566) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 6051198665889813790732) (lf 16040452267) (lf 16040452267)) (lf 7449731147) (lf 2105581)) (node (node (lf 14161191059) (lf 136352864600136) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629402) (lf 999900282278887444) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 14899888282) (lf 3244315)) (node (node (lf 1302679) (lf 1103473179177041956) (lf 1302679) (lf 1302679)) (node (lf 12953559217) (lf 999900283486847014) (lf 12953559217) (lf 12953559217)) (lf 131407277777123) (lf 3277151)) (node (node (lf 1035927981531652258) (lf 1103512764549021776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035271) (lf 7674755369545411149892) (lf 128107132035271) (lf 128107132035271)) (lf 131407411994831) (lf 8486367050803601473564))) (node (node (node (lf 112710479126669) (lf 139649520484396) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 6493929530858903093260) (lf 1466419) (lf 1466419)) (lf 5436465225) (lf 140204310388959)) (node (node (lf 10470203524) (lf 139653278580836) (lf 10470203524) (lf 10470203524)) (node (lf 12953559213) (lf 6493992586751244533782) (lf 12953559213) (lf 12953559213)) (lf 17114587295) (lf 3391789)) (node (node (lf 105563720745104) (lf 1103490771497566246) (lf 105563720745104) (lf 105563720745104)) (node (lf 14161600707) (lf 972878686393663536) (lf 14161600707) (lf 14161600707)) (lf 9076843046387410583718) (lf 3285391)) (node (node (lf 1053944579064430763) (lf 7010429355525432049672) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7969930299079227113608) (lf 24696717360) (lf 112161729380396))) (node (node (node (lf 1302673) (lf 8486529194683838267446) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 936849886958714892) (lf 34638307581975) (lf 34638307581975)) (lf 1728595) (lf 3187075)) (node (node (lf 153937533648904) (lf 1103489669972656136) (lf 153937533648904) (lf 153937533648904)) (node (lf 106115691405495) (lf 7453367393773962166294) (lf 106115691405495) (lf 106115691405495)) (lf 6913040483) (lf 3473723)) (node (node (lf 15235080355) (lf 1103496269726875696) (lf 15235080355) (lf 15235080355)) (node (lf 918844288368394372) (lf 1071961177267748926) (lf 918844288368394372) (lf 918844288368394372)) (lf 1630363545429098538) (lf 3424633)) (node (node (lf 95119232770189) (lf 7231916385199915925512) (lf 95119232770189) (lf 95119232770189)) (lf 15772246211) (lf 2040053) (lf 105565599039546))))) (node (node (node (node (node (lf 1161964990027153412) (lf 139650460008506) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130304007577765) (lf 882806691161735176) (lf 130304007577765) (lf 130304007577765)) (lf 44535388921869) (lf 8121147447)) (node (node (lf 1695919) (lf 9150639002936354357302) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 6272568606372032331796) (lf 101717107957927) (lf 101717107957927)) (lf 6376071239) (lf 3293443)) (node (node (lf 102815008792731) (lf 1103503963624030216) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200686117039) (lf 8781623039076013375510) (lf 140200686117039) (lf 140200686117039)) (lf 15772459235) (lf 3375425)) (node (node (lf 6778298403) (lf 134703463465030) (lf 6778298403) (lf 6778298403)) (node (lf 1630279) (lf 127556503666756) (lf 1630279) (lf 1630279)) (lf 131407411962059) (lf 3187075))) (node (node (node (lf 2483200005) (lf 1884262) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 7674737322161552801800) (lf 4228243499) (lf 4228243499)) (lf 936861435992506508) (lf 25233924184)) (node (node (lf 1450129) (lf 112163071557696) (lf 1450129) (lf 1450129)) (node (lf 136902151184567) (lf 7305676346494193844244) (lf 136902151184567) (lf 136902151184567)) (lf 136904298930377) (lf 3326221)) (node (node (lf 12684861589) (lf 1103489670777962516) (lf 12684861589) (lf 12684861589)) (node (lf 175926223028272) (lf 936849888569327652) (lf 175926223028272) (lf 175926223028272)) (lf 128108474179749) (lf 3162443)) (node (node (lf 1324114369164140578) (lf 1103512763743715396) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 44535120453641) (lf 127558248497246) (lf 44535120453641) (lf 44535120453641)) (lf 1957999) (lf 8486276978811053899804))) (node (node (node (lf 1188989885118226436) (lf 9371765739143089799212) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1450033) (lf 7010429357724455305228) (lf 1450033) (lf 1450033)) (lf 14027448519) (lf 140753864851644)) (node (node (lf 14161240211) (lf 139651667968076) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 7674728321559367811092) (lf 105015911276699) (lf 105015911276699)) (lf 794653) (lf 3162407)) (node (node (lf 14966579355) (lf 1103490771363348516) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 828759099868315690) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 131407277777063) (lf 3424613)) (node (node (lf 10994736881380318601250) (lf 5460866824533992112136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311039013061) (lf 1044953873959813188) (lf 119311039013061) (lf 119311039013061)) (lf 140203773452463) (lf 125354795368476))) (node (node (node (lf 112711552966797) (lf 102266795671606) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 1044925282898968588) (lf 12282388643) (lf 12282388643)) (lf 123709085573325) (lf 1153061708849987774)) (node (node (lf 100615985488019) (lf 139654620758136) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244535) (lf 1044931880639922198) (lf 35738356244535) (lf 35738356244535)) (lf 6510288977) (lf 3211569)) (node (node (lf 123158188490896) (lf 134705745018918) (lf 123158188490896) (lf 123158188490896)) (node (lf 1613893) (lf 7969876242132420296752) (lf 1613893) (lf 1613893)) (lf 136904835899593) (lf 3441009)) (node (node (lf 26941055131661) (lf 7231799291609604079624) (lf 26941055131661) (lf 26941055131661)) (lf 1486230763086635074) (lf 2023669) (lf 128654404042796)))) (node (node (node (node (lf 1335443) (lf 126456722931776) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 999900281473581064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 44535388872717) (lf 974951)) (node (node (lf 3288473613) (lf 8633977048683239768122) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 7453160227091591118868) (lf 101717107859607) (lf 101717107859607)) (lf 6376022087) (lf 3482023)) (node (node (lf 12550643867) (lf 1103472078054785036) (lf 12550643867) (lf 12550643867)) (node (lf 140200551866551) (lf 972878684917268506) (lf 140200551866551) (lf 140200551866551)) (lf 15504007363) (lf 3522881)) (node (node (lf 125905692565667) (lf 134705074077790) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 999907981276201030) (lf 127007486189767) (lf 127007486189767)) (lf 1071986469458690250) (lf 3383707))) (node (node (node (lf 11074084997) (lf 125359358771296) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 7969903241739952013320) (lf 7449600047) (lf 7449600047)) (lf 1695823) (lf 136904835801273)) (node (node (lf 1543675923) (lf 128655746220096) (lf 1543675923) (lf 1543675923)) (node (lf 16644513974) (lf 1044931880505704468) (lf 16644513974) (lf 16644513974)) (lf 16644776136) (lf 3260687)) (node (node (lf 2080595991) (lf 134705744871444) (lf 2080595991) (lf 2080595991)) (node (lf 12953575613) (lf 828759099599880230) (lf 12953575613) (lf 12953575613)) (lf 9003056068993060733092) (lf 3293515)) (node (node (lf 127005338427555) (lf 134705745281094) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166948361) (lf 7969885257028256448574) (lf 48933166948361) (lf 48933166948361)) (lf 8523735143) (lf 7084369465202851627036))) (node (node (node (lf 13422895236) (lf 109962706092076) (lf 13422895236) (lf 13422895236)) (node (lf 106114751766673) (lf 7674512144379207122956) (lf 106114751766673) (lf 106114751766673)) (lf 14966972619) (lf 1720444884563640382)) (node (node (lf 1946329107) (lf 126458870415456) (lf 1946329107) (lf 1946329107)) (node (lf 855787295844221082) (lf 7674755343157132083220) (lf 855787295844221082) (lf 855787295844221082)) (lf 12913288357932668928030) (lf 3326247)) (node (node (lf 12953313437) (lf 1103503965503078436) (lf 12953313437) (lf 12953313437)) (node (lf 5570601027) (lf 127555698245674) (lf 5570601027) (lf 5570601027)) (lf 131407143526599) (lf 3408231)) (node (node (lf 129204227498147) (lf 828739306377019400) (lf 129204227498147) (lf 129204227498147)) (node (lf 119310502109321) (lf 1044949476047454278) (lf 119310502109321) (lf 119310502109321)) (lf 1144045712696787118) (lf 139648446742556))) (node (node (node (lf 918828892453732493) (lf 112162400469046) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 837769598262853778) (lf 1044928581433901068) (lf 837769598262853778) (lf 837769598262853778)) (lf 123709085556881) (lf 17249067233)) (node (node (lf 12215107735) (lf 1103458883646619656) (lf 12215107735) (lf 12215107735)) (node (lf 69823350956063) (lf 936849887629803542) (lf 69823350956063) (lf 69823350956063)) (lf 15101321425) (lf 3391797)) (node (node (lf 2886000675) (lf 1103490771766001706) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 1044949474571059248) (lf 125907571876035) (lf 125907571876035)) (lf 1117020816129425608) (lf 3359091)) (node (node (lf 1351106279510458380) (lf 828753600028393480) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 113813212455107) (lf 2023651) (lf 105565330604086)))) (node (node (node (node (lf 1089541) (lf 128656283091016) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 7969849198544423469064) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 130305886871749) (lf 16712130743)) (node (node (lf 5436219409) (lf 123157785346106) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 6272631656766815633428) (lf 105015642742935) (lf 105015642742935)) (lf 8120967257) (lf 3211529)) (node (node (lf 1286173) (lf 1103496267310956556) (lf 1286173) (lf 1286173)) (node (lf 140200551833759) (lf 828755800930730020) (lf 140200551833759) (lf 140200551833759)) (lf 8634112179769926238370) (lf 3227973)) (node (node (lf 125355399856260) (lf 1103490773108179006) (lf 125355399856260) (lf 125355399856260)) (node (lf 126457260597442) (lf 127556906319946) (lf 126457260597442) (lf 126457260597442)) (lf 1071985919098699946) (lf 3539327))) (node (node (node (lf 13221601413) (lf 136354743648356) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 8781623031379431981064) (lf 16040468655) (lf 16040468655)) (lf 7449747535) (lf 9187586568371679461560)) (node (node (lf 10134659219) (lf 8486421118188385828936) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 909828289731313684) (lf 34638576115755) (lf 34638576115755)) (lf 14966939803) (lf 3490073)) (node (node (lf 6375596055) (lf 1103496267982045206) (lf 6375596055) (lf 6375596055)) (node (lf 17248559295) (lf 909828290939273254) (lf 17248559295) (lf 17248559295)) (lf 61029808136231) (lf 3244369)) (node (node (lf 126455515504802) (lf 1103512764146368586) (lf 126455515504802) (lf 126455515504802)) (node (lf 128106595147973) (lf 7674737355146901635140) (lf 128106595147973) (lf 128106595147973)) (lf 61030076833839) (lf 102265050841116))) (node (node (node (lf 9887797112474236461060) (lf 126455380754476) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 864788446912544912) (lf 8781316788803793485836) (lf 864788446912544912) (lf 864788446912544912)) (lf 16040845519) (lf 141304358887647)) (node (node (lf 10470203538) (lf 126459138850916) (lf 10470203538) (lf 10470203538)) (node (lf 12953559227) (lf 1044957169273520148) (lf 12953559227) (lf 12953559227)) (lf 140202833862863) (lf 3260715)) (node (node (lf 15100780689) (lf 1103478676869480486) (lf 15100780689) (lf 15100780689)) (node (lf 14161584323) (lf 882806693846089776) (lf 14161584323) (lf 14161584323)) (lf 131407143297191) (lf 3441003)) (node (node (lf 129205167022243) (lf 5534689829625983565832) (lf 129205167022243) (lf 129205167022243)) (lf 128107132035209) (lf 24696963152) (lf 102266124582956))) (node (node (node (lf 647199) (lf 136351656640566) (lf 647199) (lf 647199)) (node (lf 169328146415636) (lf 882806691430170636) (lf 169328146415636) (lf 169328146415636)) (lf 1008921229322190992) (lf 17248821441)) (node (node (lf 5972877321) (lf 1103473177297993736) (lf 5972877321) (lf 5972877321)) (node (lf 96111964126363120197550110) (lf 7305766419586253045782) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 17248821457) (lf 3359031)) (node (node (lf 15235063971) (lf 1103489672657010736) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 972881985465417790) (lf 125907571875973) (lf 125907571875973)) (lf 61030076604459) (lf 3252619)) (node (node (lf 97318390292621) (lf 7231889363602151653384) (lf 97318390292621) (lf 97318390292621)) (lf 129206375243971) (lf 1859763) (lf 128655075131446)))) (node (node (node (node (lf 4630585349) (lf 136353133035596) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 7674728314962298044424) (lf 3288719399) (lf 3288719399)) (lf 114912724033677) (lf 2039929)) (node (node (lf 14026940557) (lf 139650460008506) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 828753600833699860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 991321) (lf 3178765)) (node (node (lf 10537361557) (lf 1103472078591655956) (lf 10537361557) (lf 10537361557)) (node (lf 9371810785588751483038) (lf 7969786163542802956324) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1603336999258325028) (lf 3211591)) (node (node (lf 56628540137507) (lf 1103496271069052996) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453701) (lf 1071971072872398928) (lf 44535120453701) (lf 44535120453701)) (lf 15906676941) (lf 125354795368476))) (node (node (node (lf 7231862348606289805445) (lf 139653681234026) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226791) (lf 6124985642184786214924) (lf 12819226791) (lf 12819226791)) (lf 6375989319) (lf 2105533)) (node (node (lf 10403111059) (lf 139651399532616) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814563866) (lf 127555698065428) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14899822746) (lf 3277083)) (node (node (lf 1564831) (lf 1103475378200330276) (lf 1564831) (lf 1564831)) (node (lf 12953526449) (lf 127555698212902) (lf 12953526449) (lf 12953526449)) (lf 128108608643271) (lf 3318163)) (node (node (lf 1400875) (lf 134705745428568) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 7969903274725300846660) (lf 114912455614601) (lf 114912455614601)) (lf 131407411994799) (lf 9371810766343270563868))) (node (node (node (lf 112711552868493) (lf 8486511174787770613804) (lf 112711552868493) (lf 112711552868493)) (node (lf 450611) (lf 7231799293808627335180) (lf 450611) (lf 450611)) (lf 5436448841) (lf 140204310388927)) (node (node (lf 1237015) (lf 128658296356966) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 828753600967917590) (lf 12953559197) (lf 12953559197)) (lf 1144037465621381278) (lf 3440941)) (node (node (lf 123155906789520) (lf 1103492970520854566) (lf 123155906789520) (lf 123155906789520)) (node (lf 15235342531) (lf 127555698294832) (lf 15235342531) (lf 15235342531)) (lf 9076870067985174806694) (lf 3309935)) (node (node (lf 1053944578930204834) (lf 8191020976244990836744) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8560226109437932765320) (lf 974947) (lf 1409068))) (node (node (node (lf 1433745) (lf 8634103147273783115830) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 972878683977744396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 680003) (lf 3195139)) (node (node (lf 1269787) (lf 1103490769484300296) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 7674728322658879438870) (lf 106115691405487) (lf 106115691405487)) (lf 7181475939) (lf 3522875)) (node (node (lf 12013887651) (lf 1103500667773452336) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 891820490707484740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1630363545428901930) (lf 3449251)) (node (node (lf 130303739125925) (lf 7305703361494888349704) (lf 130303739125925) (lf 130303739125925)) (lf 1053955576194228418) (lf 2007269) (lf 1523770))))))
set_option maxRecDepth 524288 in
private def p25831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90c6554d618b3e191a6afc5130029357633c86469ab71bcc370c76b0dc1356621084f68dcf04f407740e9827a03a2369c6e70da52fb633b82dd17d9355e27981609aab049401980dc9aa70504275815e9aa313ac0b04d4f89d635360a084de9a9730ac26f4d49815211d2381c73f0e051cc638287309a8f1a7c35cc7870d7132fe04781eb00460152366c007197e1b326a2c2171a87027412c4d41828e34ca69fc13d011134f600983829a7705c40cb4c33805e30ca69cc02f009932ee229855e80f7133c03d8cbb0e7933f60428cfc8d5f1abc03d4c818056320269bc02f183134d622380889a6702ac698c449011134be36380588f5b1eb417687b481d303a40048c189a5b08dc12c4d2b8fb21f5c17587ea9a53029c0444d278e3a1a52344c6891a1d34963b687110e1e0caa691c3bd0a9a0e62680c3511a01348601d80d49917322c03d4c77844a31da68fc0ab1a391ca63c487289a3b08c404446a980f61aa43c38695008e000463c4d1b813a346611980889a2f0eb42314d1580320162689c08104b1344634c86d49a1f10c41a88d0d874e0e2a356c6ad00f5342e22885ce9a13026c04446ad8d5a341e34c80469a0b13cc23c46b38d6601ea681c08304a934062bb83ec99ff1aa403d4c7998f2069267ec0830b9d33ee31782ac8ee31e2c3b885e499f30bac3f64cf789e60eec23c4cf58d321ba2645cc8b035133ce04182588db31cfc36c4cf1829603aa677c0b719d51c5e3bb871699db05cc10a4ceb827a03aa392c7050e4933a605b80d882cf04940b34ce7996a318e6318cac8d8f1b1c03d4ce5806a07f4671c1730325321e15c807b190e0402604c07b1812118a670c33f0565302660486a899bf33141954cdd8d321a8a66dc235063d335e0418cd68ddf1e2c3774cd985d60c9a37dc78b0df5335e03e8258805b00b460c4cd5996a09846324cd3814e0962668c7390e0a1a9a667c447199b0d4c1c94ccb80720362664c0a7198f08cc12c4c5984c20bac62c4cc58efa1c2a661c0d10f9533063c28cb4997f1cfc3434cbd846606d265dc75d0d5d32e605b80ec996f08cc6394cb58c02188a659c3bd08e91df63bf877c8d631ac403d4cb184c209d262cc2bd0df30c9c62c86f8995f182c2668650995b09841394c7584c60bc415e4c67813631d23c6c78f0f1a319a655c44b01111a2e04c868a995302042e746ab838a01ec35586d28da31e1c368404f805e013a653c16f0a6e06aa365c7770d95329614680ee8d331ddc34c4ca38f1e1be2650c0a909e6059264fcc630c453276016804a8ddf1bbc13946a18f121a8264dc16f1922071464cc6c9191b1e243694c8b991a1b2a363c6a90f0e1a7a345c02b00d11a26392807b0d161aca33ec6c70d9a19f434486950e46322a390c6ad00f51a1603d86a90d5a19f434286950e42322e6458046992f01ec1c586ad192b1ddc3904c938d9a1cfc3914c9182de0692373c7890dcd323e2228088991b1ddc35646eb8d121baa645c003071531d60928c748d7f1d7435f4c7f98fe1b1a644c7870d8d1aee3c486ba8e3b1e1c38e4c878d761aae3c486aa8d03040c35d8681190b1aac03d4c83866a0c7a640c099009131fe3c3869498fb1a243664c7b8f221d563c5875498f31b3403d86890d61066e11d81dc832b0654005819a98ef05bc0d146e5849601ec37287870d5131d6019806898e705c40da4c71847e1da60b881b68d1f1a3c3b44c6f8c021a4c3274c6d86a60e5a601c00d0026064a5f3c03118050c763008be686370c74041831a98d7021418f4c5398a61be20bec17b02fa17ea349c6930f1931a602e842c98cf18043284c4f989e1be2632c27518c71dec630c78b0ddd1a363be868d0e160c9a349c6930ef2189262fc08709bd317630b85fd0cea0a9c31a4c5b984a005262cc6930e0d315e30686508def1e3c37b46f18de20ca4346870a98ab1e34629c78f0dd90a0607282808ee71dcc2f24c518c26199235bc0e501f51a4634886b6989f1e3c3bc4c4d859e0b4413581da98971dfc3784517801e004428b4c49830208f40ed4c478bd22fe2622c23b03b1310e11c81da8cf70dac00387130f0e19ea620c59b07f2109223dc64d0bae1e343c7876288e711cc040847a987f19b43194c3d801200441be4c3b82ea05cc1694c39859e0b4c0b98c378476076a0fdc17303f6076261ac303059d30ce0518048809f0f6402740d38176034a31cc6730c7130c616c82d2985f19c4616c2dd0c8d30ae040808502bd30a61d28a2a809702840254c278a7e15242fd4c2582ea05dc2fd4c23889a0e4a610c6310c2a0e6a60fc0a907aa012a60ec4570111306e30a863681b7004406d4c198142012260bc0a1079e012a39dc7870e75059e05b80d482c3059c03e8160982b0f5c0264c138bfa184c31a4c1189de303e2248478981b0f440264c0b814e0cfc12c4c098f0e1cca27bc4f70c8d13b62768646980f111c1d98c0586a60e52601c0a50796012a600c607094618925ffc5a30bd62ff6170864697f717ac5fcc2df0c8d2fde11e81dc97eb05e40ec4bf38c4614745f8c77b0e8b1e2c3a24bef8bd62fb62d1864697d711a4238808897d318042af85a717cf188c3278be58ef22f8e3c7878c97c3181424f862497bf181c3124bdd8c4a17841394bdb849217725ecc26305ce0aea5ebc179047206f25eac24903d9) (q (ReplayFast.packedGroup 6 0x14b4295803d1c393a9e31e83f308513a962d5838589fe0e142bd4ea38b5214042bd4ea185c2168c03382149d3f0dbc1bb80149d3b0bb41944e9b965a2cdc2bb8b409d33185474bc6750c652d565728b2f04fa2d5274acb4f1506079c5af4e938ac614aa57fc1eb14d5298e22f85d694bf2bfc531840314bd2bfe203840b15fd3a462d386689d1f169c3274e8d8bfe16843234e8b8e921bca744c25f01a209d2743c25f04e93a16178831c9d0713fc28e4e81838215f273fc0d902550a0630882809cfb19c4333453d8a7a17ea73dc1c1058215f473cc7590df939de11c8179036d39d611987689ce7209440c8369102905fe0bf81810bf539c631f863b04d617ec0c082d29cdf08743584db386a636ca736c43b0e4d39ae304864e9cd3029c733c13f0111105e20b86469ccb029c731c1410111398622a83989cbf111c23a4e5d846239725a9cb5304622d9a72ec1f51cb705cc0ec4bdd827e08d419a831880432a0c0108abe8e170ca4384870b18c21df45ee478d8f1a1de272ccbf10c45148627f85209caf00f46c94b07880e100c5244ad59bde15f254ac5d9151f1a3c3c0487f89fa140443f4a87951e2a1c07980f9160e15dc5714a8795aa03dc543857715292b56554857715a9395652880f71471394e15486349ca302a404d8a4e9c9f006420380569c9b04bc05981009c97337402a4e4984760222723c59b0b21391633f86969c87079c0b781c29c8300f429381969c7f00f400a4e3d8cde198a71dc50f1c7318742fd46d3843a092c36981c29c6f08740b681e5038938862268e209c6b0514164823b063138ce1648c449c630b940df82cc9c5f177c326425b84120274036425384b601fc1294e2d98961c2a715c2fd04ca0b323a6c4fd0a391d0e3a687429c5319d432340d781ba002406b4e278b56193a712c23b0641388e04f84769c430d6c1ca43858a361d1c3ab437b86f600341c24e1f813e01b270ec35506f90afe17582be9c37019c70cc10f0255385e0e88c309c2b141c2c74e1385ca0b3a708c3f90975383e08784bc9c1b142c00a4e0b8c021892704c3730859381e11d831e9c0b1c5439a4e038bfe3582700c50b0a1200526ffc2d90c8d37f666283289bf7055c0a8808883df09240f74df985ca0ca26fbc1d10b2137d60e882cc9be709841604df182e6076a6f7c77d0ead37b627f85809bd711442e64de98012064a6f3c353076a0e4a2f2c53b0ea217926f2c03700d50bee15c82fa9bc700e40cb4de18d421c7a6efc38b1bbb349c0234ddb828202a46984dd98bfe065a6ebc50d0b1d3756015806a9ba702fc0764dd1828602fc08a4dcf8b4610aa6e6c0a3181b00c460640b9817204ec08f81149b970244012840f00b136362cc8d8c9b93045406384ba9b8f00bc1ec804c9b8b021c23a4dc3827e05926e0c3d500a136fe0a480ea9b7b02ac12a4d5f803a011a568c5151abd154e22484de8a9f153c2a985fa951f2a3c07980f916052a3e54780f715a1095e11a82569b77186c3314cf399e60572149c28905260d7e1af835d0bf5321e1138c869b730d641be4db7868a0cf43234c19983204f400480ea9b6b02ac12c4db3876e0e526d8c149011136be277816486730ce43234dad84f603ba6d5c59b0b2936a6283852a9b370c7c19082db1b35094611b82509b4f08dc12a4da5810605726d1c0ab08e9368619a8d9f846a334a6cec2b9026204026cdc26505a5366618080889b2f08d40a68d32983b053460e46c382da0714361818c9ac705246b14d9581d600441c94d9386b20e026c4c4571b113646229839a983b090c60e4d8f88a60e626c6c5070b29362e22983929b1319846ba4d87801e03626c2c2610575360e6568c53057536062078056982b029460a4d7f888e0e4a6bec27318c21c241934d7b81360572105c20d0416191a6bcc62f095d35de38a840106d935d612185d0987730ec0c94d738cb6191a6b4cd69063135c61a9839a8f131b2c3c44d6f808e31fc63b4c0588aa30126b6c5fd055935ae01780489ad3090c3314d1786960e2a109c3330551083e1098645041d344609480689a1b166c3234cff8cc2090c1904c9b801e0662649c14901dd30a604f841f00d930861a983809827167410a478f9a22011a1acc35906ae17ea3c5c035041a108c0364789826610d439046598486196419047878cda304a361c6c30da91dfe05b80ea85471b543658c7685370a6c2f982a28eef324c1c5468988721a223bac0951a2d1dce2fe8c208edf10cc686476b844a326a3b0c03903251d7e1d88c288ebb1dfc3b947478efe1d1a36ec78b0db91a0e3bb86828d871ddc36147278f0e33fa388c7870e4d1c3e388870e8dff1c4437f46f58e221bd2371c7110dc51d663b587588ea31dac3a847498ed61d22343c78f0d0d1d4e3c787528e9b1e3c3a647058e0a1d823a0c7050e811ce638287388e371c1438d473f8e7e1d7a362c73f0d891cf63ae873c8cff1e2433f47158f121c522f2c7750bc91a1e3b785e4800f1a1c00346838d06001a33fc67f000d359e15c8131044e0bda691c4471a4530fe2fe8c3e8c7317f431c4c1b8bfa306a069c03901a530460548c108a5b17fc29646318bfa18c2295c5ff0a5514ce2ff85328a5f17fc29745318bfe14c2319c5fd0c6518de2fe86368c6b17f431a4c2386b6308a60bc031182d359633786469ac7) (ReplayFast.packedGroup 6 0x17c43335013831213f43018bf29c1b14cc29683791c19404616d8ff107e2043c7bb84bd0bea17e461c82cf0a620de473f8eaaa01f12e42fd500185b6043c8004e7f80ba39fa806cc431ecd402e718864ea0130b9416650078c26198a802c6030c45400e0c48f8384be09ca7bbc2db1eed3b0e1b08ec29ee714042da857a8f8b1f147c18f7305b6043c73f5001897a3ffe2f586469ffb11440444ffb85ae099417e82ce9f0317c425e48c19f72157a3e2c00f00223e023e1c8c10f8613143e248c1898e13244604ff98f9a13244624ff7914e13243dd4ff5848e08427f9c44509f13f261768fc89fe3121408984bc986b17cc61a4fef861e186c3334e3b84ca38ea7f6c35b089a0ffa7b5cf6b0ccd3fae30a855e9fd302141904fe785ba38a27f2c66d1f1d37f61768dfc9fc708c40f04fe181fe37ca7efc0111fbb003406c446d88da02227edc5fd0ce6191a66fc24706551d8e66f86248ea71d4c3b14fd98c1a0bb43274fd1861e3f427ebc66f1d5d3f5622d85d69fa719c43314fd18c3619aa627c2eb196a313c6c24ea3830205cc2964def8c0637bc7514fcf9dd23e7e7cf87929f9b0dcc7494fcb815211e27e4c6f11d0d3e561818f949f8f1dec31143418ac20d027e2c7551f871d942eb4ee98c123ba27e0cac10baa2ae27dfc5af11bd3ef601e81969f7700340cb4fb98bce191a7cac6711f2938a62fe8e289f6f020c0b24fb59be6314c6564fb38b5223823c6c78d0c493ec61c485389f5f157c2ad856507253eb623584a709f13eae1b985309f5316ac6374fa7807a10b2349c693195d3e963ac87950c9d37f66fe8bde9f470de40c885309f432ac4560864b15793e7e3be8cb49cd716bc7354f9d827602227cdc37908593e6611882589f2f05e411c81e09f2b19a433386191ea93e4e1de855f0ad53e4603f807d03c2003c08a4f8f8c26199a0b1c13b02c53e362218d2e8e6f025439b4c878262321a7a0c0a100a10bee11382fa8d1302543444c498bee31225ddc45b17753c762ce8f408047008c78e4f8b826604126c0c0911b01397e0558e5e9cd308d47344e1b85b6386a680c4391a01329e1148ca69e9710c47a54f89846e302a0a1c0bf02853e1e1768c5699ff053467f4d15811a345261ac2d718693d963388f649c2b166470a41fb847607ea628c66d18a12fd611c8bf49ee73dcc7c1806c9f0b0ffc00983611c1e077a7c1c00b001a3e060ed808707fd3dfe31e86630cd217c416484bc9efb14dc76d4f7b821e12fa7bcc6451eef043c7bac4bd0bf20b4a7b9c07f0102076c00983fe9ee3115c7b7c23d01113db62298de69ed717cc1664f698efa188a7b3c26505393d961828ecc9ec708cc0dd4f61801e00240cb4c49859e0b5416c8c489a23026c6884f5f82e206e26f7cdef0c493d762fb855c9eb7141c2cc852c9eb3024c76d4f578bf20a827aac451047a162c2e64edb9dea3b6a0d5c16f03553d4e33786669ea32e5c5d48577169d23b630786050c1623b25ddc3a717753c3e30e85050ab12f4616981f518711d7e5e88a330ebe28d25e8cf0f17a13d3e0b5822b0345375604c8dd49e9b144400a4f358c023cd27a5c34d08060f9a7a4c32306420b5c1694f478a8a3b42621c179188536ee18f8dbb06313d162cd851307ee163a3ccc79903121e7a7a1c8a9092e22c22e5c171037917262e480870b953d060e882109e7f08cc0db4e05806e01a224cc43306960eac2078025012212641b58e0508c53cf624c849f11a53cee0af8c2d02b93b7e0518ede9e7300341c94eb38c0613f475986229dab14dc76a4f37824201aa79ac6930c993b760b58edc9e671b240d14f3198fa06920fdc2c303f539be0e186d91cdd3cbe2f885f905493cb620884749e5709241954f29856a04125ddcbbb075a2f3a793c1290c8d3c960b7867e9e4705641594f21843e023c3594f1f8c4e2a3c2eb4f1d83d601621a0c5050a550ce61a083389e3705ac0d14f1983822f6278bc9db156a0e9c55c4f159e2a28241d78b7e9e2b0ea41d08a0698cb3194311433b8cee0cec3234f13874e2e62788c3b117153c3e1d483a717a532460b78c78945b089464849d5945a102c4ea4f0d821e09941674bd1979e0ec45e84f0b8c421a1c3bc4f098a0a14b2783c5730ae214142984f058e521b22781c4fd0a353c061d18b829dff18043264efd87f2163a77dc5a300ce10b277cc35107cd3bde7788a089deb00140008dde987f184c61f4ef386da1c5434b4ef1874e0eb45bf4de19bc2015a74bc617054e3a5a777c3a7171d35f612f8d7c9ddb1d34745ce8b04e53bae5078af301e62af2774c5af0c993b9e1768c571dcb0c9c771c70f0f2d3b86282855c9dbf0f640284edd843e31e276dc67d03493b6616c82ce8287050c0754ed782d63b5611681a49a0f0e2c03c81a48e6f118c68387369d7f00ac75f4ed38e2e1caa768c45507293b3e11c81f904a9174e040807f0cc2174a766c61b0cc93b2e0be81b49d930b6c3234ec7826e1ac2762c09b024201a2761c3630bf53b061aa803b002906ae11281aa9d7f02640264ebd807214c275dcdfd0c4d3ae6228858706c60ffa75bc0ff07ca12fa75ac0eb054938ae16b8e2a8f8f03443e34eb38ef61d1428d4eb185ae191a757c6190cc530b633b8c2c9d5b13fc28d4e7d8c360c1473e4eab827e3922754c3f908553a4e2828e929c3b))) (q (q (ReplayFast.packedGroup 6 0x238420dc2db021e40e43b184a3021e2fc42fc84c11c1e1374136826b05b640e40b28c4d00ba02a4760841b08592fc60878e7e91c30b6c42d8189021e092481c88771afa3e0c17286f305a21b840df81ec91bf22c442588af1e8618140c488a78c422fc4741465182aa02222dac6510b69194e27388cc8ca3194432988d090f709948158f668ebb0b6c00790568ca7043c27f86510bfa139c16d8c010cea405c61a8eb1207e169423e85f50bf2055416782d305ca0c0417f81bf188602241f88f7b0996115c2298feb0eba194c843887b0c221d5a3aec5ab114d1ade0c487ea8ca31d742dacc01202e19d435b85fd09ce0b6c087903f1d6217d42fc85a5059e30e41698c3702aa0b941808c4320ce0fc47bd84cb08ae114c7f588dd0c16194446c887311ae1e4c12f85b48ebb238460090170cea1adc2fe84e705b6043c81f8eb108fa17d42fc82cf18720b4c61b82e50602310c2d2908902aa21d4833860b195e097c1f887930eba3dec27e845708a63fac46f5089821e0b6c1698c43037e0b3c18082e5186e30e42fe86751d6216940aa906707e23dec26590888c23097c308875c91c3300435b84e7207e17d42fc82db021e0b4c62182cf060217f433a8eb10b4a055472483f11ef6115c2298feb202e217443c88e103123bb2844c5ab0ca5326e01c8c9a8ca7421c63d86529c5f38bc2be4c559f0e31547c14c4d85b6414c041813f18993e962d58fa5210f13fc2be50618b5615f2828c18903e241447414c018d6e300481fc10f05b6383c260903f20c14146371874a8d6f0b6c77386b69fbb0624692ce8b1d0523a669285dc915709245ed9083064d1ade7ee866d0bfa3b244749051092a106e16d84e7021e300475184c11c1e097420d84dd02560594065807f189a0b9435b832904eb38b413a46b79156212c0c486b704f21ad663086b49cff41f416d8c3705a60b3c005800f04760c4c73f507d89b60fc425f4ea385b63a8c61b46b78d6e21aa236c46508d93f7616d8ee71fb93bb612f8eeca0a3184c8284fdd85b6043c600907d1c1e130461b84db09ba09b41ff8fdd20a541f6005800f20f942161208ecaa1071a3c38650818492202a83fcbe31d1d417e2d5904491ab0f9421247c587ca0d9c21244e785b6139c46a8675207a043c3e2907f186e417c6c3c00b1b0d41fe08782db0bf209b4260844f07fe003483ec0d920d5300608782db1801235641184e711aa19b481e907b898a206283cd06b20ef00dc09550759d3e14aa839cc43206b0a2c1664f9fa0c21302712c2d31c4a0b3a77fc2490bb13a8e005800f1d453b9e0878c349c270ddc2974c018bf2121461b800b1d4523a618790348b6b14042da875d07ca11f426048d5821e1f1416d903f0caa0592453c5a911d1195604084de89cf195427388a711a519362d5860d0c99139e27387c50996195446a82db021e30d47fd84c51186231c43790490f261df460048d5821e139c16d88d1186a1f1446a84cb0b561e567cf8efe89cf139c3ca8655114f1314462479589ce234a312c44f07fd139e087865505b6139c81c86250ec7125c2628851114e21bc12486070ec5189630288551152092479e876289cf19543e284cb1c2613144618851118e229c30085ab04923bfc3c987950efa1a3c31284e70bb5384e08782db11aa215446888a90b56092477f8ee70f2e21c438782651c260c9a3e2c10f0f8a12fa838c5ab04924112827c7810ea214ea61acc35209d41be12081b4a0db1414297506b8256026c036505d8b56175a808c00b00260df271cc5ff0a0a38e256acad50c453e6e2cf80631f353af6306864e84ff097c303827e9d47036482e4655a07a167c16d810f20223a8c32d82cf0bf217dc13684c10caa018c1bc8ebd02553a8e16d810f202240fc2cf84df07e2114c22b906b09820dc41b983790be217d42fc8485002a0b4c6218ea30abe15c2835c44907e21092808c59f20223dea834d0550599419e0c181d3011131a60548c68a0cb2bc450680f31575221630086070c062212831c5010b5215f2830c44f09bd417e16d8c370256002c0aa806ca0bb0b6c829813f059d416e2d58f34a0b341541675057821630da82ac26b04da0052829c12b01360592828c66d1ca5413e3388303189a0b44738c23d0cc91956087903d07ea19547388014a09b19c41818666a0970d541ff50498b563bfa823c5610c6d3b96772864ea08b2a5465a50438b5e175a820c55d0ab611541c9503f810605346264fcd8b3e3f3281ec5ff0b3e3b2281ac61704ca0b6c81a503b8b5615ec2ef864e9cff39fc044503984ca0c3c167503784ca0c3c16647c59eee1f142cf9010a06b0b3c16681070216310c75a500d9c560bf480650078312180481a4f958cda401a7b5c2d71f2a19c47b55035996a40ce5f9877b0bc61bba818c5e11d153f260688fc891d71404475502f8c3a14442fd502d83121fa2815cc43059940a62fa85f1205130de1698c37059d40a60d8855ea04f17dc166502597e21882811c26506160b32810c18910491a363468622a03f099416a4f7383120bb46be4e599cb23ab22dacf7318f616d280ec1890fb1406e01e83808b6b16d4304864c9e17097c7855019801a01227c2c09b00d13dfe2f385e90ab13de67bc8f8508a23dfa7b5c3031ed5405e1328e2b05fa185c1538c43053940560888313097a) (ReplayFast.packedGroup 6 0x42fc38450cb967609f45bb50c98126011a863c10f0bf20b3a0d0c1a10a75431608782db059d430e220816b0eed43062c583fea17f1bec85e4f6b8be23dac25d50bd84c20af285dc3a317852a3e54786229c8b391402350b9a10e06140df82109beb0b646fa4df78b3a37da815c55720551b360b586cd1e9d0bee09882faa16f019c6e74fa38b463e8a78ec2d91e39008e04780229d53166c7544e5f877a397a7c7c66d1f1d3ede2d08fb68eef14dc3bb8ed4849f093c126808881ab00ec61e80d49f1f184c33182431f1d42d661e8f78a16718642e38664a16300ec1be50af815232aa856c15b214d42ae1f884baa15308dc73250a786120c1c044427584ea423a852c031009532a603f8ca8a14716445fa855e8de3098417586f0a14317c42f980c88133026403645558aaa17ea84fc61d0ab9128625088769f6f142c0c7852c9d0302f40954b4980fe3eda58fc0150216416258cc5011d010afe0e082be83db07040f64b1784c2427a57fc1e51b0929ce5a38aff162d29b60a682ce94cb29945a48a7303d22c7a532ca6503ca07ac5364a6594ca079c58c509f85d60af2773c10d1dcd427611882370b21426e0e082ba94ff2ca453f81eb16b940fe283852d207e426601e852a9b0300946c0509782e6077a6f4c00f1bd142561aa8014a12708ec0f04dbf8aee07126aec2a11b7e0a72436c5071ab9128643884a110d91bc63788272a12308fc0db508f85d60ca25d2c3f508492e865bb8ba10c962e92846c485021a423431284c0a11b12f4845c10d0029422608484bc958714dc41d4a17942e2b0a83ec61d207217ea818c7fb100e0b9c4094cf9a06233e43f750678542415e06185faa0a301fc03e831e969b2d7459481e5169940fe283859519c614b281cc267207130a601b8c289abb35742c8503984d20052818c2ed05e21ff2815c241036d405e5cf864b16e922c624f88b0a003132c3ca4fc380ce10a27d8c5f90539285e50b8af89f4b0bac15d4a1781e6285a7bcc03b01b13dd608484c09ee732b43fe4f67817602f42fd4f4d855218ca760c4f50cf13a8e040808502c9366e134829c9abb16742838d5d0a5a063c295803d0b2a0d546cd845105c217fc75186470cf23b0428385ff0c2a16fc2fd80150176031409584bd02823422760cd9b0b3a141c2ca8d5d0a5614b401e818f06aa3a8c22885d1010600540868f4c9abb16747608d9b0b3a0b842ff85271ece0d046ae4f678a0e16742ca84510ba206440c78d9b0a0e16742ca845101060ff400a810d090a3d3626f84bc9e8718bc5c14f0b85d639aa6cdc59d1b363b02773c48509793b0617082170422016c6964d9b85c2167428385950bfe191c0c7819107fa366c751c4850029366e1fe8015021a13c425e4d9985c2141c2ce81d10b2236640878f7505a2090c330814d1b353a2e1218dfa9b33141c2ce81d11d16164217fc2ff1b313a2e74582e1021e3dd460e82d09d170b8402d824f0429315624183fe8e1731543854e5385ca389a385c70b11a709944694e318936213a45dc49b1175229624d88a4918b104c323470b8fbe1c2c72988c504ba3f72385c3011c621c2a45ec49d117939360df8e4c9cff043c2604e7196ba2e642ea8ba49c9b0f942c0432180fe01f41904b0f8ae615623c6c4ff0af5193662a878d0c9a2c3c2f682db1c992c3e30f8b0e8ebb08d4190464d85b61e34087870b059e0b9416981bf0eba014c3264d478c3a156a326cd471ce2193442c4e719f52414442e4d47915e41444254caf8b562a54705478d8f1a32bc2f682db1a8e39362d28647060217e42788e0e9a8f0c040ac8b0f84ca09b42f685f906020b6c08b82b5021e383c26084d507ea03c482a82ad002e018c27884eb09de29fc20b8b9915e22c3c5c28d811a8e3932737c1890fbd394e45788e510b221d41248f72995f0c040ac8cae9c6317e42698e0e9afb16a47d84caf860219cc13285f30bf2383c2758e5298f71d147e1475d8eba0b6c61b812b001603623c6c70b11a61e3447188e70c160b6c08782cf05a60b940df8fa498ab05641804c4d88d612ba61ac2491dc9234e18082db021e0b3c169823b02a2234a600cee30c9d2fce30a8bf2918b0b6c08788c5059e0c2c18688d297e719cc25385650c61234e180815701120fc42688f7a918b0c0416d810f02a23892083c2db0626041c167478d85b60c042d28fda8ec70c4473882cc88df11bc23380888e170c0433782db021e134c16790151ef640041888f7902ae41f404444c59c620c9a180c4c506011a4e818851c8ca7143c7a643018602208a326c1890e15184608782ce8b6b18043c6441b899612fa180c41b06020b6c08782cf05ca125c30086928a4304fc71244e79d16148220dc41b10590c062da84e70602236a262c41b0bf240fa180c5b50836234c329830110ee11f60878ffa8603238c47384ff05b6043c18082cf05a217e40df8e0f09961932180c10f05ca0c0417f84c5118a055404483f1098211f43088793195d19362d5864d18f615f2329c5b50836239c45888e309fe216c087865310ee099475146538312400c12f860d18aa1bb434384cb08fa383a20dc7630ca60b6c773841b0ec616d427388da97e3334423148e1812e1b4a46fc21d1cdd1d8e16d8ee70ec523463038f0a8ec71d8c2da88d111a621540c484ff0c0a2fca3b1c5b511be)) (q (ReplayFast.packedGroup 6 0x10f45258a4f149a0eec61151cf827a28e28e6c08500fa020c6058a430baa293c682c3d31a09472e0fa8254a39309ec0da51c7812a1ab28e2c0a71485470e1d39184a38306d400780ec9a7f029c69f51bf88620d341f451bd848211542e64c1994aa46f460c8a4aa37b0f147a051bb810e020c324864b14a613bc26f51b98466290c1209188a36f0ae408251b5841e07943ed51b3947246c614b8a46a0af030482b51af82da08940d24c7f98fe011a8d6cd8914ad46ae52690e5149546a6249918ca34f45fc5eb854714a932966528a44a34b162c26051a38aea07828d0c5350ba1467e1d383a9149e13a4528519d98fe06a268fc21f044a290c68f8a409c7f39442198431086e292c5268a5722ea43921acc3591c7d466e09a9199948a0a3c51c5197817e03aa8caca392323050c51d517187a24292736cc1914a906f68c18a43012e00740238695191206f451f821f02d645f40d18a5704f6115c2288a53149a39b456ec13702662b7451c41bda306290c04b801d008e1a5438e842f232214d48c98a5708ae294c2498a39037a050c14b8a3b148e04c48b851938baa290a8c8cd0f149a11448c4518f814239444e39183003a4612198c331148946360788a38a3170cfc52251898baa295a8c3c5d5149d30668c38c191471461e246849314a2294c1ec84eb0955461604a8046a3070e9c1d2839f138e294460b8a48a3030a3c522517f85162912002c0051da945f604b822d22f70e9c7be504b8822412a8bcc1390262294c25b8a3aa2ef293c29a821f0d5210cc21b8a4b14ae45d62a28a549e8f308c5264add9ba628ea52ec12d01dd14f62a1853c94630edc7a348cd919a28841d38bc0919b0e7c1d18a308947128c46649e1905a0bac3ff488397be220a487c94b128a103c48749d993b203d44f04a5994b207a40f28a5c94b329640f38adc90ab215442d517381a21e92563cb07158d2b3e8b98acf0816293a8b9c40f080629328b8c2210d5945be2018098a2db23f420c89009a7717fc69d516b895a26328b4c9c5135e14dc4b35167807a0e0a8b1c5fd22c545962fe82b31225458e1598984883300dc2ff8418a2c31cd439483e888330d5420c4d3d8bfe002c69e515f8bfa0acc492515d904617f424b882aa2b711541cd51599cee39d410b51578bfa0acc47d5155882a3fb28a9c5fd05562642898c037226145461aa8380a29f131c3ce514d818a045280ed01d10193e1e1d3839f14453d7670e837a9dc7002c009838099d300ec6744bfd876614aa13fc2e504fd2ac67718f86953307a40f38a9893db168c5fe49cd8be617dc2ac49cb81e62ac213ac26104e927264e589ed139207944e649ed83ce07a44f649f58be63d724f5c2d705a1272e4e589eb03d627d2706c59f1c19452e2cf852aa293085c68e82189cd71edc26388968f7b1efc73587bc915322a426387baa04b409475641f785b207dc11a82d3028a0222752c42d08520d9c1f28ea482270b6408981cd20d1044e00a811320b1451e1f884d1097509b60e8826d022630c28a2c1d105b23c74035c217013a01aa600c2eb1802423a377c9090dde26ea798c3a7075a3cc44d746ef874e26ba28fc7450dde178c28f51438a6a15aa8a0c095012625f20d3c16b034d327e3038c9f1f0544fe2f18272a0431f7c2ff9020a27b17fc2fe8572a277262c24c8986a1ff105404f90fea27307447154f31934a00f489847238e4605ac10f8f30a26f05ac89ac21f03491c4e38e8712883310641c14de5883e3792899c3b3077a2692898c5ff184144be2fe82ad130906f6078800f037944b630e82a4a25709840e082c0a25314342c85127967e2bd413e8b7a95ab14042d48ad49feb0b9c5ec8327037e3fd23a4c2470e91449614e82a10292419c075512386060d1a890c1890d253d0e7a18bc0a23f168429650a988ae42a288ec3f91ef53b4e22b844f1bad29b60a38a6c96db10cc21b8b6c9bc705c46f14099869a0fa4769836c805700ac04c511b806a387a88cc2f104c60aea807d00f05a514ce2cf8532a22f08f48574fb18be23ec27bec4411ef9445619f8d2c9de7007c1a6840b1de6444e0468046a22317242e684570ccd443e11e81e0a21b111c1cc510b97b20b9c37c451b8ce2429c333436986d2146a771cee31d39442605484f88297052c1ff801101e140b68168836951f2a3c2ee5107837606dc148817ca20b006402a51038166040a880c17f03b12b5e0a282c91b912b3656b84931599437629390dc99eb33d412550ff888a11d287ec22b0e4d43ee1d98ccea1f30d4421c838aa097111482542bd84c60af287bc14b01dd43d610e81e50dc943ce59a827d16e537060528dc0a1e3168429550ef85c216747ed50ed814204f40b250eb82f208e40da50e9827a414a873c0a102c94396226835b073518961aa8624a19b166486650e3888616e2870c3f90981437e26984bca06709040dd4ff389a23fcc25d4693a066177c3495033a066188a86ec03d0331436e0d8819286c717d425e84c106c6189242ac4a310a9436624f885aa173169c637474989fe1d243ac90b90a393f167e2857aa1af00f484a4e23882a388a86ac673094e18c27acc21f1eb1434e09d80a9191d434609d8114a19f168c1294c83827e320a6d9c54d1b650cde11c8088830307740ec81810b1d0cbe19b832f0c8d43362838590a17f) (ReplayFast.packedGroup 6 0x1c4099813114a6291c60e8c191cd208fc52b89c7148628fc0398a4b1efa45f41ce919f08f2293a039c90d14aa309c1cd4005825a00140448e5100e6295c69f919280e70a6400285d1121a04b405f80c1018601cc523865f051a293429a854f0aaa292a146c5870b160a342fd465f853200142e74555825a0014044808b0aaa28fc03c8439183239448c18edb138d0a660398a47017e030c33084bc851b197c14c8f48800b02fc06180051496114c22684c2800b1b5c5278555147e0a340028a41085e02fc51d8079015a1cf452b845708a2294c526813306a21abc35986bf0e62040c26483e68e7b05bc21780bf147601e40048ed50a6e1b3c648872502661d6c5298351089e293236bc28d000a2904217808100e6291c2aa8a3f017e28ec03c84471ac611245258a5714a614dc0998c90851b02fc06191d7149e112422284c2800b01cc5238005148a0a3452e4005885e155451f80bf147601e400486af0d621c8435986bf18fa325439886d714ae1cf422684451496293c29b80050eb710bc040838b0ede1d6a39ec0bf147601e42178555147e1abc35f86b30e621b5c52b8721192a02040398a47015a00240078a4d0e7a078415a8f8b14a6114c2248a4b149e14dc1a88d0f07161d6e4e3839d00991cf6526842f00f21acc39885751c2a10bc008800907da0fac1a8834d0802292c524837f07720ed465289c68daf10bc056800f08aa115c2288a4b14a629347c58351190501ce36b86bf00e602fc51d82e501860304007875b0e7a29023adc131015a46da39ed1a51a3d1b5e03986d7017e28ec09880c3018201e448686af0e7a10cc2188a4b149a153c872473d80e602fc51d813100f21b5c357812d085e1cb672880888daf04b404591d70112112c5274073817e28ec09882e50aaa28fc0608079015a003c0968a570dae022c8eb8089149e111c22484451496294c52685370c9601cc3ad872d21c634042ba8d1f148101ce8eb8a4f0892294c03986bf0e7a040c267811709c230aa36bca570dae02fc51d80790262155451f8d7f0d661cc4358873f18fa00448c08a53234614dc5258a5521ca0e5c8f28a4d076e293c7a58a48a347192c1728555147e030405f8079001e04b487185751a3e29046d681aaa30335fc0088d91149643dc2aa8a3f0a6e02fc51d8079026209ec6454d7f888210f48d546d7825a1b5c30e80ee8daf14d452b80bf147604c41728555147e030c0608079001e24342fd850d1a3e29040b782b90dae071c2bb8a4d19220044096842f086e11041ff8a4f149611b46bf46d7815a1b5c35f81049a3f078476c81da8aab46042aa4c8387da0ad48d14683825a03ba03cc21b001e01e40da868314ae01e44868269190612142a84c8380f2086c5e8c00f036d1a0e03c821b001e06d41178a4722fe01e22aac00f036915462a8855480f328fc115821f148e290c03c8e6883eb12148d24079947e087c521822b148e086c0fa8c83045a295c2288a4d08aa292c1a8845714a6347c52782251482087c521822b148e01e4056801100120ad482a82c9058628ec7c586bd0d821cc41f68f4b0aea29245e88a3d02d61a0c00e89c71b9a29520fac22d14ae1144526845514960d4422b8a53044a290410f8a430456291c10d80ad001e17040ed81e103ea0ad41648a3d147605ac7c586bd0d0600748e04d1f845a295c096844b1a3d32960968ca51ca9465609c8a5d051a291a655c137026646521adc4e5092a10d48eb812d121a1c9c3998cab1caa0d6c226839b23d603bc29f800923db121483e51eb825a12248f4c0eb1471458621b845b149a2b3c6558577069a4582583c013073643941cb8a4d08a6294c2178a55073a0f041e283b714a2271c5248b0709ca479e00f8736a3cb0ef46bf51e3846e022412c84571cf9478621b822f0e41477e5239191826a28e40989190a3b704b407551cf8462478279cc5351e7139d622d812d1832029c1ee84eb23160592655d1d708b62934567843108c51a1611b8caa86631a1409c8a470662367a342c3a723ae110411487270d2a476c3428537147e39d48e74685845211048eb83a70d09476e8eb83a70a6a1a128e9c23304aa113c8ac8a4d1a1e1c7c39491d323ab340452051d3889e293468787250d3a0e9c8eb81f5239f357c51e4dbf845236fa8acc535239e28fc1198f6304b2095416e91590b4215ac1538a44a39f14dc7c4ca571f12291279cc5371cee28fa0bdc0a500a104b60bd89c7025a0e748e78a4b010a01f479c417b825a478c52791cf149602141d883ad23be2942096d1e3149e04b421a91d4825b478c52791d723a605ec51f812d183204fc4e38a4704561aa28ebc0952381474e8e08535239e292c096808523b6474c1ca835323ad476e0bd91db147d474e8e991cf149604b41da91d7a3ca29228e7d1d7239d479600f86aca3c7470452a808500fa34148e951e183ea36f28edc22b23b5477e6f38a48a3bb05fc0f051db827e291a8ecc3bb2219473604991c19832271a0bdc17b01064704522417b983205ea815c54d036d05ee0bd8a57239a271a0bdca3902f640ac52591d7828244562498a5282f705c40bc8a4102f601f409d813f14760b545238a45057244545208a3d1486083c0f287d69e733ce402651d58282294a8e6d1cd23a704f472a51cd94aa473452251c1851e47028e8c441086e)))) (q (q (ReplayFast.packedGroup 6 0x1a5452a91a9090e09ec52886af1b8e271a0dec247010e04b473681bd138d0ade52b8451149a115c529918306a205a48eb842f000a04b40ce817102f228f4520821d03ca0bdc358872111be1b6464a8e37071615e48d48491091e124c2f28a39056e46c217bcadd026e04e48d9429994aa2c1c815428d843e001409686990d961b5c72a827b01e107d622d91cd22ed06a6283853082c700748e680470d2a1b4409682231c6e3df45208337147d040652a8163020229420b1c0a908963412080cc19138e0014096849501d63952055c353146101e600291da80e71c448ea8351087a1c7479c838a809f02ac34240058d06292c0398a3b000a10fc21c82b914a500160fa8a3f0202294c3418a4b000a475c8e6828d149e290c04386a9046e08c452b8a410a6e06ac7828298800b1a0c52580051472123452881f5147e040452980731476013c09a8a47183213ac17b89c714ae01e46ed8a4f22fa290c73283351d4501e6275807f010e353c183810d02c5013e0fa8a3f035209ec0278a470d06292c0808a5305f607d451f8073147601e40078c9118f229040b582c91c6638d451e8e5d03c60c943728a4285f714d429b91ac8353013c523810114a606a417d8a5708ae19848d08322809f1a0c52580051472123452881f5147e01e413e87210d321b2c191838914aa3d3c357804f14790c8e03c81f5191628fa027c04f138d0bee0fa8a3f0d06292c03c82fa835307d451f80790e421b2c0d48a57047a31dc52041a98d06292c03c8537035107d60808a53000a28e403c81f5047208fc11982411482291c5218a57026a47343598731053301cc51d8683149612dc6808a4c83eb0a640808a5300e628ec3418a4b000a28e403c800f01c630644e384b7149a07d434442f788ae19846a742b9896e293214cc10114a6376c527428d825a022c8eb80890892293a0fac535036d04060028a390d06124c52540738d06292c0028a39222a01cc09682b901121a0c525810108663942080c29914ae0404523866105ee290c039812d239a001451c812f00f202b464286bb03ea09ec794832283eb0a3451f8005147204bc17b8a43239a07d429a80791915040617b8a43051a28fc0028a3904fa040217bc29914ae04b411b8d2905730a6452b800514721a0c15c8a4a83eb0a6452b800514721a0c52581f50573115c88a41f58d06292c0028a39025a03fc14c8a5700e60ae413d828d147e09f45238a45222a022400880090cc2174c67f8323065a41540fa82d28573290c0808a470532295c0028a390d06292c24981059b12294a080c073239a0a6452b8005147204bc3418a4b00f2003c0828c85190604043948a41056a07842ba858b149a0d441f641058d06292c096872c80e70a6452b828d147e001451c812f00f202b4121823d148e290415c807302090a661468a3f000a28e40978683149601e429b844105ee0a6452191cd0aaa09f43b78a4685330bdc3418a4b051a28fc0028a39025e02b411882351482291c15c827d0532329a17bc2f7000a28e407285558d06292c2208005147204bc03c828d147e0bee29b8c8a85ef1a0c5258005147204b404591d70112293c2249114851b003c17b828d239a3cfc521428d85ee0bec0078555047208fc5208a47051a320a2aac2f717a10bee3418a4b025a11042198a57149e090485742f7801e0bdc11f917f03690bde00280ff2142003c17b91d7239a293c5218cbd046636d4134833f053d0bde5238a550a8e15543418a4b14ae110400280ff214228e40978079001e04b43588703092612345298a5105f60bdc5218d33197a293c134829f0c5e12bc1e68e7485ef001451c8535148e29542a38a570aaa1a0c5258441025e01e4358870305f61234528849314a61cfc0078c831482040415a81d91f2e16742ba8ed30b7204b432485d509be13a452741018d06292c0028a39025e02b403c848d14a2124c52986b10e06321435d82f7182a0402641c6831496001451c812f015a01e42468a510926294c3588703190a1aec6ce8d67182b045c1928d5085f708e48dc8a41149e46ec17d45558d06292c52b8441000a28e40978079015a09ec2aa8a43239a43ac6428a410d7646da396c42f08661cb252ec447149d1dbe11a823b148629048e68c908eb7291c7248a408d53001451c812d1b2e02ac5238d1904fa28fa341c00514720044354845314a61224528875b0d060e5a3adc6a908a6294c0028a39091229441c78a451af22952354c0110d520e4a39ecdb314a91abe35780468daf4324357c00103451aa60028c19138e3954341c3c114a9197e1de8a548aab08cc00791c8851b09ec0dc40738d7a1b2c0b7827d03450016002828d14ae090451f8073047a290463b827b0d0501ce002828d14ae02fc51d8243148e08f452082b900e602b414cc2990d910a36002828d148608c41198a41147e1554364865f0a6a28b232fc5550d9200141468a43046628fc1188a4102de197c76a8a4a8cbf001404380110735155605f8a3b000a0a345218235148e08c452082b900e602b414cc6bb02090a361468a3f148a0a3c341428d80220a3421b8441149e292c8f28a54851b4734004828d138e175452a8c15149d0a360398079000a021c008812d051a292c29b8dad19150a361cd83930a6a0e743544073800a021c03f80bf1476030c06080790022) (q (ReplayFast.packedGroup 6 0xa4404c8a3d0203463c39e8a4a813305c41ac407780f228e4523813500e6022c0408c19138e395472881af1492379c52583a702c501ce0398101149e026403c8a39026a04dc5238a53183a4622039c101149e01dc04c8073147e087c60c89c7239a041452481af803e0eb4356410580ee0414525809900e628fc10f91cd06a61c840828a4b035e0e4c0808a4f020a292c04c8455231106be60c89c7013201cc51f8101149e1a640968a49020a292c1ce83b5051904b600f83ad2309040608081c7020a292c10281bd149a295c0828a4b088e04b40e381f5035e3924520857700e628fc03b8a2d0d921ca423a840107d507d60828a4b088e01dc04c8073147e087c8e6812d045232440fa875a8453041452581c7040b14d488641f580ee02640398a3f043e4734002812d08b2322a0d7ca47027206ba0e3c1050cbe292a0dec1051496197c61140779832271c03c8e55085e0414525807714a610d467b8a4e80ef474452b810514963db45248077149e0eec8ba8e6080ef30644e38077020a292c04c8073147e10c41d68a4d03ea4392070c27b000a04b4070918c81c7001409680e323d106be6088a52820b001409680eb020a293c0d7810114ad06be60c89c7013201cc51f8a39020a293c10f91cd1efa0e741d4849314a2294c2748c0e820b0e1c04c8073147e30644e3812d22fa06f452b81051ede29020b1c7210d5a1b2c00080e5034504160398a3f1832271c04c821f086647341d38edb0a6a45f452b8387037a058c5238243035e04146d88a38820b04dc08241af80e628fc0b784330132087c8e68005025a1c8436581a301ca47a20b1c073147e05bc2198099043e4734002812d23221c843658459034501ce04c81c70482295c8c381c70132058c1ce823f148e090452b821b239a30644e38a55077a0f245258a490882007c02386ad0d2a04e4098807314a60ae451d416d803a07940b680470d2a1a6c36886eb1c6e070c12582e90b5a1c9a0b1ca5502c6348c5254163838e08e4520823f148e090452b821b0132473422081af02c629348258355082215d4866837f22f200f43588a3d0db238da0b1c1c7047229041208a570aee06bc04380991832271c1028a3d0922058a102c1711c8106be60c89c714920e8c0d781c70472290404c8247040a3d7c8da8a3c840b30644e38a490746007c0e3824114ae110411f8a470436081404c420789e612c2102d1cd1832271c8cd86ac835f071c1208a57088208e40438099239a30644e385350a8206bc1028a4d0ba6292400f834b0746377a102ca571482091c60c89c707ca15dc2cb8817074629247208a3d041e07943f341c7838e081452541c7838e293c0968d34840b071c527812d040a34c45294205800a04b4249832c838f295404c81c70a8e46220e3c20514960264123812d232606dc15b80888133290c52a8207038e293c04c8a3f046608162a682988133071c52791d71486081c04c812d148a08a468e8205085e114c22a8a3d14a6295c0b58ed7045a31f411a8c78845329140e38a4f23ae290c1038099025a29041128a2d0d9631f41148089085e114c3588a53046b46547638a388453475c11b823514ae291c8ef91e0840b0bec52141c7948604b452a8207088e346451f81c71a3a29040b783bd08f2040452b8e5f0132094c86781e3040a1b246468dbf1e8d081612991af035628f413d8205148a3f6c15541c794aa081c22383bd121a0d6c0808a57025a347452082291cbe100404c816f04aa08d41988a47082610745268a49087a15dc1a683e90e561cbc36586d90e7e06ac0e382f10b71081e8c5820686b711d45f68478840f123c52a835b040e292c60c89c70af229342e98a490746292c52a820706b615e452685d314920d2c080855514ad174e1e48f2c8af3292c1ad810114ae1104103809906a212441c5871f191a0964129823103c629040b78dbe8aab11043bb90c302de28f48e78a40892330644e3839d075211e42798a50891f331c51f435b86b6293a22cc27b04fa46321adc207025a346451f8a4b1f1208b460c89c723ae45ea19cd0eb196e085a198c90d0671081e04c8a4b1832271c486835b149e0cc46d38d2d08a2293468787250d3a470c00e8a3d040e0ce2198c42f149630644e3809906b6293c8eb83a70cfa3bd4043890d14ae3b5451f8459149a113c529833114823b3c12c83398672291222cc42f1496026460c89c706b6293c1d391d71dea19f452b8ed5147e29541f291d308b10d6e043835a889315dc3b5435ba31636d204cc449147e14d452a918b1a5a295c29b8a4b06b6388404c8a4f1cbe301c6e782528133462c7cc8a55231634b452b8449147e14dc525853506b638845268c19138e290404c8c6d149102662bb845b087a007c1d68acf013214642b6435b873a112451f8a55231634b452b822d077a0edc5278a4906b604b468e8a410a6a4394527812d22c213840b2435b88a6294c1db8a49078229441ce8c19138e32ac1ad418d82d600748c2818d0d8a1a6a224c53514aa04b4119808908924564525444984660a6452e41a7834e0fb600e8c7e866f1c9434e918482fb05f40db432da33246a2191c03100910bee11891ca82f70f5c0bd42f788660e7c68b41bd949628fc17b81bd14790bde10f91d7085e0204002812d0baa295c22b8a53230632ac358872718fa) (ReplayFast.packedGroup 6 0x2b7202cc431080e118c668805897630d2c64b4baf9762124c2448bae97632ec42468bb4992f110464b4b018cde42ca530c5fb14bf12142418014819317d406446af94be1abc530840f160134162d1832c979710cc21b8431179534063f4824910210dce1aa8373219a0ffa67fc02f032d33ee0a084f897732ee43b54cf78cde3d4c48684f895ab180c56a4ccf806a065a663c16f044a0712662c59d0a2a073c2c849cb9396281265ec047152a006c0004cb785b207446094cab88a24302163c145058e4532653c3a71eb11ebe03e808508f11eb63d687af0f713296201857a99430b5c1664be597be2f947ec4c9199e20a922b7c56f17452a6654c800099170c6c82a8e24983b0fec25f84c1183a17d42cb4c838cca42a43334721843a1c8257bc48709122bda63fc4291c0a109263dc61b09a63d4a002c3f9000931e6341855e865303fc1944c73839e14540c14c639eb60dcc2b84c5ba13a36d260cc60718c930562dd8dd6981f158c7844bfd85d62f42194d0bf06512fb627c84cb15612a2e09f85d293bb277407b8a8a97a30ca46628cb48f9f03443e74bcd827a1f325dcc5bf1bad2ede7db90748f670ef45fe47ad8f5a1ebe3d987bf05e21eba3e6d10902b9194e06887cc8193032432942bd85ce0af23d9c2eb05ce1eca381c5f70e0509a62fb826920e92d2e6e0842c844f08ac1138b2c963f3ae425d490d81522432520c6d114812c6e10f8e42960f05046d74a53801e294a57ec59f1c11193628c864c95c310e477c4add880646fa56dc55723792b4e09e8ca0952b00648894a75888a388a476c61f11d929be3398fac89af19bc26b4a678b3236a252ec09f1bc9296e7c9857294b30b6c58f4a5784d2419a52ac6151f5d294e004908c917b127c45e4a5189ba4052527c267205d29366118ccf0851292e04d8f36949300e462d4a4783ce4412513c4451e59286e11e858b1be123362f88f56856f0adc46683a9074a0e8450f42b7856e286c1d783ab144d286e5db83b114350ade15b8bb8948b3bdc5c54a43847e06ea514c2e71451290618085a31d9128fe28c856a8d6719c43594a3d82e6443a51dc5651d3128e60a08d4a946306c40c14a2984c60a024f1ca950c4514e61cf8538938f168c6ff490d8896040a29cc4fd0a710ade15b8bcc88eb442423a84f891bf0dec1c080370851205e2cf83f506e210aa335c4dd097e12ec0a285f10cd51f9e3f3808909ba146a3f3c4db0b823f4a3ddc2db021e41aa3bbc219041e0b64887476f8b5631ec756476b8b2a163c3adc23d0ba11cfe01d83808d4b1a9452c8a5a8e7b029c0b2473183ae060a13bc26104ed1cbe16d810f186d1cb67bc852e8e070a7c150823f02f91b96292856c8d671acc33346d18b363b220d4c59903511b1633882d7224514760c4874518c244fc28e44fb89f6177c74785908d8306f42fa90e08d7f318c70546bb81a21eea35ac5472065135e30c84d70b8a198a359c671068e42a433246b1943e101c50e46af94be2bf2354c03b1fbe0e02352c05314b22b6c0f58ae08d13024400c8de11a1d1a1602981e714e51a0e1af83928cfb01fc6d2406f813601ba330c6771d61197e2d590868bcb186433345d39ad2199a2d6c039006a04aa2bcc1c120c515562be8e79057503ee06880fb0d6a3a1a26ac55f0b4e3cd2248c4d52111123e2cd8efc88b3179c5f6443d802607640ef823d1e89107628a81bc87d700bc02543878b3a074416c821686ff14142b18e1286b709047fe4333889e398a080c10114ea299c0f28a6e866318f43228346865b11ac21642fb95de2ae40798a0a85d341941748a8901f2278a174c0f701ea276a15cc5f10bf20a7a15bc8cd075a28a214cc61702860a7a148c22519210a366ad8272846b16a42eb42298b4214c2109c5a7219908162cc81d71d3e36a20ffc36707ca42da0fdc1c1223107d62cd86190be2438470881091da6137a0e3c59d03a216520dec3f91b5506be04f80688347168c7e141638bee17bc14e4105886a04e439341038486399a001c4350122101c08186c10d7e1cc435283e70006015a080c101169607a4590410183d6079c58d40e38b921744228859480ef0b6c03b40e1882a01ba03cc49315a501de0318b1e80e70fcc002c59b1bad00060008073014e290c1108a47043a29041118a57043e469c51f400180e638fc0008a3f00ee291414582128003000451e816b000a1a5464481a300e6022c0708726800b000451e8c19138e007403c807301023954728812d23860404524400180021b2c039808b01c61c82000c07300f230644e38e51020a1a540968a49007a000403b8a45066639540d1827b19f62952000cc19138e04b4524800502d2000400a91c306a6292a082c07700f228e4522833300e6022c4868c890e4e03840978137034631dc51d8a5302d2290471981fb059207fc6b990508203379c525407780e64714039808b1832271c03c8a39148e04d439086cb0e4e1a540408105149201dc51f827d19161b5c0b185350086470c6b88a4a80ef01dc03c8a39148e04d4039808b0e4e1a540828a4900fe31cc0808a3c820b01cc60c89c7025a394203bca4700ee041451f410180e60204080410580f228e409a8073011630644e387270d2a058c082812d1491058e7288072820b01e451c813500e6022c3938695010200144868a45050e))) (q (q (ReplayFast.packedGroup 6 0x181c310877b18c216da07ec3d30ae50336412819f0c0e18843bd86fb019a03f432686d4819b181c310877b0e8a3ab4739839d01991e0e10b8fe3043116a618086d481fb181c31087850e1e1dec6308cde819b03f406641a58ad62e8a0cfc6070c421dec3a285a90f021a3c3aa8779101a13fc7418ead033e062c4048ca503491b563ef8f190ffd1a462f88f528b6f3a243ce45a9901a407474141a589fe181c12f81a511a108d642588ad0af222220e1d1211089068633e8d08833f229c27f9025030a0d9c72640fd81ca2f7c3bc86f714521e0c34887810d1e1d443038501034235e456a85a9046a14ec0cf81c30daa306407e8699003646120d0c5010b6e0682066c77b18c21de47c180cd1d0d14e62d485390469291e0468a469e6317d425e4f2d873a3cc2706c5091c191a1e2f986869a8f14446a34e1385b2384a583c0a9160d294e0088a52862f19bc18b45098a123cb214cc2a705313d363398f4c82db08740b64685848e1a12344c4070d111b5e10f86d6800704cc001444f8b3a45120a5c44f02953df61168f7c9eaf166481f486d8b3a21b26bec60f1af90336013825f019939367118e4d216d348e22f8bda977717c463c4a8b97822d9c2ea8bc88d0f17e47ab90de8a0717145dd448180c600fa23fc49b117d069624081a486270bac7d4431186260c4404442838cde134c5458f52850317ec7b38d22819b03340d2c6f701ca0a04141816b04560694364867f0a0611fc3434f9985e2389a5f2c5ab17c93e4e31e863f0421385e2698e16919f42043ef48c38fbe21c6795880a892f125c43847c9919e131c3e447cb8f9613244614f8b9a4e43e27c4cae901ee2812085c10b002921f6303860310f929b60888f89097e17e45364f89822213024e6c5ed139939ee2808e7a9f0f3fb482583e09edf21c426387b09ed7453c4114b1f8bde2c7a7abc4d3058e3d4a7a7c6010c9d3d2e2ff859f1ac93d1e30c8dce9e8b134c0ad851a9e7f035c0004f3999f2193a58fc5f509a62c7c6e34f3785c23a3279ad15b1b22198a796c37122953bde73b8ef69e53030c14f4f0d84d2298275bc61b1b76199412082a48aff07048958eb70afd3c26132872e9e0b19dc5fc472d99961cb257fc37120722984282861d15fd3bf60d88a5e9df32064264879c976f16845db4ef7836e08cc1084dbd846636f223bc07f010e11da767cecf0a5d3b6e1a186468b9f06cc2e74821904213243d04aff9a2e410244bd07b1045136624b8896862f186c18b84d90ccd1afe70587850e1e1dec37d82eb0d7e2bfc66c4ed59bf235ca0bec2b902f906060c085928cab01f432a4ecf9a6e0f7a764c49710453ac6185830d01113a3e1088ccf042931260a18c489c5b32b47168cd89d17050c1524e818362427a73cc4570ca139d61108104899b133424b8f349cdb068c77d803d22a12f461768bd09ccf0ff42c74e638b561d226e2c5bd0b7e0222566cacd1bad05fe0bf81de9b7744443324c83848e3c725cac07f1b892e06334813f1b7529ee5c88ba709262bd253bc081010a05724eac671066a320a4e9cb9513a6101c2018a7693a72e042078a7a8d631ac44ea8403081e274a5caca7d172a102c5c14e5f89b217343344cdf9f06061466f4753838216a483187531dfd2c0618a8b009c670fe47194cdf99be358a711c2e11c4535166a282109b63374c8744c798bea17e463c47db83d61f6a582c15b01112c0e2698db08e9f1d543a74aed96062c143178aec9cbb134c708470b938e1b443854c5589a6437c62a84be959b308c2af4a93959a2a4a72acdc9097d30be2d18c2e9ca3019c77d90b721a604aa721c327037e091c7504e4189a6373c23a85f11fe5146e30c84d70a3508ee0f0910f0476199271fc50d214538f62d18fe69c67166c60a4d11806e3442711c5a300ce085a3a4c68f0e92176270cc5e10575385e30c8fd709ae3a2c7a9465985b21962709c1d1204e071a707c2db218e39fa704ce0905924382704c59b07f206f42c9850d1b113796708911d0bea2b5a6f0c45709bd2b5e1fc81bd15ae12fa2c3c4d30bea17bc25d85871b8d377e16d8e189b9f134c67bccf71b8f134c71e4db59e5636ce8418efe842706fc1094db19ed641326d7c5bb1d5d36b61fc859b1c2212fc5fd8485022936a62ce864686c307340338da906ae0d846e74da985b6296400a82c91d01369e7bb8e0f039a297a2bec6190bca198c17285a70576178c2be4da58b3e10b258dc13b023e0572151c2a3163536760538f989a8f06c46a349d1a0ae03aa358c6b113a135f62808d7c9b2f16742c84d7f9392299407b86a49af316a477f4d7385b63c326b8cc890d2a43226b4c7451d59359e2028384975f187c1594afb975e2bea60cc25f1831358e17080670b4608626adc2e10b423f6a578d0cb15e1354630389e29a9713f48274d35891e17d47084af9975e2be2699c5f914be075c1694d31807641da32cc59d03a2385c16885ed0bee09940a686470cb237da5e7c5fb059644025ddd0a70d6528ae5158a3321762f3a4e6c5f70be617e42ae9085139928ae5dd8f87145534a687b8c931fc9348e063906a994b16a465285d69a2f142c0b8852c99a3101c68a4c978c7613e25dacbb514fa025c5384bb5811e02445ad471387020df42cf8f08804b103c012839f06960bdc389836c95bb0b6416644318aee) (ReplayFast.packedGroup 6 0x1ffc13885bf20d607645a687ea86c70b6c0879078862702046548c78846b08d46578313204908d642c86bf17b6224c22f888e835b189c3c08ff710421f2c3478249109d039e44b849f20ea3be4073866f1e6e17fc2488571062e3124313877b0eaa31ec1728ebb0469058e1328e8b059d039e24f85711df241d424885ff0c3e0d8c42b85a105c214bc11485f70bde142c0d682b30e06058c6ae80e7210914be77c885705c20d8c83a861f0a5e15c42488377115a447c700911f0bde16842ff82b30e0606b4720816301ce420a456c5a103c60e7428c83cd07a20f241598b29141a2e640c68b3b035b06b477b4857a0ea15c41b1885690a30acc1298e7086c73be42b8849104ca0d8c1328a530e5e002c06c87ba80b3024402c452fa0ea15c447686230ef22f8c29788511176229423f8e2705d6126a297cef90a5e15c4248826506c5214683a861f095e42221b1c2e1021e0d8c6188229039a38ec6988a5e8a5f41d447686230f021a3c2b8885110ae15c430f8ef90a5e1242428c8a51f123bfc718452f84ca043c3978363202214ba2d4c8bb114a11fc8388e308ae3124430f8f5b0b5215c40d48f5b079a337a2d4c49f20ea3be40d485a91e6e214427888ad1dce3a7a2d4d0750b52189a624c61b04ca0c3c7668eb718922742844c57105662e8a381c2b30e0541ae7d282eb037e41aa842d0932107336c1084c6b810e31aa140c36f0bfe40e41408e9ea10306c4152507b8af220fa381c5f50e0541de0ac8ef88f971f2c65788209c77130431284bc86af1874808837d06ae0d4c71d8f97221e157a83acef902b2225a3e1cbdf0f8528c61338a3097ef187462181dd17ee05fc0438c789c833e5c88f8fb72126058a6cdc2fd2125322e6cd8cf105351ace182861b0d6512463f98897093e3be42488159019912467ad81a9092219bc2698d330c3e322a248c5991df217fc30386210ef606a424886fb0ffe20b47428213223134ce1e483cd09f1322e3378e4089233c1416d810f1f7e359469890591a6612446454d238b762222463c56320d922fe1fc848f038e1dac22b80851ca9113e2278037070d22b64568f5a914f0fe4247876b1f3e112c63f41ad9cee06b46a24851839e21b229dc05b00c2371429d484f909e21444538858916722cc42e88c71a4622fa42bc6270ef22f8c3c0868f0ef61d5442b8234a06b39dc81a506ba1724332833c9e1101514be2b8852ea0c713243db50578a7a153c515905187be2052827c46d0859331e7008a609697305c3228c81169530ce6408c33042931de63b8c999932331a566c50d159940fe7d58570a0630754044502f86e214ca815c5c30b820222183c671060e42ca064c5f70191409e2b18f188caf0fe487084bf0bea195c2474c6398c606a2562c2b11589409612487d6a02b2afc57a80f314210c2618481149cbf19c404180850612397a7fec46f08513fce1bc853084af095c3344fe99f1e17327f3ca2b10293f8e22886629e2716542c785c31cb539062578e409ccf13748444e5d803a470a54bca99152d37ae78982ce8a772b44733801489fb13f429d4bd988ae1daa457c5af1dfd08d611a88ae90af3e2477f884910ae3c2c42e47c58bae116c3e2431598f60c5c2698a63062a37ac72a42bd857a1b045ec4ad789a6161c72e8ad70d211b060df80ff0d8128ce26585a71a691ac62868e4717ea156a357ca330d6203cc3574fd9859a051416949c98d4a03cc4e44fd781f228127e1c3d708593efe087848307fa13027d9c0871fd13e267c48fad8b563efa21ec513087a2f0a7cfc07f010217427c4cfb311c901ae03582109da333e48184e218b3636ac788858e9163436412488b097a73e245bb4b118ce618d20c0c3951da2388404381808b23151c2c848eb826e2c423c6c78d11d615ea5e1c3f71b550fbe7cf84bc86cb0fbc1b24acf841e08642ce91dc958f15cc56249cb93962ba2562c4b11f5928d65778b7504fa2ce2519cacf158e2b12511ca3514460ebc1d58a329447288c1d88bc2978f00441c04a35978e2f4c1d68a349f5f03943fc4f1382860a6a777ceef1e253eb679e8ba29f073e0c4f74fa99c7a15ca78acb3b01ee2b7a68fcf151a3d3c4e5c68f1314193e0e59a83a716713c6661185451c293c4611e81d89e032d645ab83a313f53bc65bc8af304fa2cf22a4c5490d05373e03f808302bd340e681815e946f006c00c8000945f27e451b8577145d28764fb8a250aee2872522ca451b9e3c045054eef9dde282c1d28a089ddf0ea47884ead9b1e39847ca4d1f9a3e2e1274cc0e50fe5398e2b08e989c9b168c79d4dcf9de20e7c5034d7b9dde2e6a68fca0d07462e32150d0910541036e01d80db0e7d337e30d8dce994b1e94264885097cb33ec6bd4bdf862e186c5d284d31b8e395422883ff18aa004408a4ba5861e31ea531c61b1b8d1f163a287551d5a1f143c64a299ac6388c11891dc91a344843d1488d8b46398a24dc49b1119230e03f8d1e915b187c2b848a78b56298a444c4d31fad14ce2cf8f070a651f861788fa8819b127c06688288dab167c1b88ba4819b03343f9419f898e1f82066c0cd033d19362938efa819b033430386210b531e1438788c2819b202c5f285a9019a17fc17085a11aca20b22d4c6070c421e14387877b0df6318440585a919be225a2dbcd631b3a388a066c0cd033f)) (q (ReplayFast.packedGroup 6 0x166c16d83f31ffe12c2226d12100d6212c03580cd10920af40e143f3821e195a181c83d20f6201a140c4db215509c61998fe284bf3f04555406b800e41d416f861f0a32097c035867104e2168c6178fb90bda041c14083f2820f19c416f8303020e1d8c8268e790cc90fce16f86710b463ee44ea818b9d42062c6b14271800e146483a806b04be116430f82af158e0b7c0aa814f095a2e8c2b58619060e09c44ea846d1ce10c4618888eb15b10c46097813315e501de26d85c51d5d01ae00382df20ea053c03b85a300ce097c30f851905020abc563806b0ef60c441a2824d0672093c623804f08da068c22688c113da15ac4c8431180ce14647508d63037e06147b08ccb025603fc70d831080d732d4035862286231d1437d8e831be6226a140c14f055e2b1c140824d049e11b41f981a28503168c0338ea11ac6073c0e5819706ea413a027ccfd009e342c0d1407780ee097c0038301064a0a041888783200e16a43f088448623187c26c8855092e098c7ee4281a242216203bc25f000e41d430f85190b360a041578ac7062217a42898515065e29641ba807686230b7c1a7428184be41d4003814f06220a0203bc5150a2617dc2cd8ca100ee163421544b187f239fa22cc61f224221521a7c3f9091e44745368de0862317d42cd83f91c224384090855308510a060038155029e41d42cd83f9091e06f47108dc51ee2445c005876b1b5a12fc7628ea684ff0fe408484be84bf0564003423b80263eea0c5c1730475061e6378a330b69001e77c8007019a061c0c5827f0502181c3119121193e06140cf87810d1e1dec3a2859b15ae0fe412f8c1506ce3c0c263885e8503181c3119121193e1dec3c081850e8a1a3c0cf859b07f2097c60a83671e061e9a13fc187000e03340c58ef90c0e188c3bd86fb15ae22a415e8e6a84bf0fe42cd8c411d52116c04f85d70b4e34d4335859309b640c20cfc59b05b207441c3806500be0a0482a90691fb20c4481583f30b25062e0c380071df2033456b8f6e830f001c0668ef9030e062c890819f193e061404e885c833f061c0c58607000e188c89087850e1e033477c8c9f030a027474e884a813b0b640e88f1d070e0a04032905520d23ecc04e418b830e001c0668ef92242062c134884683173be400381872242062c0668cb50f0a1c3c4228693030a320c195418b819a09a442141878316061c30386230ef631847444187800e181c311877b0df63be406687ad030e0af45e887b8830f181c311877917c61efc3da81870f79062e5f0818b10ce12c443c418b800e21aa0c3c50d0a5d033e0328380800f3dac0038b030e61001e7b58ef9033e168c381840108b2140c3f9873104be34940c3818b0c0e19dc16e84ff1832188c72c80cf0ef61e043bc87710ea21a3c37b834f0cf6001c63e87490a72169c76b827f0cc9140e77c819f08b20b742d187030a061e6c30387a10c461e043a485a71b8d067e381851b0f3244840cf479991a2097c7ee87a48a371e6433b8ef90e0613fc2ba849f0c4e1dec269875502b6146c72f8e5507ca0fc42bd90a71d211e662818783a2422172381c6bf10521e0c3988ef90b460fe43818c1506ce3acc3e447839df22b5c398c50310591c0e33882dd0b460fe46868ea90bce17a402f859503961f9a35fd1210fbd140e65a85030d7e0b743c0888d1df1140e28188288d7f140c1928cb50ef22f8c300900710b216a47cc88448b5332d43bd87451d0613fc3c0868f0eaa16ac82f9061030e23842eb4571812e3022134c3f9038e384c2fa82688a073dac77c859b0a0630b42f4867705ba2fbc29d45039df2140c2868571038614bc89088488ae3166c33085eb0a77123c70885a7200114be65a877b0df63a1488c85a7037e391a281ccb50ef63be437d8c610a5e140c0e18e872242046c63a88488a5f166c32486610bd2229a281c51922421e8c3cc8c9e86fb09ac1be44b18f0a1c3c8474491837e3e921bec5150e610d8e1708e5086af144451842818a262f0a138c6190a0509a67048de484b310cc6534235810230720fbc26704d105b6049816c813b02740fb42299f023f4a073c25f04c21fb2035c60710f1016e2b989908063039c28281ad045241d42d08c0f092217fc30f823500d600c402d82e10f8500c62d08c0f0a0a08a48088c3d1a4630541aa9095216200c425482b319d60ba2035c23501ce14140d682290b42303c83a84910bfe09c402d82e11df1016e808861d0f0600dc1ab837d00d608441a9805b04b234b40d9855e84e3039c28281ad045216846078c3d202241d430f8ef905c221b474681cb0cf209c40428dfa84e30b8429d8cd3043108d60738505035a08a42d08c0f0922187483a85ff04ca0b646dc8037042e367410c41ad81ce08d430f907501ce06b41388491112e385c3e142719a4616ec25884731e7a21420d6c0e7035a08d6607837f0ac6231c83a861f0922094c1598b5f1162187c15986450ac618742828ba3076a427c0d882811df106b683a80e70c3e09c42d486270f021a3c24885ff0a0a0acc0d688b3046a202a0d6c5a90c3a099489281ad03623c22138c0e720ea187c2cc81a9181e42d412990a5056609c471888a5049227ec07c8aaa84e341d40738599181e06a430f86270ef612447ad861d216a0acc77c836310161bec1299011095e3c645948abb1c7e) (ReplayFast.packedGroup 6 0x19c17085ff0a1235841b1856f1f3619347db839114be04347738e670256196c39e81650176230c750464d9df614ec29385b68adf14ec5838ee70cb10d8e29d85a1002200341b88c6902ca020c06c83628a1314ec2ff85090cf227b2284c53b1d461934284856f0e01193629d85671f9619342db47018a76196647685b68adf14ec7518d4d1dcd14ee03382e10a7606440c7856f0256196400880d88cb30b84033853b0322063c0a7856f025605642ff8c2f002a02f41f7456f902e422a29dcd630b4217fc6db452f8cb23dda194c329019632c43768c6119461c247218d848653019c1708329025511b623681a289a317fc3cc44a98f8e0084329432d914a2be202fcad709a6168c33785eb0c86179c25e8dc70cce0514121832d00be3e44053821485f3180c6a5900485332724115c731152d075679e84a90add064e2cd8c7e822308ac2cc850702220a6483a8193207e3d6a0c9d0751c56075c11582d70b3217fc32381d522723fec6728193007a10ac86988a684570b5c088913905fa0a642b5819520ea08ac4a88b2b1a1a19c44ee85f10bde14ba115d075053204442b582d71c56075c13287bd05fa08ac68682f906860a6a17cc1431ff508ae268907505ae38ac0eb826502221ef417e827b1336259c11582f90e021b2c78d42f985fa266c2f485eb056a0c9413d853b05f113460889139053213442ff856b13cb0654816895089a30b5c71581d704ca04443de8a311db60bf408882d71c56075c13287bd1462279430d85f11ff607542c2847d09a228e425d44d1827612ec2688b0494630bf416b82651bd5044623e811107f23be2088c11108fa17ac16b8a310cee3daa518cd0d1df104467fd81110c3a0994286847d1c56075425d85fb0c82375c7698641222e34242148ef88dfb0aec37e86ff0eb21e5c2aa90870bbe193c41c4a178c3e40bc0184a0f85be17fc3388d6093f3053472449e98c2a411a3f0c6150fc1113e2838d9903a206a40de844e93cb0b5c4eec265206a058a4e7c61d0a0a14248a583792082436c38944058bb610142bd47cb8f9620324e6c5f90be242024c7c4d7062e2c0404441138322044a476c191031e0052475cb3917162b0c5cf48e18482441c2a88547050e2732468c21f1e35232620788bf873e1a8c38b8c9506960bdc1b68535147d229e31e842c842f18fc31e825319ae347410b47838602077227dc06b019913b6180909687e70fcc1fc90b70f0512c62cd88bf114d12462f1849109f5125e16d859b07f212c488e8a6d0bd617d427684969183167c7d548bb8cee380a13fc27f1b5922ce03f807d063122c62a28e60915b023c39048a9827e05047f2435f86be3cd2452caf715f5225627590d10979224e55489f901e62b8a447c0871a25223650b89dd01f203d44f2486b99ae1cf242fd0eb1ec6083a290c5211db121660048bc690af3a8c7e54855948640cc628485381ca1fba428c6171621213e4f48b0d074e2c2a423ca79139e0e9c53e4845827a195a421cd7b141d20f631f812b0276439a410c44b0ba1201e30d8305191639f22d4c5f10b511f9e22b8cba8fc3158431947cb84921f8a3e4c1591e791f160e683568f8705bc11286aa8f7f3fa47ca47bd9cee424416647b998a609da1c8cfb7002a0644706436587220d92285c5a10a16063c29847b58b5e1824265847a8f5b112c3b547a58bfa1e923d3cf290bf51e9633689ec8f470fe47ab47a18c2e19cc319435d86ba12ea3cdc8951192214c46582611cf51e662cc8f0489c7410c2718ee88f07167c28381a907f23c4a2bfce0b0ef61d5437d857e830f061c0a381bd05ca2fd47d8457fa0b616ac265857e8ee3141c24745918a1a2fd42c8430386061faa3b1c37106f240e23a8d16707bd16ee2dd8e3e83ff1dbc0ff8fc48e9335746388769053e020c075417d8c2e17f40be829a8e63000454c81eb1545145e4e8851701d50a6613282fd05323fea381c215043205cc6cd46f785be0a6c1988f970242085233dc4dd1cf919ae26883f11ca9195e0a183ee86eb0dd40318ea88cab166c1fc800b00c6388421485f5182238422e2c2eb186916a62fa85f92249017603f859b15ae01741fc8ffc87ef0fdc85b458d86f628aa29ccc23149a10aa0a3ce11091e06f48708655028e3dc2297c59b1c220fe422c41af87f231047548e21001606ba28dcdc50ab5144e03283751a09136e8498f97053911362d587c4865b451c04442b18c7e414a0d2c0631f4d008624f844d00d60334003861f00420694158832d08d60fe40d141a5800e01ac0668021089a13d42758bff1c21008630f806b0562094c22680cd000e1464010832d08d605440ab81a51b8a39c2196c61f0a3215cc5d14021889a01ac066861f000e144c25784eb09ea0ac4270859b08020e741968991173a2e9c6868f27086a2d2c09380210e6e2842196c4eb09ea0ac4270859b08020f3419684db1e4d144e30f8c4d0899140e0e78e2289b70e744c5898f132210d41e683d9225e479c47d44978b3610a42c78dab00ba3dc222ccbd90b1d113603580cd000e187c28c844d0b6e061422c84db193e125a26dc067055a0fe475481a3078e0f245d144d999ba2a5222cc57315890d3e1f9834e889b3b2403586270ef61bec066800708b20fcc226445980d6001c066834f0f0633e40c3434f85b612c42fa834e87e7))))) (q (q (q (ReplayFast.packedGroup 6 0x41c30f81d50c7a04241fc850d0b2a06fc3028f3d0c421dec37d87f31ed6013c0f181a50ffe44644164109820e01ac03b81f1021221cc0c588dc8213041c03b81471ed6013c0f181a50c3e3f3408481ed10ce12842bf887883db3dac02781e3034a041c30386230ef61bec3ff81fb03d904260f8810700ee04244728e8510e907c641485ab03db01dc41641d5820e01ac03b81471ed60b7c701887311ba062c2d380050b56236203bc1471ed6013c0f181a5020e283c33881ed060e01dc0ea806b113221cc46c860703823f1c3388077060e1bec3aa857d09ba19420eac67b0ca1051e7b5804f03c606940838147141e19c40f681d50be217e424281f100d60c147b28e7d192209046dd41f1809e226446c81c115aa235a0eac107009e0754035889910e621f446c82630c4607043bd86fb0eaa0b0407f84c107ca160428088d683ab041c7b287ff104e169c0ea41ed8ce2166c1fc815504fe311c5fd858f0b2a3dd47b841d5809e180c311877b0eaa2c64027901311b1051e0838f6b009e078c0d287ff104e0754301859b07f204340a38ad1037a188c22c81bf0ef612fc37d8fe083ab013c0f187ff104e180c311877b0f021de43aa868f17c60c0c2bc84e31061068e0e0817683173dac02781e3034a226417881071e9e15bc3c888d90df607ea083c10710563dac2ff82df0cea358444b4107820e20920bbc5ab0576155437f85df0c9d041e7b582df020e38a4415414786ea1952083c82b112e013c0c481e31ed606942cd87ff04c220a40e0810705ca360a083c04f038209847b581e3034a06240a382470662041c0a784e71f6a1bcc1b380ff0dc21d640f88ded210e014c1f285a7084e12fc6288552828f09840278189051a07b2084cf6b009e078c180889a820f013c0c482a7195a400c433404f820e1f7c44b81771ed611f40a3804f1eca148419f864c809f051c7b5810702ee11f444b87df00ce168c29d82df009e17ac31d85ed0bce042419f8ea11ac61c0c7cb8f61029e3ad2084c0670b460b7c0a78109049a093c1f8836307dd04263818346809f051c7b5810702ee11f444b87df0b460b7c3238343009e17d42fb85ef1452309426d83451d41013e7b581770fbe225c2d18067020e0b7c323834308fa051c027853b0a2e0424043808507e211b40ea85390c3a2c3a084cf6b02ee1f7c44b85a3020e0b7c3238343028e04240c585a308fa053c1978db7108a1bdc1f7418b8b460b7c3238067097204ac197834319de0ae2084c7df112e05dc7b5818b0be217e424281a31ac6042412741a3912e1f7c7b590b702ee0d640b98109049e3a820c5c4bb1eea137a0a3cf6b020e05dc23e88970fbe019c2d1853b05be0434754818b0502051c32382d1037a068c25141478bd617a40a341a3839e3ef2083c8970fbe168c7b5817705be041c1fc834f0346062c140844b03ea17ac2f48f75177219420fac3f903460b7c1a7818b0502112c0338ea9021a168c32382d1037a1dac0e781f5094609bc1ac44a3868a358a168c5f70bde14542c483591c450a060338ea9021a0fe42d1848f198a164c2fa85f70bd217bc0e590e106c60d64567418b985e05540a785e92056123a083c8970fbe05dc7b582d1185e19c42f585ed0bce0a047338107049e062a168c1771ed6225c3ef853b0a2e0b4446e806b11cd0b4628b817705a201ac43b860d11c614bc44e82f10b6a128c07f8c750dfe193e3cb8e268b6b145c79e452f8a2e3dac0878f3d0947145c43b8f6b112e1f7c033817705be055409580cb197216d4251824d1d42358c0df81c9030a22743dc911889470ccc6ed81a285a305dc7b588970fbe14ec28b88db10e6180425186210ef61de437d8be30a5e226444b8f6b0fbe386c087817705be055465c85b50996315c17282d11c1e072419945b582ee3dac0a78155112e1f7c2d18517097a12fc2f58bfb07e212b46db832f0686022457882391d4114be2d182f10b6a132c88c8c75037e03fc75084bd0bd636da290c2df0d65145e3ef88971c7a05de0bb889686c3043c0e8852e82ef05dc41587df1ed60d8434981850b6d0d867b580bd104904267b590b70212193c26e84be82ef05dc3ef43298c5e2da2086c10d090a43820d2c34f060105de2fe8f6b05c2225c05e87a502ee043c70d85210c2e09942db82d304763d842d68361149105de7b588970b4602f417085b704763d840bb80150b5a069408480a902c905de7b58897017a1e942db823b065217f40b9817702e205d4750841d111e335c66d804f14aa1fcc30b851705490ca67b588970f4a3dac13d83290a4302f4170810f0b6e148411d85ad20a90ca63ff880b04f63b441948f6a8a17142c7db85672021193e7b5806705c204240958d4d1dce3de2027c64d046e013a326cd63147a3a822b7c60d05e2193c3c886fb22321b0463a4503832a094c59043418b3e185c2fe83411f9a14141bc8afe89ef185431843f781a21f021c8c0d10f390d8e0d18d41097502f61b1839107ee047c05e90e087ef0fdc2838fa311da140c00a43f786e20fda1b1c4f706c615ba27bc3910bfe0b84686853b00ce16846b284f710da3a9c0e58dfa8adf0b84033812b021a1c02284c0cd116a221c17388a08723019c40b839105c216842ff84f700ce1684214839107e2055c0a882e10b4217fc32384f11dce23b48a443918a76) (q (ReplayFast.packedGroup 6 0x2cbc048803d152a1a5c3508a4702ee015206dc0d5022e02ec05a8b33064627bc0798a9f024e036c59f4177965a078c67140db81b62cbc05581f081b70f344f78a6908b62cd47c180db0e7e15b41aa85350d122cda06dcb2f14d2149c2928b1504321f6a06ac0bb016a2ccc19189ef165e29a422d85d516822cfc0558b351f0605dc1e681c115be03cc54f80d501b6100429381f483830f3467483f7153d05de05d832313de2cec78a80f9153e02dc690410596763c5407c8cef153d02d605d80b5073a0eb402889ee816b29a40bb81c1028e27bc2078da1020a078c6e586a70e721dd4270886b067a0d140f18dcb0d3e2cc40a38959016a089c0fc8646816b2cc40488727026a04c405a41059b422cc40a380910176071408b8d810d3e1c4408241c59b422cc40a389ef081e024405d81c50e6a1ccc394810584aa086c11882370e4e04145968b4102622cf42188b09096e2cda0e2c77509c2340a0e0c17713de2cbc53481c1081e1a8c3958d15004617540f181e7162a2d045968173143608f40ed8b370aea46fa0e0c1fb13dd05de5348b3f017601441ec83c51676126459a4147886e10d45a090a91679043605d804881c702ec02840bf99ba372a05dc0bb017e17e425e81c1017e038c08b80c500fa045416582c71662089c05d8b3d027207b40548b3901762cf421a81470032471a071c0a9167202ec59e80bf028e022c04d8a690142029c4f78b2f003204340ba8adf038a440c58480e302ee01545988e750d3d07160fd86bc82ef02844f780bf058e047c0798a9e82eb0304675410d81762cf405f8133026e04e45848adf16620a546e940d3881e2fc46c040bb817e17dc2f9808100fa256405089ef01762ccc4e88f151a9e13ac25684ab079a30fa05dc07d00fe02046848a69014227bc7328b2f017e17dc2f985f912b2274456f8f1501e613ac54f80bb021a078c0f581e7162a2cb40ba8a4901a607647df84ec821b02a459c840f0389038e05f85f70be617e403f895903c6079c5e78b2c817f02844f780bf167601f478a80f9021902fe050809b14d202a459c8177166a02fc0a3808100fe27bc73280e3167e07d40ff81d5166507fe0c2808100fe399459780a9167200640a3834b03fe1a8c64a871705ee0db42ea860f09fa1d0c3a641ff810201fc7328b2f09d600640458d1500ae078c0f38117165a058472d86c51a9d07d65978b1503de337401141d5879a2052071c0bf010201fc7328b2f0802026c53480a91672103c59980bf080e2cdc31284b300fe25642ea8b3f16823ae40fa853d0b0617ec32e80e282ef02fc4ac8081167e0f042a48d8e817f02a459c808112b22cf405f84e5167605dc59a8b3f078222c41cc8bbb184d05de0548b39167a11840bb8b3700fa01fc04080a91672342453480a7165e07540f181eb03ce2c545968a1b03e1075603e807f0102342453480a113de07160a384d91a2905de0548b39014e2cbc03e807f0102342453480a113de10d41a8840702ee334434f871107cd05de0548b39080e051c03f81e303d6079c58a8b2d1be215d41f481fb0e5502fe59e809b14d2028405f8177166d02fe05089ef003207540548b39086a051c39b80a7165e02844f780a9167210d40a3808b010201f4200840f03ea2ccc5968355043a0ffc2ba80bf191a1b646428ec702662b7c8cb8b08817f079c10e81c51c6e05a458a90d703f622b40998137161202fc56f41fb8d322a520fac401081e32ac1aa8b3283ab2d040ea80a90baa2ce20f8c5d5168107be4f78e5d162907b605089ee83ab029c59741c1813629a20bbc9ef003202a459c8435028e101c39b414781522ce4040839d028e2cec1d583a51666333459a4147967e051c1ce88b1028e02045a081771bce2cca0bbc0a916720eb44f780a30baa2cba0a3c39d01522ce47c18b35073e4294599410d8efe2a7a05acb0902862b7a03bcd1720dd019e4978646809f13fc0338ea508b607fa002c04f1ed6078c05a83010ffe01dc405804f016a0014124910b038220a205ac04f03c6225c7b581a5021a001405a87fe821b01dc4054109830a3d6a05ac24905ce1be415e40058fe604244168005016a3dac44b804f03c6069403b87ff101604340ea882904920bac2b081c10b56051c37e40059ed6225c02781e3034a01dc41687ff1016092466c870d0e0e1a3c5f18eff1e16169c0028826816b3dac44b804f03c606943ff8f6b112e013c0f181a500ee045c416880b05d6092419387090e1a1c1c36e86fb0eaa1a3c5f18f0b104e18740f68829038216ac15f903b02ee07bc71785db016a000a0f6c2eb0d6214342d381bd1dca06fc70c41478bc23b92086cf6b112e013c0f181a500ee20b441587ff17fa202a084c109028e17fc44b8f6b105619b452087ff0bfe3dac44b866d1482186c03b804f03c607b4283880b04920fcc3b8810d037a1d8c2d38bf51b660c9c1728fe5054a137407541ed912e062c0eac077009e202c41387531051062e2b08340830f31843848f2a828f2094027851d0e1201dc438804e821304247648626821301dc40587850e1e3cac027407780ee225a083ce6f104901de03b8107009e4484412407780ee20b40838109028e3f347b582df1c0614142cf85ff0c3a01dc02781e3034a187c3ff8ce7030a14c41bc876314c23cf41ab8bf70686061a084c077028e) (ReplayFast.packedGroup 6 0x437c6e984d31f1e170c1208243009a03341568d0116aa1fe2026c4d30cde2c0c73e81c5038e05640a990ad1e8a056c72a80891fca3d4c33483e50b8608dc11e85f121be02e4868800f0012004403483ff009a13e42578afd092a0664254822b10b601ac4318def10c107562b59014809b071c26981591606054c72a866f215a19a40ad80890b863d4c2f890df21a200441ff80090172179c7f28e7d0dce13cc2358413067622f40269064838f021458181590cd63be20e2c4d3160619bc16e8e8d038a05640e381dd0976075404283fb08a20454334800f0012292c19a90931ec2083a0eac4d30cde05640ee82dd03aa36a42f390ad0ccd0776581805f185d0756269866f160607140e384bb07fe004486841c78be212141848666838b0b74269866f21be12fc11485eb09062fbc22883ff05ba36a20e0c2a910aa000a0d2c56109ed05de253800482eb002c3bb416793be124c4eb415fa13214b208cc847109e046478b41479d62407a099c7d503121fd2098c6b71071043632385ed0599041616c82191f2601940e68014809f16ac2d1804e81c7194c79f40dd8c3e318c01840db8a0e071c0c7819104da0ff400a40d58b3e17fc05e81a51e0a234c06640bb812638dc00e878e80570edc63640258056009434980ba8057407401582490fbd02d62708004805702ec129802b016a0e7405d8605151e278c21b825305662d7c2b583d9079a0f0429a89fb16ae2d6400e834b066e0e2a05ac2530ae60352015c2b3093e2d72012c2530f9602d406d856b0ae614d40ca82b3004a27ec07b80f915ca33bc5554025873a0f440bd83c5163a2d5c5ad8b590052009417b834b14e21c7c6bb802a81b71f2c12980d585662d7a05ac7cb0176189c3c2870f016a0cac80e40b58f96065405a40bb9a02065481680b584a60acc58e40b39bf602c62698dc704863d4a048d07d1d9501d622a844b07b501c6164909280c7108c1bd4033888e32ca001c06313de04140018b39017613cc019815f1aa604f459e8adf00e20eec2498b3480e302ec0018b3909e600cc3d7815e8067000c59c84f3006629a403189ef0032023405d81170166215c23c8473010e10bc22384450896100459a8b3700ae0d4434f871107d22cfc2ba8e9b0f0614ec7d4406380062ce403a80e28067000c59c8033024a04840948a9f00e202440318421016227bc60f8b3b01ea2b7c8748e291e7902c60018b390122105459b842100e200cc0908b09024a2a7c058811712b203cc07c8adf16762b4c06e810d065e36dc59e8b31165e10ec11080930d0102460388003167211cc0198125153e02444f780f9167602ce0018b3907a62cfa048c00316723afc03ac3d7167d01c60198125153e000c59c84f3167603e403a403380062ce405d8c8113de01c40af84f316763c5407c8033153d01c6640807113dd01d664089ee80e304f40598ade800702d400180bb12b2035409989ef028e02ec05a813101aa057406d807100ea19dc1928959000604cc0488b3503c63cec1058209165e33d40f740d58006320406a40db826202d400180bb12b2054c09989ef01b6051e6338f85153e002407980eb15bd036e4ac80bb000602d40988153026627bc04a8677064a024459a843304163cec58a82030412036a099cdd51c9a1a2a098c003190202ec05a815f01ab04f456f800313de02ce07980b2816b000c05d8125153e02d44f780f315be04f406a8165021a04f477380ea821b04f467890f70186201c32b40dd817604f40b2813302622cf45988cf121ee0c14061865681b72cbc87a8b2c81ab000c0928a9f016a27bc07c8b3b012a0484584812901222cd421980bb12b213ac27a8b3d0c8e04cc06a8b33006e1e2c211825b00da07bc59782030d321c8459640d5800604845848125153e02d44f780f9167613ac59e813309c203cc56f813d0036024422d8f8301622cd41a5809508661ab439b8e450436100c77a8d09166e11442d88b40816b320400140918006320404840338066059a048c003012202ce6aa8a9e812327bc07980f915be2cec09e809107822cfa048c14312b203bc2d48c231b2a114c261400394d2000c09d8b09016a036c56f89ef01e62a7c059813f166203540a3809101ae045c0a78c871b3a2cb205ac0b5166602ec191400381b602d459980bb00063c544f78c0d167d000e05a8b3301aa036c56f8a69012202ec4ac8c1713de03cc54f803b1b422cc406e815d0e7a2c6c08b812709d613d45848647167a02cc21a8003190e2cdc59683550b0a08c40fc905903b9037605a8b3301b62b7c60b89ef01e62a7c01d810d02b20372086c0d5068a036c56f8959017602d45998c1713de03cc54f8da1166204d4534809102be045c08f8bf9161202cc0868b3d086a000c6438b37165a161411881f90f05043604880bb1eda2cd42198c87165a08c47b8833316822cdc11786c71c9d036e05a8b3312b233bc54f810d13de03e406d8b3b167e12bc09e80eb00220024077862914ae148c1c0410d827a03ac004810c81b733bc54f80b5166603e459d83cd167d035605a8b3301760c8c4f78105017602d4599832308b6256406d8adf027a03541ce8f83167e0d4c0ba839701de16a461340d581aa045c53480bb016a2ccc19189ef00322cbc0bb8b15197e33748c2417781aa045c53480bb016a2ccc19189ef0032))) (q (q (ReplayFast.packedGroup 6 0x224053804d01662f7c0668e3500f600fc7a384e11a12028432982ad01c612bc55b89db154a2aac55c839d146e079c02c41038002135c269866f1b5e31542f2861901662f7c02681450ba60b140668e35163e1a1c03d803f201e194c6b6892481a722ac40840b39c2e0002058cefd119901ee0008e1701ad00fe00084d70c3202cc06b80010c32222426b84d30cde36bc2fe8f47094e171c4548089014e17944868d0901661a1c03d8bdf031600fc2d1842d1b26395c0ba403f80f6000430c84d70166134c3378daf17be062c4548fef1caa1a1c44485c70112028468485e5121a17f4026819b05c606541ab841720ae00fc52f407b80023d1c337804d09a622246d784a709ae171c4548089014e186405985e5121a342405086870bfa1a0c06b82831a520aa42fe85c7187e1f8429e8815090629141c0837b2036002c4e387df03b60a6202ecbeb095d015e48489af07462692000c4d30cde000402b8157023e437c25f85f1016209c4059405781ae0006269866f00023fbc18b861b00f602cc3438c7b01623424734805d00ae01340818dd121a2003c069410389a619bc7f783170d0e31ec30d804d21be3cc42f5848513a20acc0698d5d0e9205e410782e30c8e0c542cc856a81a70acc150407b8002017402b8a630b4e337c27984d30cde3fbc30d804d08a2170453b84bf09763b9c25780ff024217e46998427056615ac3a489d31e6e06b43cd405d80ae0004531861b00ba02cc228845500f502e60468e4b197901ee26984bf028601341598a7a80bb015c0008cdf09e6298c269866f1fde0c5c026815d1caa029c050809b00ba01ec2c585831826191c2ff802480f7134c3378fef06290176269866f1fde0c5c72a868714c6186c66f804d0c860b8c1af8ec3062a3d54107858700ba17ec2578485176e1d4202bc0010c3602c466f84f318f6298c269866f1fde0c5c02685fd094e3ab402b85870b8240ac02e80b31cd2342405086871caa17ec7aa8583090a3f6c03d8f5d1fcd01ee3178d5d0ed2083c17140578002337c30d80b109e6298c269866f1fde0c5c18a85cd02ae114425f81230242478c7ed84d3062e337c3378fef062a3b9c07584a718f6015c7a080b90f4a3d2c0cd819500f502e675680b90b1a205205ccf3703363f9c294807b85321f7a02bcfdb09a6298c30d80b10b9a114425d85f9062e337c3378fef062a3b9c075842f094e3ab4026862f1aba2ed47cb8769041e015c2d285251e8229144e9888b109a228c45b87531171015e26984bb0bf2045c25385fd092a192427084011e96109c40a8c171b26210c423801700ae1a7c388873b099e04dc5768ae115d50006000804d09a619bc05c8fe51ea619a42f885a70976437c1f28dd30276040c815835b00f6034c22d80cd1076054c2b5912682a71fdc43f8fc481a73f94155407b89a63f94026866f0cd23d4c2f890df027640ac06684bb06b6374c87283e50b4e056c03d88150ad2034c156912681a720ec3fb8d7d0e9e1e3203dc66f09a619a47a985f1097611440a9821b009a437c09d902b019a0d6c6e983e50b4e3f94270839d02ba06841568117021e2ed403d8a8117362e3c5bc8ef10866142444080d3070901ee5da864909c207045778ae9086a04e403d41c1976a13842498b8b21e629e421a80d30fee0e1444041038172134c7a985f121be374c7f28001009a028415681d481e3194c00387c6817300040ad804d09a619bc09f810300fe02040ab91090152028404d88b31fe203c405c84a71d5a1efc40a8ad706f615b451540b9809a134c15681c11b8e17c42f784bb21ca071c6fb80cd0171071e0268024838301342e68cb70049040e09f804d09a60704081824308a20c647bd815c838304fc000815b009a134c6e385f10bde12ec86f8e350382021c0ae81a1038e365c750820f04760ffa0e3c4d3009a3e5401241c189a6371c2f890df009a19bc0e0808882b701346cf80a709a619bc7a986690be208dc25d845102a5000602684d30cde0004053815b1d1a0b645ee8669046e3cdc53b815282b7094412b4001809a134c3378001097e12ec09d85f10cce174c0588dc71c6a043c6c68a770b9900062698001009a19bc3348dc70be2437c71a90cd027e07040ad80a102ba048c701901907fd056e02684d30cde0004334813f1b8e17c486f81c103423e541568dd302b613cc17441a1824206820adc4d300023e543378669009a371c2f890df1c6a433415680cd1ba643940ad8f37017107060438a77021e2e020adc04d09a600047ca82ad176a19bc27c86691b8e17c486f8e35219a03346e990e509c212bc1ce80b9022e043c5c08087047e0dcc68088eb16ae29c45b680d28173194c5448abd09262ad2000c5ff009a134c33785a708a23d5405c8dfb0b9a15d456b85070b06191c373815300fa022c88480a90142026c0ad8613094e3f942e98e1d058a37fc31783110382071c000415b8dce134c0458ad70aea169c026864909c20ab40ad80310b96000c0ee81ed03c6036c45982fb1dd6272c21a8139099e1f0c3a08a6b1e422d1a0f6c04d038d07765448abd026e00020e3d1731b6a1aea000c00115722a945558abd086a079c3e1415b809a0ab4373815a838b194c6808aaa82b7194c7d78a8882a7134c7ce81030d22437a05cc04d0cde01fc04180b91e6e057205cc0b10be2) (ReplayFast.packedGroup 6 0x158c28285ff0c3a14d413d838d0aae000c52b810b0b323d6c3d9815f031623b483e8ce3173a28447ab8b4f012a12cc25c822503562e9c3c48b128217158c0698fcd1fda2e5c0858b9d0a0a08ac1da852b170e18f420187e1103d08ae2b180d3183620aa085c5631f9a0e742828519077e0ecc508906d21e22e1c88d8ef31505024606985631f9a141430e855b1e1e351c0d980911fda042c1dd83b3183641b48788dbd2236310c74a8f5110c902461c685050ac6156c2ff859902be297c048410b8ac62e741c685050ab63f347f6822b076a0ee4085422b8ac62e5c7e6850521e214ac5c38c430c7a100c7a887e11195042e28285630ab617fc1f1837701223a7c0618f6705d1034e08580d30b4e1414127856302ce127c0fb8ecf08b63c7a0fbc5631a6e2844294856303ee158c28285ff0c3a38e474f81e981863d9c57a80f3157d04662b1850502ce17fc30e859902be3c32069c5630216169c7e6838f071a155c0698003173a127c1ce851904f62e8c1da83c314ce2e1c50883ff003e2e5c1a684030c4e0db43c087190e361a3c63e869d0dae1762085c505049e158c7e6839d0a3218745d4855b1e1e34dc1c7838d01a628445ce8437093e2e8c1da90f114ce2e1c62183ff003e3d448b78b9681a70eec24f8ba281331874282809880f301e43f5409984ca17fc892405f902a017c2b980d3006214cc1bc8541142e099430e913d0bf6151c40a854d0362005406387a71ece45c418682e500620de42cf822b0c3a05d412981b30362099404c8c43093e042c61b86270ef61de43aa8be3000a34442378ffd108e04641f281e90f5240ec3d540998b3e433470a82c30822191c7608eee80bf153489e861d02ea09946f48d370132291402f8d1e8457099471c830f0455034e40a861d02ea340412987e9047a0b942a68b590c3a05d406983a7073e27ec8b88b56847b15cc1328e390a8e187411589750a0a1e9c5b0854d036209dc132857312ea21ec32282db04e208f4783815b09920de440f42778c3a25d428282650f4e06c470a82711d8606a400a8379218a3fe2115c2651fa208ac7668c430c7e385425b82ce84e337a469b80991e0109be30e909f0b9e1562136cf9f0b9220842258a271771098e1948b6a84b705dc0fa404d809a280212bc2db1fb507a6539868503d22c7212ac13d222d094664d8cca849f2304018424d925a23c407b891c847b1f442d587d2845f14340de41ad835a09ca115c265206e0b5431f84b50bc908a61439072844f22ec002421b9256248c2ea89308087010c40a421399da0862106c9250c8d082e4648dca841305c466741fb83f6362a0ffc22b14ca03d435241fb88a636442b2877283f3035c66589ed1bd107d60028c5d03ba07d43ce80fb9d3203ec3f941f583ba0e4462e849d102a1fcc74386ed17c600044168bf3104e3ba42658a6f1df107ce1068f268377373c0dd41f18ebe31b4511407580ea1d6a0f7cc811ad608620f6cf611995079e068879d03bb056400241d58c3a2b320e3c11f01ad07163ee8249101106660cc812114ed07061708da8835b178431141a185e23af20cdc0010009066609d81a081ab058c06a40778d6a01da0c5cd37181d061e287836482f33d7c42f417582224032070c09f01c1059e2888e80825f04bc8814163892e0d3a039c5bd00e5056e2ff8cc682a70bac24841458c0e0bb4346410b85b6042c61b4137803a35c44684115996a1e0434785af063a3f3c01f9043098e04e421a82210ae1040e311877b0f021b7434780e397aa084c77f40db86de3a4a059c0b3031209240f98187023a09e2059c6e10e1a3caa058d07302c5022606d844e80f7141c0de81730f4643746728ea880f30924409405f89e6215a02ecae7140603cc5574059911e368a026c9fb0c5e280a01fc5af2089000605984d30cde00042f282e51e8e1254026805d1d761aec000804d00b200fc7a3805f21be12bc7e68025007e013415980b080bf017402684d30cde00046d780cd1e8e12542f282e50166016475d831709ae22242e38d09131e029c7f78e550d0e01ec25c81151ba23e4471c800f001201e402f853d0a9e2a4a03cc1990456212a02ec059016601ec01f80011112171c269866f1b5e17947a384d7009a017486f81450112029c684865300f2038c44a82e30336003c0048e03033208ac42d40e3809a00fc000888909a619bc2f284d70b8e016486f814508de022405084bb01661a1c03d8ba5058a0ab4492841720ad01e6059803f0cde0164329804d00f601e45d289c7055a249203cc05909a6017433780011b5e22242e385e521be051423784d71a12168c21680b3007e194c02680890142022c200868700f63d1c30c853509c222546e885d31f22017c0048e390a9e15446c9839d00f2038c5658a8d154e2a8421a81370521038e2198167146e1cda03ccac900f22a4202ec03f00023d1c02e80e3095e02c633780590bd6271c24280010c320134289828319d602c2071c05d016601ec01f80011112171c33784d7009a038c5288089014e0712071c0b3007e013402c84d30cde00042f282e51b5e0b8c701865310b62274071818911b5038e13082770dda328c84d88e280bb00fc02682b280b300fc269866f000217947a388890b8e36bc26b8c55028a0174081800109ae22242e384d30cde17946d78c55028a)) (q (ReplayFast.packedGroup 6 0x20542b4814f121226044a8899b1386006404781eb044204e469740f38bfe17f42b5402982f623f401488f4816f074c05b40f18bd219043d6858e816f07a4321863b0c8203c41de83bb121226fc0798067199602dc07b893a81e707a407883bd077626fc07c890881e307a41ce80f100e6190c31d864103ee08344c089a5135e007c1a581fd00ce03cc49d822b04261a5c864422b80e617fc321864102e20a3c87582259d1e0652109c0731302024c4d789671efa271412a89731ade3c9413d80ad01d907f60398981012617fc6f1825101ae259c66581e3022e432405686971e4a1a844b9805503fa2462106c1e90bfe0f4c7b0820d1996037c079824c841b17fc0f685fd0bfe03c42b5853503d20e741068927123a007c1578073124609ec14781bd124108362ff8f6103d20f4c67580f912710816277800483ef07a42ff88ff12120f4c7b08905091a23cc2438cf1120d07a640a913d00ae17fc223823b072503c6078898503a700f403985ff0c8619040ca823b1bb20e0c20f821281e301cc2ff85e90bce17f411d897511f6007c4c885730ad60ef41e9839d0a6a261c4c680f10006157c8648f590d2a10e46448989145a25b479e846b195503c6321863b0c8203c407c820c837b087c8ce90c880e701cc0de41bf8ae626ea0d8c3af134905ee00f801d1289053e48c8c2900ad01ce039913c81e300e469d4073837a091c2f385ed0c8618ec2fe8641014e06c406b81bf029e0cfc19a89d501e2083414e829f0ca61f3c0bd82331a3203ac0079075036e01cc0e98caf198506fe0538cf2836306f40d881bf014e0e742fe82b322ae34b44c981d3131a0f041e98987131602547be8cc90005074e321863b0c8203dc07c893519de08320d8c5fd067e06c20dfc5fd1b9a3b7c1e283d7190206fc19f87c9131906fe2fe82b322c6459489d898c82f7190447d80a319020c8c0bd842d1df106f62fe8ce1132106c60ac87c922d5053e04280830bce17b419f83351a7e053c14f80f0835f17f440f41ada09e41d2078c5ff0c8618ec2fe864101ae03c20d5c5ff0bfa27920c7d02d123d03c6078820c82b726ec484815b102905d62fe85ff032a0abc4a1902d00d620920adc6ef180a0eb44d241478c9604c206ec03501b904663ab87932016197a088c08f03d6092a06dcc4517ea3cba065c0d70722097a058c44b1a9102666568802812332640d5407b8bf23892034cff3006100d65f0877b18c2036c04c81e3006a00c40c2827901963be416d810f0b5a1eea01ac19b0069017e1328c4303b60c2c8964035806a036c04c81e30122035408c8004806b024406d809903c6273c02f859f0bfe141430e82650bf6149c03d80d500d2298401a853908560fc425c80b11886286c2af40b18c3a051c80f828b0625026608880b1013101a630e800b036205cc1898069085a10ac22284b9028d04662ff85050c3a09942fd84850002167c298837902b606c41ab81d306fa0c4c7028539205233f46858ffc816302444e7861d01b602c430f82b300bd0266088861d01b602c45f087850e1e212c76a8ca480bf187c02f8098816302c40ba41118c3a141408c80db0bfe0994530818f0f89036e24f80db000a05640c5859f0a0a2f843bd8c61035a32b40c285310ec61bec06d8091017a0de44e785ff0c3a044453081b106ae06fc5fb8df3204e0fe407f841b09a904460c5859f0a0a2f843bd8c61035a32b40c285310ec6036c04880bd06f2273c2ff861d0f021a3c08890270b222b342dd85a700f21762088c61d17ee04420d6c18b01b602f400287d70316167c06d85ff17c21e143878f051e561ff20c5cbe10ef631840188185195a1ffa06dcbe10ef6318406d8031030a32b4831889081b7036c2cf8505030a14c43b183790bfe1ffc3ce861d17c21dec37d8c611962046c6f981bf02230d5c53040db97c21dec630861d0a0a036c08c827304ba17fc088818f14c1044606d8505023217fc5f0877b18c232b430e875504e609e42f1825d14c206c46398357198606fc83080050002227a06dcbe10ef63184656827304ba036c2cf85050a620de404889cf093617fc30e8a610bf606c41ab8bf7204e0fe4719889f09aa2fa426582e5097e37444e640db97c21dec6308cad012209e413985e3139e167c28287810d1e1d5429381af1986066c44f905d0b56116c46a857a8123036c0c58505049e02442b18fcd0c3a06b413280b11bd204440de8c39021e3fda0dec5ff1eae0814807411181b6141412780910c3a3f340c581ad01620b6c7fb40b184ca044417e82d7016106b65f0877b18c206147b98be10ef631840c28cad04f2034400281590f6d036e2d0850501b6093c0c781190bfe297c83e418b81220c945d7415f87d64294298411983223e8c018410b8336061408586df0ece038c0c285990bfe042c3c9800502be43342d3818b1e0a204c08c8f4f04ca0b6c804418b8a0e06f477c415f83c6061400285990bfe338c6728039007a057c7548ef882bf3c146ef81199026339c3fe410b98961df40d640d38cfe3cca048c5630a0a17fc08581670122231c1bf836f23da3a7a048c563021602440af844b0232034c0c5837706de141469b8a1102ce17fc30e8e9f03d241f20c5c505213e43c4295826f1b7a191461f8b5f0d6634020afc563021634dc0b381f707bd046608c810b8122) (ReplayFast.packedGroup 6 0x1d602980230a9a155c4dd85d51389007e0298023003e015e48489030a8e1754485401f80a6008c00f89a9135e151c2ea89b0803f014c29a802300e6190c320801f0a8e26ec377881507be015c10c89510832007486480751369007e0298535004617fc2f485e70bfa15642b9839d0116023c04989a7003e027e17b87250d3a4322049c5d500a5023e03991410bfa26f44cf82231762262c157828b051e266409a8936811701cc321864100ae086420c808b129626cc00e8f8b2191022e2ea8953136e007486480759a4e343a029c073004623e44c0854d12f225f4029891100ea250403988f9003a008c4be8979074e205404a853501160f344bb8ddd05ed022e011807312fa23e44bc83a7102a0f744bf841912f60d440f4405380e626044be807512820e9c40a85ff0c8617f43208053043200948169075085a0f3424f897e80eb01cc2ff85fd00ae34ec104819512ee005c48881e30415015e01e8d3a804701d41ce802307a6242405b83c7005201cc4c090c90d2a1c7402b85fd011613a4256408b87760f4c4d783c7134a0d2c1ce89c3087e0e2c29a84931276022c225819b1ae9022e0a485350bce17b431d91690cc608fc14b8dd317ae3d22011c02300ea11a4002402380ea02dc2ff85fd004626fc4a683bd036215aa011c08f00ea0e7402b80b7013e008c04583c90052024c07980bb0d2a0e74864814e817701cc321864104221c74644810d017644dc4aa81e50fbd043649e8a2d127d02ee4bc895712ee0d2c0c04093816e01d402b808f013e008c04580f3047e0f2403986430c8208442ff85fd0c8204fc68481ad0049022e1ce8073130225441f089af0126007402386950e3a43e44da904b01e6022a011c09f011e01d41ce8057016e01cc1de83b3130225440148093008e1a5434b8c890d4244dc4b380f312e602ec2ba8adb004627142bb89b481e702a4755402380e60ef44c08f8722aa10040118918813f023c03a839d00ae02dc03986430c8214d407983bd076644cc4c080290126011c34b871521ca0e6c4da800d06920dac200840b1232027c70f813f1c92084207ec95100e626042ff86430bfa190410c8919004a41d4200802281e701d407983e10a6a015c2f3915d08d634f484891691aea362467b40f38a6a03ca047c5fd0bfe24248a1807512120ef447f80b711ea241403988f900ae17fc2f485e70bfa023c47b8a5b04861c8c1ce90f9090e4574480890708e20534647408f80ea015c2fe808f08d623ec14590750555023e8ae890480eb17fc2fe80fd0219015e03a805712120f4c89e405780ea015c29a80730bd2179c0478147073a0eec1e383d30aba26bc7bf89a5130209041a580931abe1a5438e838b087e376c4e1414780ea03f62fe8206811f01d405b85ff0bfa03f44a8407580ae14d405b80730bfa01d40a3839d011e250447a8951128e25341e48029128a0d2c243894f02da1a5438e8c8921f20e2c4a4848d088224cc4a98547127a06f45168f3d04f624fc235858b029505b603990c91281023e047814700ae01d447f81b103d6121c483408f828e0e7403a80570a6a01cc00e808f12f226bc4cb80930442011c34a8c89226e25742a389b102da05ec4b789ad0472376a047c01d00ae01d40a381b1073a14d403985e90bce074c1e48981133615747bf809304420904023808f01521a544e1871d066643e44da41d3803a015c03a8147036201cc1f081d3132a25dc1108093011e268c0f5c4ef22b9023e09c808e83a70d2c0e981e9803a0e7429a8073029e1a5438e8c890716060422089570a8e260a0a7c39d00e6011c0a780f91aaa248a0e9c34b003a0e7429a845b0bce18ec2fe8093008e1a5438e8c89090e0e2c220848b22ba11ec0c081d30a8e199424f884083a713bc4b241b1873a14d403989bf120a25fc4d583c9003a024c4d0804706961a5438e8c89071611044e0854712c606060b58d06828f17fc2fe810d81e215cc4df40f1893a205203ac0750bfe17f41de857280eb24244df915d0c8618ec320807501f2019a03ac4ef19de270c244893a80af02dc039820500ae03cc484898112a2266c4e180930442007409c807508d6205427989bf011e06c460389ae80eb015c2798205016e18ec2f3866700ae03cc4e1899b027224244a8801d00e626041108093137e023c4d78447180e11d40d8818100ea1724045c08b12e5023e1d4843f0d59022e2ba80ba80af18ec2f382050cce02dc02b847308ee0e7441080f30301015e31d85e7040a199c05b80730bfe190c2fe86410116086404f841f14ea03c4047881508f215a42238056811f18ec2f382050cce172405b85ff0bfa074a045c4010c76179c1028667016e17fc32185fd0c82023c0a3810d0eb6022c0e9c39d0ad606060398909130225444cd89c3138a024c00e822102f704e422186ac8117081405b80730bfe17f423c85690116027c484898112a2266c4e18919138a0074110813903d63e320a3c08f0c76179c10286670bfe17a42fe8641028e1dac21e841102f620542b4818100ad05ee2f4863b0bce0814333808f0c82051c3b58a75080202dc039839d01e624244c0895112321364011414f80e6024c0468910828f18ec2f382050cce02dc2ff85fd0b9215ac31d85e70cce17fc4a8899b138a051c4e1408f8802081405b80730bfe17f4217844708ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac252819b00ee1dec63081dd0f8e01d203bce0b110501d6743887280e7185c31940238b3201dc011402785d6009c6274047804a2f843c0868f0ef61b740718185008d019e22f881480b7159c30b90d480af3c7416c819f03a20e1c04e90231a85014e00e89c6808f00d4631403d8b563a0c3a381188073066c13d800711ba2ac413d80cd1d3a0bb4303870720fe09ec01e8007099600e201ec0070f3d00e62648d35103500a6066809d06c23be2013c601063a3354673868d0b66009c0f286c2804743ac894401d803a00e401485fd0bfe01cc32083d71a6e008c3218c81085a086483a8024805300a400e80730bfe190c31d85fd0c8200b402380a503de0094033839102b24572011c0390046007403983d1079600f2023c02300e600f64e289810baa26ea014c01d005237044df801d005202941eb8051003900a601489bf0bfa12b400e80290c7619043218991005a014c1c88066805300742ff85fd00520f642b94029804601cc4e0897f0baa26e2011c01d0bfe190c3208023005e06546ec81731865008e01c8029003a01cc2ff86430bfa190401183d5079e320410c842d205a243c0d74023807a011c01480230bfa194c79e80538bfa3c8a023c029003a01cc2ff86430bfa19044a6902d1902086201ec01d005a19040398643007a086401485ff0bfa063a01ecc81003900a600e80a100a2007401180a11a6e00a40cd801d00e617fc32185fd0c8207bc6408323056604c483a8fc312a100a6011801d014217f432080290072320419182b320ea10b41eb83d5137d00e67a0801c805300a42d38cb50f021a3c8ae84951faa325a014c01d1a6e02840a08f7108ae132c0cd80391a9e00a201cc5a70f2900a603986430c8208440cd849f12fe25344b881e510b9008e0118029131600744c883c507b20f444c3898d130a126464089128053007401183d71321008e2ff85fd00b5007e1d58814803b007c01180730bfe17f401485350072007447c896b12ae45045168c890d2a00f41ce8573130100f603985ff1abe011c4a0801700363d8406c8922803b17f401c80290a6a007c01180730bfe190c320801d032a3d840f18e8f001605a401e914100ae258410f91350d963224374869504960c94029839d037d015e03991410c82190c2ff81951d1e05a400581e31ec214d431d805700ea0c940458047003603644908067043609642a2892881171a5434d8c890dd644d4125821d12a901d602b85fd0c8201cc32185ff032a3a3c0b4800b1ec214d40298695191244d4159800280af17fc2fe839d0ae63cb2029c047003603648af403d8072190403986430bfe00740ca8e8f02d208542fe80290a6a007c011890311ee175489a890912161b3c2b985450e4a0e7403a403980a6339401181731bb200f401c80170bfe06540f18029003e17f402b808b120623bc47e85d51b96103c484890b117e151447f408b8c8210b42ff808b122e267c4958e73073a047405c408b8a6a175404589a512b6269c12c85451339022e29a812d0d2a1a5c38e86a105ee372c48c891b0a8a245202bc07312fa23e44888977017e04b2029c073003a2604039801d1282007c4ab88f9004645042fe80290a6a17fc2b9839d1abe069c34a8c891dae3544415401d8bfa007c0148535004601cc2ff86430c82015c00e890311ee175489b890912161b3c2b980530a8a1c941ce821900eb23fc87c82f722d9007601485fd003e015c29a802300e617fc3218641228200744b085d512ce25a42b980530a8a0e7410c895d1abe1a5438e8d0f05ee257c20c895a803b00a42fe8057003a14d401185ff226e1b2464486a10d2a43241ce808f0ae626ec07e812d2262269202bc535003e008c47a893d129609642ea894712a215144a94053805214d42ff85fd0ae60e74029801f004601cc02b88f91282255c8a081a71abe40b4303869513c6322476b40578a6a175402b88f5127a254c12c8545128d015e04b85ff0bfa40b40cd8131063a1e54110843502723b7447b801d238d014e00f802300e6240c4b0897d129645041f691368053007c01180730bfe17f42b58909130226ec4b39141043e17544e2815b073a00a47aa89b500a6254409b8d5f04f61a6c8a986eb064a092c0f1817480a717fc0ca8ce503c6246454a8cdd19a100a62fe85ff0ad626ec03989810baa27148a086430c7619044b9802902de014c0c28057107620dc3a6874b0dea01d413d8d6f003607b4033407580e626048a98325195a1b4a02bc5fd0bfe15ac4b98029033617242ba8c9f18ed014e0148073130217fc32185fd0c822544108818d205a04dc012827b00d5007e01180730bfe190c2fe8641033a007c2b58e77130226ec014805312a2084481687e50fc6175417c405380e617fc321864102e20892014c5ff03c60654039898112a207944b9401f80a6008c02b8075011e007c0298023011600a2047c0230bfe17f41ce85730ddd022e2fe85ff004a065404585a70a8e26ec4d781ab12a210cc0cd9075003a04c420084cd0e6d022e2fe85ff004a0c940ca8535011617548108952811726f44d4894b0446007486486950d361c7437590f9022226cc20c8916805317f42ff8075003e065402985350046022c2a3857300520e7404789a881171bbc8284029805214d42ff85e90bce17f42ac8573073a17544d8809f134d) (ReplayFast.packedGroup 6 0xd741c9405b80b63be4003802901a2202c00280010ce6209441680b304ea1f7c02987fe80b7001c002805b01ae00140788ef90052001c068880b000219cc41682750ffe014c12988cf15562ab43178aae8053001483b800703ea00a4153849500ea167c07d80b480eb01d40ca80e70fbe20940c4800703ea00a43178a9d02b2035a05ac1030f3900a60f381dd01ae2afc003818b016a058c0cf800303ba035c0a9819b03ea0f4c1ec83c1079a2ae44ed8ab5005210cc0b9834b025a1a5438e80cd0a6e2b0461585d0816b001c0ee80d702a607d405a8abf031b276c0ce8ab5006a209a0c5c00703ba035c0a981f51d2e063405a819713b62ae40ce818a82e7020c0b980ef157a124c544419f82a607740dd419d805647645598057157102d68528dc100a2012c5598ab90102003405a83951569054e0ee914f000e28ec0cb819d03ba035c55c8067033e20640a9800703ba035c73181951cde2a6a0cfc0071cc620920cec0e71045065e00381f5032713cc0024191800e12541e683d31e85063e01a8ab4831b096c003418b93b6022455a418181161cb201dc03b0e25037606e8b9082ff022c7bc417b940a2ddc032804716e631b45b84175941a2e1404b8b8c82e7020c62f417189fe05c42eb8fc50eca10246b44171881a359a0b6ce8f02e23e4a067c37b184643ec1a980ce81bb0374508415b95de2e6407b8c9d1415055601c8a08828b2e0c50580971715046e81c8068822b092438786e3098a2f52089c2db02b60b94308410b821e0b3c2fc84bc820b284c5c480971725039e0ac839081bb02245ce40d5873a118a066c39d071502d61cf881481330e9440a409787462052044c3a7102901961d4881480af0eb440a4045808a2052023c3af102900fe1d0881480730ec440a403587122052018c1f1102900a606b83911565001e003882a804f166c0ea402584ca01a2010c59d0a1a072c84e85bf0489001e05a80070f3a009c012819b00ae00845f0877b18c200d43c0868f0df6132408d87ff105a209c8218115007e2c5c85e8df3195a025c22e82f321e9009e5f0877b18c2009465887fe804b001c77c802700ae167c0cd802517c21de45f187810d1e20b441486011c4e417482f904905ca116c12388cf09961b540298ff102260412013c057004209a406e80570042042c3ef402580ae0b5c1138ef9000f00845f0877917c6001c30f8005004e07744068025000220e43008bfd10020d846b98e531069009e0028159000a009c2d080bd00620644014807709e2369a014c027017a062a013c021006a00140138031007200c40c28be10ef6318404c800100523dca01cc10f05b616b461d4027833603545f080270f0a1c3c01c8f2b102500e640580210c3e2ff4124905f008e2012013c7d90fd62ff43eb4021804e077401c80570336039c01080651df10086010818504e6327c37a8cc10ff501960cd8fcd110a0e446324057800e209201cc027000e00e4002882505ae22ec77c403983ba009e4058057007203340cd882d0aea001c5e88089004e1fb202bc80b0fe6066c4678145105900e606680070c3e20bc3fa8025000e203401c81390cde2f4441c402997c21de45f187810d1e00a478585af1dfe1f5a014c60317c21e0434787eb005235e441f400780ae001c35f84fb02aa019202bc05700ca2f843c2870f08fa35cc6fc880a80cb1ffc02b819b000a05640bd880a80af3be40ba8be10ef61afc28c8057030a147c1b381731d5201940cb40578d7e05b402b816d10161ffc0cd817b97fa20b2067c5a30852033c212417583362f843c0868f0ef61afc2d18829089a20b20b9c1cf083905b60a986be82d3066c4164163894e07d20aac10f03a20d844f58155046a0bfa0adc5ab064e3b94384870d0bbe1d54347840482a7001403ac5a300e9053e2a0854b00d1053602c81f50ae5052e80e87ef101a3bb44074149856e0f7440a401d803a07e20a3c01d03e504e600e81c0826f00744704135803a2312098c01d1cad047600e8da8823300745fb4111803a309a086c01d1a19040e00e8f0481fb00740bf40e3803a274205fc01d0e1502ee00e86d08173007452040b7803a0a4a055c01d0d05029600e8358813f007483e409d803a27b2049c01d1e4d023e00e8d92811700747b34079803a293a03bc01d1bfd01d600e8c2c80d700746ac4069803a17ea011c28713e9008603586050c4600842838031004602f40b18605091e169c00284d103361de45f187810d1e176479c8078804700840358507033600c40d483710b3e01a47ad802320aa0074258822f091e075c52f853c804700840358075093e141c0cd81a91eb600c4258848f004602ac2a1848f0b4e0fe431387810d1e066c2eb845b032601f472a84cb09aa20b203ac02100d6141c0cd803103520dc42cf80691eb60074258822f091e073c2a1801514be298406290e080d70074010819b0062167c41480cd0fe620b43038f690b5600143c981a10cc21ffa014c1030fd5008640a8075011632d43bc8be30ef61bec3a2802100d6066c03b80cd011e070c437859d06d21a4c0a981850052219a047c08b17a201da045c07500d6066c03b8007019a11fc313877b0f0a1bec387887922421a4c42e81850b3a0b841b08ff5113d01de035880a80eb01ac40a84a500ea21cc6fe880a80eb066c46e406b902a)) (q (ReplayFast.packedGroup 6 0x6fc0c8810b05b204fc72480fb02060ba408f815305a617cc0684011800a00440cf81550b92000c0a980d10be637d40cf81a517a500460018155005a00c41cd8011001a03641744031805a0204042810308a6111c0b1402d8062011c01682d9000a054c06885f315ba0b3c0e4813b17d643140654031805a074c0ea80a71a3a2b742f981168007011c0cf800303a6075405181e91a3a32040748031005a2b742f9826b01a2034c0f280df19fd00c602383c5006100b60cf81a500b1000e02380b31a6e00c41eb83d1000a054c06885f30bde000c0b585a302e6144c21680e9005a109410084b7030642841fa8014800700140a984e1008e00c41eb83d1078a34dc0cf8c81176a083c67d84f901423dc40af800301d20162001c19f02be005c02380b3000601940b683331796274c06a813d0e6505b60aa81cb039205d20afc1bf13f104f687e82ef05ea04f202ccb7716e61234574404782aa011c002815302ca03442b685ef0b42057a023c155006200ac00b910d008e067c002856d0dca054c291826d02da074c02c81bb03d2014c0ba416d82aa00ac00b910d008e00140a980310ada3cdc52e85270dca067c10c82d9021605ea015c45b005502ce0b6809721d605e4059814303a203441048f928167025c0dc8a432066002c66280b302eb01940cf8fad02e905e60e981d51a3505b604b90eb02f2050c0e880d10c7a18fc19c816c82eb06945be4047808e05d20aac143022f01340684065833e20b201fc099007e019400b8b5717ce27ea018c165000900ae0158030818f374c25e408984ca045a015c0c7011200ac0aa8b8c818f031c00f8039140d031e5c280571419022604c80891419011e0638a09008e2dfa063c03f00ca281a062c0c7018a01a20b1c15309f1053e00f80391439046e0a180f91dc1025e0e68004809b054c00240138026046c026809703dd046e01f804713fd004e4fe8b6300ca2d9a007c01301020e4c05080a9001e00c4007816302ce01ea007c005029e066c040807f015202840a48ee30ba21494005800f1c02404404d80a700fa054c0ab8429036a004c00584b303ee051408d41f780f6032a0bdc1a502f5053e05480a103ee052201dc287029d00767ef90b5003a00ea0bfc6a90a4605fa0fcc4530bf202aa0fbc0f91dc500a60148d44829700a40a541f580522f92003c257000d0136026800683e700a463541f18052355a0f7c263000d07b60fd800683d700a446741c5805207120ccc02903310166014805883d300a43ae41e78a16001a0f2c029042d0776014885683af00a428141d58052223a0e9c02919ad07464f48006839f1e8400341cd90a2001a0e3c7e1000d070e0149066838300a42db41bf80523eca0dec02914ed06ee0148c5a836b00a43e641b180522f320d7c0290cf906b60148f4d000d06ae0148d2a834f00a480e41a580523b420d0d0ef000d067e3c38006832f4354003419180520c820c5c0291d4506260148e2482fb3fac00341778052381a0b9cfdb000d05ae537800682cb18e400341639836001a0b0c02905c50576253800682b718c400341598c56001a0a9c673000d051630b800682871854003413d805221a2097c029101904b6014880a822f00a418f410b80520c6a081c02902c903ee014815c81f3158400340f78aca001a07ac02904a5039e014880e81bf159c00340dd8c5e001a069c637000d034631a8006819b00a43ec40c38c5a001a05ac19b015b20b4024c029000e02b4002801700b620940578253119e012400380ad000a209433981a509f21ed441340af9ab6001a056c005011b001c339808b80b6022c3b2851d0fbe04e441485ab009e05c440c408b8052016c2ee905d119e04e4414407b80520aa202dc05b0f3901ce02d87b080ab00a46e140498c5e2dba022c0070ce62fb2021c2db02150106014831b09d60b6c08784bd02a201ea00dc423012500667bc80430d51005e00b801900360bec0ad8041184605147bc86a901ba010e00386290a46022a020c0190036005c17d815b008213ac0e384be8083006400d801705f612ac0ad401b827a005c505814319de03ac55c80c301f22e6400c84ab09d612f200cc0070052010409e80171416050c67780eb157203e45cc84a702c22d244358b5b00322e2c1e08b9c8033001c014801714162ae407c8b99094e006c00c8043056201ca021c007015a003c00b8a0b003209ec2b28567032206dc7b0834b00062c9c10f816b01a50106003801714162bbc07b81771731005e00380171e82010425380b4808300a40038f41005a32040b08b4921ce43b441e813f00e615940be4017800e00a4050802d01d23d0469b804906462ae45778b270016005c5c180f5015e2e6425383c31692439c5c581b5027e0d2c0018b75146a1b3200cc0410086011400c8a7c808b00a40b08125025236c417d404380861b9c17d401980321b9c57740198052058400c808d0082037c17d811f161a00a44358b5b02c2045c02a8852808700a400380b5094e000465c8c9d01ae2bbc5058117008a010c416885309d604940e38b9b14fa2c34014805516b6223c6698e69046e405a02ac24900aa1a7c35c812e816b001c5cc8851016a2ae465c8aef01ee00b450540b581f203d450580e915dd02ce0099055039a2b7202dc005000220b4014880b1f92016c3f940759846) (ReplayFast.packedGroup 6 0x12fa007c003001203dc0ee800b02a201ec6088f4101ba3b9c075800c8017000c00480f703ba01ec6088f4102b203740d880d7001900260078193000a00640078143000206b40cb84eb1e82002c00480cf002e000c6118143097617d424190410516070c0134017801e050c0cb84eb0016308c25f81ad04ca02ac08781bc8013000c0078143032e002c6118f41035a00640618195002e007c00e837b1dc621646f38353184203d46758087037a237c01b81db003603fc14c80090059007e00b800f0286065c0058c2309d6006425f813b0332109c00f8dc9024616940b9401f832e06b413280ab037a16940034017801e050c0cb800b184613ac0d684bf002e09940558f7b0379005e2868143018a4344286815102ae005c6e28bf50b2d002e0018143032e3d0400780190186002c1bd805b02a2055c00f80250006003c06180190286065c7a0800b00b6007c42c8ceb035a059c011805f0231008e0018143001e065c7a080190186002c02d801f01ea06b40118131011e00dc08087de805b04b40f5816918b22122013cbad1766015c50c40259b8a02ec358401f813a0dea00dc64500c604aa00cc0050032003c0a1819702a23d0400180c31e6e050c282812d0fbe03d407181810492017200cc0030a0a003c0a18f6b03e206f400081ad032e13ac7a080750046059c08d826f0ab2002c09b8f5b090a029200bc1430a1a146a007c1430031003602d80250006005c00680f9003e065407a8159033605142fc801b111a0a944e6802701b6003a013c00305b602ec114401b800617e401385f5001a005c0ac801f01f2065407a8145051604fc00d80b9061613e43f38dfa804f000c00b8159003e003407c819501ea03dc0ee815108ce009c0798d7f003602fc3f14027801a03dc0ee8467028a0a940d98dfa804b000c00b8159003e003407c819501ea03dc0cd8145007601e4012888d054a09940d58d7f02323c440134025800601e40ca80f5028a0a1409f80690a1a006c02f80bf1afe1f8a00dc19b02ee35fc3ef4017800603e40ac801f001a065407a80f7028a066404d801700361204094809301920434210800b0a9a151401680790222009404f81df050a061c1228dfb000900b600581451e5e07e427c80548037000c04d819902b23dac07d814119f6038425f40178136006c702400d803e005c0028157005a01b4006800301ee03e41bd81590062002c0f684f88063066407b820521fe12fa016c00301ee03e41bd801f002e00140ab80f5005a00cc0f58012805b03dc07c837b0016308c3578818802f03e40ca80f501ee05140de8d49002e0dec055800a803f000c0ac802d003e016a017c37b1ce62a2a016c09d00b5007e001800502b204e417080f701f205141bd802d003e0994003803b00f204441528da1002600bc0388203025500be13282b505a604841bd827b1ce603c44498a8505462d1200fc003000a03dc07c837b006a00b40ab81590272078c0cd8145005e00c400f85f70a7e0a9400581f31a9100d607b85450162002a018c03b0005007e0be8fed0066007a017c151033605dc017401f81ee03e41bd819b003e2a1c05680671039007e07b853504f600c44ec81690092007c0a7809113e100c64498a2f012227ca016c2e1005a04ac087800305c20014016812b01ee05640cd84b508ea07cc017c1c3111900b6001800505c205cc0ac814700c2080c1ab8a5e805701ec0014019809a056a00bc00304ca0584144828504ce3dac0d781d9002e05cc00180d7028a18f41328289050a17e4322859f0b36065407e888d1ed600040d581ff00d607d200bc0d7111a3dac0378001001f35fc0d5400b8006052406e8fe68007066c001400984ca02ec3974003801e00140e7800302ba20b4005856d00120e440578827025a1f7c00ac5af1b690026007800500060574416800b0012073c2b68015002e00646c38fdf0ec206a41cb85c91f5a041200bc0f5001e073c001815d13b62aac0ce818f005500560078005039e000c0ae81531e6e035c0c6400b82a6071c4128153038e016c001815d0116116c03388190022070407a81eb1cde2c72004c00f028a0144025807f00fa002c00481b701d63574044829a801f1b9c00740119cda0652007c005001e035c0088a8901ca01ca008c391001f000c0ae8f41001e005c008800302ba000400a81a5140a272c02b8b7b00322dc200ac011000613ac021401180020104001400f89e6000e0cf800f002200140a98165039a11ac06883d70be63be4373800302a20ba40858127023e0622001c155000a0594008800f00ca037c00181cd02960ef422d84ef11d20cb412482ed0fa90046002800f09de000c07a81550022005401a802b8fca09240734015807e2d72008c00f02aa44345c78b8d02a603442f880970912031c575400f82aa000c0088097002e01940158ebf001e001407a801514fe1f5402280cc802b005c008801500ce00ac00281651d7e007c8b8800301ea36940e28b56802b005c008802b000a000c007802d012e01940998045034d003e69c8c031bd200bc0078014805b2ca404c801f164a31b4591401180ca000c04b800502ca037c0a580450fe5000e04b8011000602140774003805a00446e9800302aa01940cf90f701da03bc65c80c101063b642e88ba11f4206947eb402d99260046001819f0022))) (q (q (ReplayFast.packedGroup 4 0x4402d8f37003100460158145000a054c0ad819700b602f40e084f30021006640c882500ce023200bc819022620a2009c1eb104a39bc0eb400f8b5605c2006c27b0055002e0978c011001000e0ac80028013000c006800b001203dc7a080f901ba14d41bd80350292153400780130032005c00d80f518160754734823103a6078c0108fed003a28544fb8a1d012209ec13e80ef13cd007601c8bc516a211245de401b93fa00e45b24019968600e44f84017801e002407b8f41001603e4006837b006a005c50f85d51449005e009800901ee002c01c80b48027000c00480dd01ee3d0400580f9001a0dec01a802f0006002407b8f41001a03e41bd8035001e03745e4800b029215345a2822d1782288404a84370a6a091c07a8c0b03aa39a45a981e300422eac0b78fed177e36fc2bb86db01221aac38282f50b71003e00480f901ee39cc006c05b0056000c00480f701f2003c42c8f4101ba050c0bf8ceb0019003e001800901ba03dc7a0800b0292308c213812500f6000c00480f701ba3d040058149001e02dc006400f8006002c00480f702b203746c5839309f2062a005c003001203e407b800f01ba02a40198f41029a0dec0098e7308e6000422d800b03d60684412882d0ede20a2007c003001203dc60881590016003c093811f026a) (ReplayFast.packedGroup 3 0x2e0cd882d000e000c07b80df001a3e24007800b033620b402d804f1051002e419860900a6002a007c819104a05c4414400d800a001c00181391df1001600081850382016a000c00d033620b4000812d00b61fcc0f587df1c5a1ffc16d8265022a1db44578009104d00060028001105a001c0018013002e1ffc16c8053023a00440028001105a2094007882880231fc440d881d04ca004200bc005000220b4378812c80270014057805a8023182c01e4007833600ac0b480050022016c0f5801302a604b43ef801b04ca001c81e8599002d006e09687ff13c209840d18e2d021220a2008c02b028a00140cb815302d2)) (q (ReplayFast.packedGroup 2 0x3e4096805b0fbe209c81e86090b5e17143ff4001800e00040cd8005001220b407b80df1cde069c3f180151065002e0028001000e002c06f81068017001409681eb1032019c4744005833620b40008185000e000c005800500b620641708067009211cc5ca8019034216840f3807703c200a2004c0090ad9) (ReplayFast.packedGroup 0 0x38003033620b4002800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25831 : (runProg 6 (evenMask 217) (s25831,get4 s25831 0) p25831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h42 h46 h52 h56 h64 h76 h80 h84 h90 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R (R (R (R Z4149 u20 20) u42 42) u84 84) u106 106)
  have u67 := (R (R (R (R Z4150 u20 20) u42 42) u84 84) u106 106)
  have u5 := (R (R (R (R Z4151 u20 20) u42 42) u84 84) u106 106)
  have u69 := (R (R (R (R Z4152 u20 20) u42 42) u84 84) u106 106)
  have u12 := (R (R (R (R (R Z4758 u20 20) u42 42) u76 76) u84 84) u106 106)
  have u26 := (R (R (R (R (R Z5078 u20 20) u42 42) u84 84) u90 90) u106 106)
  have u43 := (R (R (R (R (R Z5148 u20 20) u42 42) u84 84) u106 106) u107 107)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25831 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5109 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1110,Z6835,Z1110,Z1110⟩,Z1924,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z322 71),Z5497,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z6998 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 (R u43 Z2099 43) 57),Z3320⟩,⟨⟨(R Z620 u5 5),Z6006,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1582,Z7278,Z1582,Z1582⟩,(R u57 Z2518 57),Z3609⟩,⟨⟨(R u65 Z856 65),(R Z6526 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u106 106),(R Z7742 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2744 u54 54) u61 61),Z3862⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5147 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),Z6859,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1966,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5582,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1391,Z7100,Z1391,Z1391⟩,Z2259,Z3373⟩,⟨⟨(R u80 Z680 80),Z6118,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1604,(R Z7520 u52 52),Z1604,Z1604⟩,(R (R Z2585 u54 54) u58 58),Z3645⟩,⟨⟨Z935,Z6614,Z935,Z935⟩,⟨Z1820,(R Z7763 u28 28),Z1820,Z1820⟩,(R u126 Z2816 126),(R (R Z4920 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5192 u20 20) u84 84),Z141,Z141⟩,⟨(R u71 Z1174 71),Z6889,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u7 Z1996 7),(R u126 Z3204 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5710 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7136 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3449⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6358,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1650,(R Z7596 u28 28),Z1650,Z1650⟩,Z2643,Z3757⟩,⟨⟨Z1032,Z6698,Z1032,Z1032⟩,⟨Z1852,Z7808,Z1852,Z1852⟩,Z2865,(R (R Z4992 u42 42) u106 106)⟩⟩,⟨⟨⟨Z290,Z5298,Z290,Z290⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6911,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u56 Z2044 56),Z3257⟩,⟨⟨(R u12 Z499 12),(R (R Z5782 u42 42) u106 106),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u126 Z1546 126),Z7227,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2454,Z3531⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z6430,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u65 Z1703 65),(R Z7696 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2694,Z3825⟩,⟨⟨(R Z1075 u69 69),Z6752,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1868,(R u57 Z2941 57),(R (R Z5066 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5116 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R Z6841 u28 28),Z1118,Z1118⟩,(R u46 Z1929 46),(R u57 Z3029 57)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5511 u42 42) u106 106),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1370,(R Z7043 u28 28),Z1370,Z1370⟩,(R u43 Z2196 43),Z3326⟩,⟨⟨(R u109 Z629 109),(R Z6022 u52 52),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1589,(R Z7322 u28 28),Z1589,Z1589⟩,(R u121 Z2541 121),Z3615⟩,⟨⟨(R u26 Z882 26),(R Z6546 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u43 Z1773 43),(R Z7747 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2758,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5153 u20 20) u42 42) u84 84) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),Z6865,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z1974 u110 110),Z3105⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5610 u42 42) u106 106),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7114,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R Z2289 u106 106) u107 107),Z3382⟩,⟨⟨(R u80 Z692 80),Z6142,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z7527 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2605,Z3663⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6634,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1827,(R (R Z7768 u28 28) u52 52),Z1827,Z1827⟩,(R u56 Z2826 56),Z4933⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5225 u42 42) u106 106),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u56 Z1197 56),Z6893,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u71 Z2012 71),Z3211⟩,⟨⟨Z436,Z5745,Z436,Z436⟩,⟨Z1487,Z7153,Z1487,Z1487⟩,(R u62 (R u46 Z2368 46) 62),Z3500⟩,⟨⟨(R u71 Z748 71),Z6378,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z7639,Z1659,Z1659⟩,Z2647,Z3780⟩,⟨⟨Z1051,Z6717,Z1051,Z1051⟩,⟨Z1856,Z7814,Z1856,Z1856⟩,(R Z2872 u120 120),(R (R Z5016 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5432,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1277 121),(R Z6961 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2061,(R Z3261 u125 125)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5846,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1556,(R Z7248 u28 28),Z1556,Z1556⟩,Z2485,Z3547⟩,⟨⟨Z811,Z6446,Z811,Z811⟩,⟨Z1724,Z7714,Z1724,Z1724⟩,(R Z2713 u120 120),Z3829⟩,⟨⟨Z1082,(R Z6769 u28 28),Z1082,Z1082⟩,(R Z1894 u5 5),(R u121 Z2951 121),(R (R Z5071 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5125 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R (R Z6846 u28 28) u52 52),Z1124,Z1124⟩,Z1951,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z5532 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,Z7048,Z1376,Z1376⟩,(R u43 Z2206 43),Z3337⟩,⟨⟨(R u109 Z641 109),Z6058,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1594,(R Z7359 u28 28),Z1594,Z1594⟩,(R u121 Z2548 121),Z3620⟩,⟨⟨Z909,(R (R Z6562 u28 28) u52 52),Z909,Z909⟩,⟨Z1803,(R (R Z7752 u28 28) u52 52),Z1803,Z1803⟩,(R Z2767 u125 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5174 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z6874,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1981 7),Z3118⟩,⟨⟨(R u1 Z392 1),(R (R Z5615 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7128 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R Z2294 u76 76) u106 106),Z3388⟩,⟨⟨(R u7 Z719 7),Z6166,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z7588 u28 28),Z1637,Z1637⟩,Z2611,Z3670⟩,⟨⟨Z958,Z6650,Z958,Z958⟩,⟨Z1836,Z7779,Z1836,Z1836⟩,(R u56 Z2832 56),(R (R Z4956 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z5258 u42 42) u106 106),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1229 u84 84),Z6897,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u71 Z2019 71),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z5770 u42 42) u106 106),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R Z1497 u125 125),Z7159,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u109 Z2429 109),Z3517⟩,⟨⟨(R u80 Z788 80),(R Z6394 u52 52),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u1 Z1672 1),Z7662,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2652,Z3789⟩,⟨⟨Z1058,Z6723,Z1058,Z1058⟩,⟨Z1860,(R Z7828 u52 52),Z1860,Z1860⟩,(R Z2876 u120 120),Z5052⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5466 u42 42) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u26 Z1296 26),(R Z6982 u28 28),(R u26 Z1296 26),(R u26 Z1296 26)⟩,Z2074,(R u126 Z3294 126)⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5958,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1566,(R Z7253 u28 28),Z1566,Z1566⟩,(R u80 Z2490 80),Z3566⟩,⟨⟨(R u65 Z840 65),Z6478,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z7733 u28 28),Z1744,Z1744⟩,(R (R Z2717 u84 84) u120 120),Z3835⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6810,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u109 Z1899 109),(R u121 Z2956 121),(R (R Z5091 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5138 u20 20) u42 42) u84 84) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R Z6854 u52 52),Z1128,Z1128⟩,Z1957,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5545 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1386,Z7084,Z1386,Z1386⟩,(R u43 (R u12 Z2249 12) 43),Z3353⟩,⟨⟨Z657,(R Z6094 u52 52),Z657,Z657⟩,⟨Z1600,Z7508,Z1600,Z1600⟩,Z2560,Z3639⟩,⟨⟨(R Z915 u90 90),Z6582,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7759 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u126 Z2803 126),(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5182 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),Z6884,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u7 Z1990 7),Z3123⟩,⟨⟨(R u65 Z418 65),Z5659,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z7132 u28 28),Z1461,Z1461⟩,(R u109 Z2339 109),Z3441⟩,⟨⟨(R u7 Z725 7),Z6218,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1643,(R Z7592 u28 28),Z1643,Z1643⟩,(R Z2634 u52 52),Z3696⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6674,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1848,Z7799,Z1848,Z1848⟩,Z2851,Z4978⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5273 u42 42) u106 106),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6903,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2024,Z3246⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5775 u42 42) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R Z7178 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2437,Z3524⟩,⟨⟨(R u80 Z800 80),(R Z6410 u28 28),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1695 65),(R Z7690 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2660,Z3806⟩,⟨⟨(R Z1070 u69 69),Z6736,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1864,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5472 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6994 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R Z2081 u120 120),(R Z3315 u120 120)⟩,⟨⟨(R u12 Z561 12),Z5986,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1575,Z7261,Z1575,Z1575⟩,(R Z2501 u110 110),Z3589⟩,⟨⟨(R u65 Z849 65),Z6506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,(R Z7738 u28 28),Z1757,Z1757⟩,Z2738,Z3858⟩,⟨⟨Z1106,Z6825,Z1106,Z1106⟩,(R u109 Z1905 109),(R u121 Z2963 121),(R (R Z5100 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5110 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1112,(R Z6837 u52 52),Z1112,Z1112⟩,Z1925,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z330 71),Z5498,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R (R Z6999 u28 28) u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 (R u109 Z2126 109) 121),Z3321⟩,⟨⟨(R (R Z621 u5 5) u45 45),Z6010,(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,⟨Z1583,Z7279,Z1583,Z1583⟩,(R u57 Z2524 57),Z3611⟩,⟨⟨Z859,Z6530,Z859,Z859⟩,⟨(R Z1763 u106 106),(R Z7743 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2748,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5150 u20 20) u42 42) u84 84) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R Z6861 u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z1969,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),Z5587,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,Z7107,Z1392,Z1392⟩,(R u12 Z2261 12),Z3375⟩,⟨⟨(R u80 Z681 80),Z6126,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1605,(R Z7523 u28 28),Z1605,Z1605⟩,Z2589,Z3649⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6618,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1822,(R (R Z7764 u28 28) u52 52),Z1822,Z1822⟩,(R u126 Z2818 126),Z4922⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5209,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1175 71),Z6890,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u7 Z1997 7),(R u126 Z3206 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5713 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,Z7141,Z1475,Z1475⟩,(R (R u109 Z2347 109) u125 125),Z3491⟩,⟨⟨(R u71 Z742 71),(R Z6362 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1651 80),Z7607,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2644,Z3775⟩,⟨⟨(R Z1044 u5 5),(R Z6702 u52 52),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1853,(R Z7810 u52 52),Z1853,Z1853⟩,Z2866,(R (R Z5002 u42 42) u106 106)⟩⟩,⟨⟨⟨Z291,Z5299,Z291,Z291⟩,⟨(R u57 Z1248 57),Z6912,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2052,(R Z3258 u125 125)⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R (R Z5784 u42 42) u106 106),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R Z1547 u90 90),Z7234,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u46 Z2456 46),Z3534⟩,⟨⟨(R u80 Z808 80),Z6434,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1704 65),Z7705,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2695,Z3826⟩,⟨⟨Z1076,(R Z6754 u28 28),Z1076,Z1076⟩,Z1870,(R u57 Z2946 57),(R (R Z5067 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5117 u20 20) u42 42) u84 84) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,(R Z6843 u28 28),Z1119,Z1119⟩,Z1931,(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨Z334,Z5521,Z334,Z334⟩,⟨Z1372,Z7044,Z1372,Z1372⟩,(R u43 Z2197 43),Z3328⟩,⟨⟨Z631,Z6026,Z631,Z631⟩,⟨Z1590,(R Z7355 u28 28),Z1590,Z1590⟩,(R u121 Z2542 121),Z3616⟩,⟨⟨(R u26 Z884 26),(R Z6550 u28 28),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1788 u3 3),(R Z7749 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2761,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5155 u20 20) u42 42) u84 84) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z6867 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z1975 u110 110),Z3115⟩,⟨⟨(R u71 Z370 71),(R (R Z5611 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7118 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R (R Z2290 u76 76) u106 106) u107 107),Z3384⟩,⟨⟨(R Z703 u110 110),Z6150,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z7529 u28 28) u52 52),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2607,Z3665⟩,⟨⟨(R Z943 u3 3),Z6638,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1829,Z7772,Z1829,Z1829⟩,(R u56 Z2827 56),Z4936⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5237 u42 42) u106 106),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1203 u20 20),Z6894,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u71 Z2013 71),Z3231⟩,⟨⟨Z440,Z5748,Z440,Z440⟩,⟨Z1490,Z7155,Z1490,Z1490⟩,Z2401,Z3501⟩,⟨⟨(R u71 Z749 71),Z6382,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z7641 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2648,Z3783⟩,⟨⟨Z1053,Z6719,Z1053,Z1053⟩,⟨Z1857,Z7822,Z1857,Z1857⟩,(R Z2873 u120 120),(R (R Z5017 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5433 u42 42) u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1279 121),(R Z6972 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2067,(R Z3263 u125 125)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5855,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1557,(R Z7250 u28 28),Z1557,Z1557⟩,(R u80 Z2487 80),Z3550⟩,⟨⟨(R u1 Z814 1),Z6450,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u42 42),(R Z7716 u52 52),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R Z2714 u84 84) u120 120),Z3830⟩,⟨⟨Z1088,Z6794,Z1088,Z1088⟩,(R (R Z1895 u5 5) u45 45),(R u121 Z2952 121),(R (R Z5072 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5126 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R Z6847 u28 28),Z1125,Z1125⟩,Z1953,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z340 7),Z5538,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,(R Z7051 u52 52),Z1377,Z1377⟩,(R u43 Z2207 43),Z3341⟩,⟨⟨(R u109 Z644 109),(R Z6062 u28 28),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1595,(R (R Z7360 u28 28) u52 52),Z1595,Z1595⟩,(R u121 Z2550 121),Z3632⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6566 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7753 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R Z2769 u125 125),Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5178 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z6876 u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1984 7),Z3119⟩,⟨⟨(R u1 Z398 1),(R (R Z5616 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7129 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u109 Z2332 109),Z3390⟩,⟨⟨(R u7 Z720 7),Z6178,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1638 80),(R Z7589 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2612,Z3689⟩,⟨⟨Z961,Z6654,Z961,Z961⟩,⟨Z1845,(R Z7789 u52 52),Z1845,Z1845⟩,(R u56 Z2834 56),Z4965⟩⟩,⟨⟨⟨Z247,Z5266,Z247,Z247⟩,⟨(R (R Z1230 u84 84) u120 120),Z6898,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u71 Z2021 71),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5772 u42 42) u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1498 u125 125),Z7164,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u109 Z2430 109),Z3519⟩,⟨⟨(R u80 Z794 80),Z6398,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1689 65),Z7663,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2656,Z3801⟩,⟨⟨Z1060,Z6725,Z1060,Z1060⟩,⟨Z1861,(R Z7844 u52 52),Z1861,Z1861⟩,Z2877,Z5056⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5467 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6988,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R Z2077 u120 120),(R u126 Z3302 126)⟩,⟨⟨(R u12 Z548 12),Z5962,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1569,(R Z7254 u28 28),Z1569,Z1569⟩,(R u80 Z2498 80),Z3568⟩,⟨⟨(R u65 Z843 65),(R Z6486 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R Z7734 u28 28),Z1750,Z1750⟩,(R (R Z2718 u84 84) u120 120),Z3837⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6814,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z1900,(R u121 Z2957 121),(R (R (R (R Z5092 u20 20) u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5142 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z6856,Z1129,Z1129⟩,Z1960,(R u121 Z3057 121)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5547 u42 42) u106 106),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1388,(R Z7085 u28 28),Z1388,Z1388⟩,(R u43 Z2250 43),Z3357⟩,⟨⟨(R u46 Z659 46),Z6098,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1601,(R Z7510 u52 52),Z1601,Z1601⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3641⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6594 u52 52),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7760 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u126 Z2806 126),(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5185 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),Z6885,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u7 Z1992 7),(R u126 Z3200 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z5668 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7133 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3443⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6226 u52 52),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1644 80),(R Z7593 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2635 u52 52),Z3750⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6682 u52 52),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1849,(R Z7801 u52 52),Z1849,Z1849⟩,Z2862,(R (R Z4981 u42 42) u106 106)⟩⟩,⟨⟨⟨Z287,(R (R Z5275 u42 42) u106 106),Z287,Z287⟩,⟨(R (R Z1234 u84 84) u120 120),Z6905,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2030,Z3247⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5777 u42 42) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1536 126),Z7203,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u109 Z2441 109),Z3525⟩,⟨⟨(R u80 Z804 80),Z6418,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1698 65),(R Z7692 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2661,Z3822⟩,⟨⟨(R Z1072 u69 69),(R Z6738 u28 28),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1865,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5493,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1341,(R Z6995 u28 28),Z1341,Z1341⟩,(R Z2082 u120 120),Z3317⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z5990 u28 28),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1579,Z7262,Z1579,Z1579⟩,Z2507,Z3591⟩,⟨⟨(R u65 Z851 65),Z6510,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u106 106),(R (R Z7739 u28 28) u52 52),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R Z2740 u54 54) u61 61),Z3859⟩,⟨⟨Z1107,(R Z6829 u28 28),Z1107,Z1107⟩,(R u109 Z1911 109),(R (R u121 Z2964 121) u125 125),(R (R Z5101 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5111 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1113,(R Z6839 u28 28),Z1113,Z1113⟩,(R u46 Z1926 46),(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u71 Z331 71),Z5502,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,Z7012,Z1368,Z1368⟩,(R u121 (R u109 Z2128 109) 121),Z3322⟩,⟨⟨(R (R Z625 u5 5) u45 45),Z6014,(R (R Z625 u5 5) u45 45),(R (R Z625 u5 5) u45 45)⟩,⟨Z1586,(R Z7281 u52 52),Z1586,Z1586⟩,(R u121 Z2535 121),Z3613⟩,⟨⟨Z864,(R Z6538 u28 28),Z864,Z864⟩,⟨(R Z1764 u106 106),(R Z7744 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2755,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5151 u20 20) u42 42) u84 84) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z6862,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z1971 u110 110),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R Z5588 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1393,(R Z7108 u28 28),Z1393,Z1393⟩,(R u12 Z2262 12),Z3376⟩,⟨⟨(R u80 Z689 80),(R Z6130 u28 28),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1606,(R Z7524 u28 28),Z1606,Z1606⟩,Z2598,Z3651⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6622 u52 52),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1823,(R Z7765 u28 28),Z1823,Z1823⟩,(R Z2821 u120 120),(R (R Z4927 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5212 u42 42) u106 106),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1177,(R Z6891 u28 28),Z1177,Z1177⟩,(R u71 Z2007 71),(R u126 Z3208 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5715 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,Z7146,Z1476,Z1476⟩,(R u62 (R u46 Z2362 46) 62),Z3495⟩,⟨⟨(R u71 Z745 71),Z6370,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1652 80),Z7608,(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2645,Z3776⟩,⟨⟨(R Z1046 u5 5),(R Z6710 u52 52),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1854,Z7811,Z1854,Z1854⟩,Z2868,(R (R Z5014 u42 42) u106 106)⟩⟩,⟨⟨⟨Z292,Z5308,Z292,Z292⟩,⟨(R u121 Z1274 121),Z6955,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2057,(R Z3259 u125 125)⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R (R Z5785 u42 42) u106 106),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1553,(R Z7238 u28 28),Z1553,Z1553⟩,Z2459,Z3545⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z6438,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1706,Z7707,Z1706,Z1706⟩,Z2700,Z3827⟩,⟨⟨Z1077,Z6755,Z1077,Z1077⟩,Z1871,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5068 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5121 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,(R Z6844 u28 28),Z1121,Z1121⟩,(R u46 Z1935 46),(R u57 Z3031 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z5522 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,Z7046,Z1373,Z1373⟩,(R u43 Z2198 43),Z3333⟩,⟨⟨(R u109 Z632 109),Z6030,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1591,(R Z7357 u28 28),Z1591,Z1591⟩,(R u121 Z2544 121),Z3617⟩,⟨⟨(R Z887 u20 20),(R Z6554 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1794,(R Z7750 u28 28),Z1794,Z1794⟩,Z2764,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5156 u20 20) u42 42) u84 84) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),Z6869,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z1976 u110 110),Z3116⟩,⟨⟨Z387,(R (R Z5612 u42 42) u106 106),Z387,Z387⟩,⟨(R (R Z1443 u76 76) u90 90),Z7124,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R (R (R Z2291 u76 76) u106 106) u107 107),Z3385⟩,⟨⟨Z705,Z6154,Z705,Z705⟩,⟨Z1633,(R Z7568 u28 28),Z1633,Z1633⟩,Z2608,Z3666⟩,⟨⟨Z954,Z6642,Z954,Z954⟩,⟨Z1831,(R Z7774 u52 52),Z1831,Z1831⟩,(R u56 Z2828 56),Z4952⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5247,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1210,Z6895,Z1210,Z1210⟩,(R u71 Z2016 71),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z5768 u42 42) u106 106),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R Z1495 u125 125),(R Z7156 u52 52),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u43 Z2407 43),Z3505⟩,⟨⟨(R u71 Z751 71),Z6386,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z7648 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2649,Z3784⟩,⟨⟨Z1054,Z6720,Z1054,Z1054⟩,⟨Z1858,Z7823,Z1858,Z1858⟩,(R Z2874 u120 120),(R (R Z5019 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5444 u42 42) u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1280 121),Z6978,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2069,(R u126 Z3291 126)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5868,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1560,(R Z7251 u28 28),Z1560,Z1560⟩,Z2488,Z3563⟩,⟨⟨(R u1 Z817 1),(R Z6454 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,Z7717,Z1735,Z1735⟩,(R (R Z2715 u84 84) u120 120),Z3832⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6795,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z1897 u5 5) u45 45),(R u121 Z2953 121),(R (R Z5088 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z5128 u20 20) u42 42) u84 84) u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1126,Z6848,Z1126,Z1126⟩,Z1954,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z341 7),Z5540,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,Z7052,Z1379,Z1379⟩,Z2242,Z3351⟩,⟨⟨(R Z646 u69 69),Z6074,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1597,(R Z7491 u28 28),Z1597,Z1597⟩,(R u121 Z2551 121),Z3633⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6570,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1814 u67 67),(R Z7754 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R Z2770 u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5179 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R Z6879 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1986 7),Z3120⟩,⟨⟨(R u1 Z404 1),Z5648,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1447,(R Z7130 u28 28),Z1447,Z1447⟩,(R u109 Z2334 109),Z3433⟩,⟨⟨(R u7 Z722 7),(R Z6194 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1640 80),(R Z7590 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2613,Z3690⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6666 u52 52),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1846,Z7791,Z1846,Z1846⟩,Z2836,Z4966⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5270 u42 42) u106 106),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6899 u52 52),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u71 Z2022 71),Z3243⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5773 u42 42) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1499 u125 125),Z7169,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u109 Z2431 109),Z3521⟩,⟨⟨(R u80 Z798 80),Z6402,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1692 65),(R Z7688 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2657,Z3803⟩,⟨⟨Z1064,Z6726,Z1064,Z1064⟩,Z1862,(R u56 Z2888 56),(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5469 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6990 u52 52),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R Z2079 u120 120),(R u126 Z3303 126)⟩,⟨⟨(R u12 Z550 12),Z5974,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1572,(R (R Z7255 u28 28) u52 52),Z1572,Z1572⟩,(R u80 Z2499 80),Z3570⟩,⟨⟨(R u65 Z845 65),(R Z6494 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,(R Z7736 u28 28),Z1751,Z1751⟩,Z2719,Z3839⟩,⟨⟨Z1103,Z6818,Z1103,Z1103⟩,(R u109 Z1902 109),(R u121 Z2961 121),(R (R Z5096 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5144 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z6857,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1962,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z5549 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,(R Z7093 u52 52),Z1389,Z1389⟩,(R u43 (R u12 Z2251 12) 43),Z3359⟩,⟨⟨(R u46 Z670 46),Z6102,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1602,(R Z7512 u28 28),Z1602,Z1602⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3642⟩,⟨⟨Z917,Z6602,Z917,Z917⟩,⟨Z1818,(R (R Z7761 u28 28) u52 52),Z1818,Z1818⟩,(R u126 Z2807 126),(R (R (R (R Z4911 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5186 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),Z6887,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u7 Z1993 7),(R u126 Z3201 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5670 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7134 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3445⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6350,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1646 80),(R Z7594 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2640,Z3754⟩,⟨⟨(R Z969 u67 67),Z6686,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1850,Z7803,Z1850,Z1850⟩,Z2863,Z4986⟩⟩,⟨⟨⟨Z288,(R (R Z5276 u42 42) u106 106),Z288,Z288⟩,⟨Z1235,Z6906,Z1235,Z1235⟩,(R u56 Z2036 56),Z3254⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z5778 u42 42) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1541 126),Z7204,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u109 Z2443 109),Z3528⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z6422,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u65 Z1700 65),(R Z7693 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2663,Z3823⟩,⟨⟨(R Z1073 u69 69),Z6739,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1866,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5494,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R Z6996 u28 28),Z1358,Z1358⟩,Z2083,Z3318⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),Z5998,(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1580,Z7266,Z1580,Z1580⟩,(R u57 Z2509 57),Z3594⟩,⟨⟨(R u65 Z853 65),Z6514,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u106 106),(R Z7740 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R Z2741 u54 54) u61 61),Z3860⟩,⟨⟨Z1108,Z6831,Z1108,Z1108⟩,(R u109 Z1914 109),(R u126 (R u121 Z2992 121) 126),(R (R Z5102 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5114 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1115,(R Z6840 u28 28),Z1115,Z1115⟩,Z1928,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z332 71),Z5504,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,Z7041,Z1369,Z1369⟩,(R u43 Z2194 43),Z3325⟩,⟨⟨Z628,Z6018,Z628,Z628⟩,⟨Z1588,Z7289,Z1588,Z1588⟩,(R u121 Z2538 121),Z3614⟩,⟨⟨(R u26 Z873 26),(R Z6542 u28 28),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1765,(R (R Z7746 u28 28) u52 52),Z1765,Z1765⟩,Z2757,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5152 u20 20) u42 42) u84 84) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),Z6864,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z1972 u110 110),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5598 u42 42) u106 106),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1427,Z7111,Z1427,Z1427⟩,Z2285,Z3380⟩,⟨⟨(R u80 Z690 80),Z6138,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7526 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2602,Z3661⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z6626,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1825,(R (R Z7766 u28 28) u52 52),Z1825,Z1825⟩,Z2825,Z4932⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5221,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1182,Z6892,Z1182,Z1182⟩,(R u71 Z2010 71),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5716 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z7147,Z1485,Z1485⟩,(R u62 (R u46 Z2364 46) 62),Z3498⟩,⟨⟨(R u71 Z746 71),Z6374,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,(R Z7633 u28 28),Z1654,Z1654⟩,Z2646,Z3778⟩,⟨⟨(R Z1049 u5 5),Z6713,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1855,(R Z7813 u52 52),Z1855,Z1855⟩,Z2869,(R (R Z5015 u42 42) u106 106)⟩⟩,⟨⟨⟨Z293,(R (R Z5421 u42 42) u106 106),Z293,Z293⟩,⟨(R u121 Z1276 121),(R Z6957 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2058,(R Z3260 u125 125)⟩,⟨⟨Z531,(R (R Z5788 u42 42) u106 106),Z531,Z531⟩,⟨Z1554,(R Z7246 u52 52),Z1554,Z1554⟩,(R u46 Z2465 46),Z3546⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z6442 u52 52),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1712,Z7708,Z1712,Z1712⟩,Z2706,Z3828⟩,⟨⟨Z1079,Z6756,Z1079,Z1079⟩,(R (R Z1893 u5 5) u45 45),(R u121 Z2949 121),(R (R Z5069 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5122 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,(R Z6845 u28 28),Z1123,Z1123⟩,Z1937,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u7 Z337 7),Z5528,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,Z7047,Z1375,Z1375⟩,(R u43 Z2200 43),Z3335⟩,⟨⟨(R u109 Z635 109),Z6046,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1592,(R Z7358 u28 28),Z1592,Z1592⟩,(R u121 Z2547 121),Z3619⟩,⟨⟨Z897,(R Z6558 u28 28),Z897,Z897⟩,⟨Z1797,(R Z7751 u28 28),Z1797,Z1797⟩,(R Z2766 u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5172 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z6870,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z1977,Z3117⟩,⟨⟨(R u1 Z389 1),(R (R Z5613 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7126 u52 52),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R (R (R Z2292 u76 76) u106 106) u107 107),Z3386⟩,⟨⟨(R u7 Z716 7),(R Z6162 u52 52),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1635 80),(R Z7578 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2610,Z3668⟩,⟨⟨Z956,(R Z6646 u52 52),Z956,Z956⟩,⟨Z1833,Z7778,Z1833,Z1833⟩,(R u56 Z2830 56),Z4953⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5248 u42 42) u106 106),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1222,Z6896,Z1222,Z1222⟩,(R u71 Z2018 71),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u26 Z446 26),(R (R Z5769 u42 42) u106 106),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1496 u125 125),Z7158,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2425 u45 45),Z3506⟩,⟨⟨(R u80 Z787 80),Z6390,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u1 Z1668 1),(R (R Z7650 u28 28) u52 52),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2651,Z3786⟩,⟨⟨Z1056,(R Z6721 u28 28),Z1056,Z1056⟩,⟨Z1859,(R Z7825 u52 52),Z1859,Z1859⟩,(R Z2875 u120 120),(R (R Z5020 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5454 u42 42) u106 106),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1282 u90 90),(R Z6980 u52 52),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2071,(R u126 Z3293 126)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5954,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1563,(R Z7252 u28 28),Z1563,Z1563⟩,(R u80 Z2489 80),Z3564⟩,⟨⟨(R u1 Z823 1),Z6466,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,(R Z7725 u52 52),Z1741,Z1741⟩,(R Z2716 u84 84),Z3833⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z6808 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z1898,(R u121 Z2955 121),(R (R Z5089 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5134 u20 20) u84 84),Z35,Z35⟩,⟨Z1127,Z6852,Z1127,Z1127⟩,Z1956,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z5544 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z7083,Z1384,Z1384⟩,(R u43 Z2248 43),Z3352⟩,⟨⟨Z652,Z6082,Z652,Z652⟩,⟨Z1598,(R Z7502 u28 28),Z1598,Z1598⟩,Z2556,Z3635⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6574,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z7757 u28 28) u52 52),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R Z2771 u125 125),Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5181 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),Z6880,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u7 Z1987 7),Z3121⟩,⟨⟨(R u65 Z415 65),Z5658,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1458,(R Z7131 u28 28),Z1458,Z1458⟩,(R u109 Z2336 109),Z3437⟩,⟨⟨(R u7 Z723 7),Z6214,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1642 80),(R Z7591 u28 28),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2632,Z3691⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6670,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1847,Z7798,Z1847,Z1847⟩,Z2838,(R (R Z4969 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5272 u42 42) u106 106),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1232 u120 120),Z6900,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u71 Z2023 71),Z3245⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5774 u42 42) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R Z7170 u52 52),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2435,Z3522⟩,⟨⟨(R u80 Z799 80),Z6406,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1694 65),(R Z7689 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2658,Z3805⟩,⟨⟨Z1067,Z6731,Z1067,Z1067⟩,Z1863,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5471 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6993 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R Z2080 u120 120),(R u126 Z3306 126)⟩,⟨⟨(R u12 Z555 12),Z5978,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1574,Z7258,Z1574,Z1574⟩,(R u80 Z2500 80),Z3572⟩,⟨⟨(R u65 Z847 65),Z6502,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R Z7737 u28 28),Z1754,Z1754⟩,Z2735,Z3854⟩,⟨⟨Z1105,Z6821,Z1105,Z1105⟩,Z1903,(R u121 Z2962 121),(R (R Z5098 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5146 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),Z6858,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1963,Z3071⟩,⟨⟨(R u71 Z364 71),(R (R Z5550 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,(R Z7097 u28 28),Z1390,Z1390⟩,(R u43 (R u12 Z2252 12) 43),Z3372⟩,⟨⟨(R u80 Z679 80),Z6114,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1603,Z7518,Z1603,Z1603⟩,(R (R Z2584 u52 52) u58 58),Z3644⟩,⟨⟨Z932,Z6610,Z932,Z932⟩,⟨Z1819,(R Z7762 u28 28),Z1819,Z1819⟩,(R u126 Z2815 126),(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,(R (R Z5189 u20 20) u84 84),Z87,Z87⟩,⟨(R u71 Z1172 71),Z6888,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u7 Z1995 7),(R u126 Z3203 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5671 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z7135 u28 28) u52 52),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3446⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6354,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1649 80),(R (R Z7595 u28 28) u52 52),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2642,Z3756⟩,⟨⟨Z1023,(R Z6694 u52 52),Z1023,Z1023⟩,⟨Z1851,Z7804,Z1851,Z1851⟩,Z2864,Z4990⟩⟩,⟨⟨⟨Z289,Z5293,Z289,Z289⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6909,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u56 Z2042 56),Z3255⟩,⟨⟨Z493,(R (R Z5779 u42 42) u106 106),Z493,Z493⟩,⟨(R u126 Z1542 126),(R Z7217 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2452 u107 107),Z3530⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z6426,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u65 Z1701 65),(R (R Z7695 u28 28) u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2665,Z3824⟩,⟨⟨(R Z1074 u69 69),Z6745,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z1867,(R u57 Z2939 57),(R (R (R (R Z5063 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5495,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z6997 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 (R u43 Z2097 43) 57),Z3319⟩,⟨⟨Z599,Z6002,Z599,Z599⟩,⟨Z1581,Z7267,Z1581,Z1581⟩,(R u57 Z2512 57),Z3596⟩,⟨⟨(R u65 Z854 65),Z6518,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R Z7741 u28 28),Z1761,Z1761⟩,(R (R Z2743 u54 54) u61 61),Z3861⟩,⟨⟨Z1109,Z6832,Z1109,Z1109⟩,(R Z1920 u69 69),(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5105 u20 20) u42 42) u84 84) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25831 ok25831)
