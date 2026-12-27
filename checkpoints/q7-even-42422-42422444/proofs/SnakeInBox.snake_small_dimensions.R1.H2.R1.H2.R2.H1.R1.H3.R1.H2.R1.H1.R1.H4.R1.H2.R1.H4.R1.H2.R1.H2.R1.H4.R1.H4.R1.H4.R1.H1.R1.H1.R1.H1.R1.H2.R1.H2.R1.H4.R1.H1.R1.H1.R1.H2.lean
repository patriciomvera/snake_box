import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s30989 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981868287690752024) (lf 90117) (lf 90117)) (node (lf 125355869642914) (lf 8486421102795223040044) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082885) (lf 9150566961834990714964) (lf 114912724082885) (lf 114912724082885)) (node (lf 3285391) (lf 101165002047508) (lf 3285391) (lf 3285391))) (node (node (lf 95118293049477) (lf 8412535038512355262492) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 1008926169741606964) (lf 11879702699) (lf 11879702699)) (node (lf 14295834777) (lf 1130493675819008012) (lf 14295834777) (lf 14295834777)) (lf 3408183)) (node (node (lf 46732801187861) (lf 116559775957036) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 954868679756480570) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 125909316706469) (lf 137999447474208) (lf 125909316706469) (lf 125909316706469)) (lf 3539327)) (node (node (lf 4228128799) (lf 125358016593996) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 9150593972437638709312) (lf 15235375299) (lf 15235375299)) (node (lf 131407076245678) (lf 1103509464806129726) (lf 131407076245678) (lf 131407076245678)) (lf 105561572507659))) (node (node (node (lf 1204363) (lf 9150539907251877609496) (lf 1204363) (lf 1204363)) (node (lf 126456052433063) (lf 8486529189186280128556) (lf 126456052433063) (lf 126456052433063)) (node (lf 6375989323) (lf 1008926170412744794) (lf 6375989323) (lf 6375989323)) (node (lf 3244301) (lf 127555697704982) (lf 3244301) (lf 3244301))) (node (node (lf 647215) (lf 8043645193033766928412) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1008906378532044854) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16779010250) (lf 1130491477332590612) (lf 16779010250) (lf 16779010250)) (lf 3522881)) (node (node (lf 84022336846697872777953286) (lf 15301640244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251527134608856825886) (lf 1035940071326974010) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16040911075) (lf 1130534359360454692) (lf 16040911075) (lf 16040911075)) (lf 12214951990)) (node (node (lf 53330676293661) (lf 125359358771296) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 9150539933640156676168) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007267) (lf 134705744511070) (lf 2007267) (lf 2007267)) (lf 136347495776267))) (node (node (node (lf 10000375941) (lf 116558702215196) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 105557411708980) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 1117018060370149476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162395) (lf 8560081973902582349860) (lf 3162395) (lf 3162395))) (node (node (lf 3288473613) (lf 918820093004709916) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856932) (lf 8265042165009354391606) (lf 169328347856932) (lf 169328347856932)) (node (lf 12913153249393756454942) (lf 137999446966294) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244383)) (node (node (lf 50031738740763) (lf 12885426234) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421881) (lf 123153758814266) (lf 106115691421881) (lf 106115691421881)) (node (lf 1117020816129425608) (lf 1130507971483648042) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1032199)) (node (node (lf 123708011454617) (lf 94561892728876) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259970569) (lf 9150620998433449492552) (lf 57729259970569) (lf 57729259970569)) (node (lf 206716307161192) (lf 130854232637448) (lf 206716307161192) (lf 206716307161192)) (lf 100065759117336))) (node (node (node (lf 221195) (lf 85765799706652) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 981894675969933364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704818709) (lf 16845832200) (lf 5704818709) (lf 5704818709)) (node (lf 3162411) (lf 882809992917844030) (lf 3162411) (lf 3162411))) (node (node (lf 1543675923) (lf 1008892085552283676) (lf 1543675923) (lf 1543675923)) (node (lf 101167352135846) (lf 8265123229802647207990) (lf 101167352135846) (lf 101167352135846)) (node (lf 6778806339) (lf 1130496975293464602) (lf 6778806339) (lf 6778806339)) (lf 3359091)) (node (node (lf 1946378261) (lf 125357211287616) (lf 1946378261) (lf 1946378261)) (node (lf 7121298999747529801888) (lf 918839884214009920) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449960551) (lf 1103509463866605616) (lf 7449960551) (lf 7449960551)) (lf 1008906378532012039)) (node (node (lf 15235063971) (lf 1008900880973905964) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 8486511192379956658252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1153058959936815292) (lf 666609716973174796) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 774702705905336344)))) (node (node (node (node (lf 286727) (lf 83571339903000) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 8412670155297269645356) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 9150593983432754987092) (lf 130306155323589) (lf 130306155323589)) (node (lf 3416479) (lf 936849887495585812) (lf 3416479) (lf 3416479))) (node (node (lf 6346382602072256233604) (lf 864776894657544220) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1117015860944044084) (lf 11745452199) (lf 11745452199)) (node (lf 16711753881) (lf 1130500272888872972) (lf 16711753881) (lf 16711753881)) (lf 3391803)) (node (node (lf 117108525670547) (lf 126455380754476) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 1116998268757737530) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041039229092) (lf 1130496975964553252) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 85765396856839)) (node (node (lf 6375596059) (lf 119860995244116) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 1116998269160849472) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047094321) (lf 1103509465208782916) (lf 7047094321) (lf 7047094321)) (lf 1008918473160097803))) (node (node (node (lf 1597587) (lf 9150593950447406153752) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1035922479409578028) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712335) (lf 9150612004428334268512) (lf 1712335) (lf 1712335)) (node (lf 3211535) (lf 828755800259641370) (lf 3211535) (lf 3211535))) (node (node (lf 1433745) (lf 7527172387765978988572) (lf 1433745) (lf 1433745)) (node (lf 105564995961004) (lf 100064014319670) (lf 105564995961004) (lf 105564995961004)) (node (lf 745557) (lf 1130500273425743892) (lf 745557) (lf 745557)) (lf 3195211)) (node (node (lf 1253401) (lf 1032244) (lf 1253401) (lf 1253401)) (node (lf 864796144030826654) (lf 981901273039798330) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908841) (lf 138001058676774) (lf 1908841) (lf 1908841)) (lf 13691347020)) (node (node (lf 87046200935750735069642768) (lf 15033417824) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7822338331541218279556) (lf 981894677043822664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859763) (lf 666609712007053320) (lf 1859763) (lf 1859763)) (lf 85772107743256))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 123151745237044) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724066449) (lf 136347898544234) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293467) (lf 1044936279760633894) (lf 3293467) (lf 3293467))) (node (node (lf 5435957257) (lf 8265096193911231774748) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 7822338321638029361206) (lf 1499191) (lf 1499191)) (node (lf 6510338129) (lf 138000520839190) (lf 6510338129) (lf 6510338129)) (lf 3424613)) (node (node (lf 85232590957989897410068490) (lf 14630469690) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 136347495776314) (lf 106115691389089) (lf 106115691389089)) (node (lf 136355080093896) (lf 138000118562858) (lf 136355080093896) (lf 136355080093896)) (lf 981879282806915079)) (node (node (lf 8265006124671624773776) (lf 94566456131628) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646789) (lf 1117002667207360584) (lf 1646789) (lf 1646789)) (node (lf 16712016057) (lf 666609712141336588) (lf 16712016057) (lf 16712016057)) (lf 112160387203096))) (node (node (node (lf 1269899) (lf 981870486713958428) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 109959619084340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843413) (lf 134704133701640) (lf 1843413) (lf 1843413)) (node (lf 3391789) (lf 909834889216999492) (lf 3391789) (lf 3391789))) (node (node (lf 3422773267) (lf 9150611967044938924060) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184567) (lf 8412724203990356328502) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789603) (lf 1130514567479771162) (lf 15369789603) (lf 15369789603)) (lf 3408249)) (node (node (lf 88521223397525) (lf 112163608428616) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933327044768) (lf 8265096213702441074752) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8523735143) (lf 138001461477438) (lf 8523735143) (lf 8523735143)) (lf 100062672109579)) (node (node (lf 12013887651) (lf 94566456180780) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 1026932872340865100) (lf 120410416455883) (lf 120410416455883)) (node (lf 1720444884563509310) (lf 8560027917512914272268) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1026904284635496472)))) (node (node (node (node (lf 286739) (lf 7527172385566955733016) (lf 286739) (lf 286739)) (node (lf 10847144912192639614982) (lf 954857687458938924) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 936861435992506508) (lf 1026937271729553492) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3383707) (lf 7674755343157132083220) (lf 3383707) (lf 3383707))) (node (node (lf 7527046286980775231620) (lf 981870486714007580) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 126450951569460) (lf 16040452263) (lf 16040452263)) (node (lf 6376087579) (lf 1103496267310956556) (lf 6376087579) (lf 6376087579)) (lf 3244351)) (node (node (lf 117108525670533) (lf 12214255668) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244527) (lf 981894675969933370) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 138001058660388) (lf 1892455) (lf 1892455)) (lf 954848888546885639)) (node (node (lf 10805829787) (lf 14227947604) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 8412634141893413404744) (lf 125907571876035) (lf 125907571876035)) (node (lf 202317119488048) (lf 138002266046538) (lf 202317119488048) (lf 202317119488048)) (lf 116557561544788))) (node (node (node (lf 872488965) (lf 83571340296216) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1116987274044571692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958095) (lf 1117015860944126048) (lf 1958095) (lf 1958095)) (node (lf 3326223) (lf 1044936279357980704) (lf 3326223) (lf 3326223))) (node (node (lf 1695883) (lf 8412616103305648078876) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 8043645207327418089526) (lf 1466419) (lf 1466419)) (node (lf 794701) (lf 1130514567077117972) (lf 794701) (lf 794701)) (lf 3342667)) (node (node (lf 18143619751945) (lf 112162400469046) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144030826654) (lf 1117009263874179130) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047274569) (lf 1130517866820010022) (lf 7047274569) (lf 7047274569)) (lf 15301640199)) (node (node (lf 123705863954589) (lf 15301853284) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172896167501956) (lf 1008916274808094792) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2007253) (lf 1044925280483049480) (lf 2007253) (lf 2007253)) (lf 7822122132363240767512))) (node (node (node (lf 319495) (lf 6715389547731715719196) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 8456192052) (lf 95119232770189) (lf 95119232770189)) (node (lf 941365585509941392) (lf 137999044263944) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244321) (lf 909828291207708714) (lf 3244321) (lf 3244321))) (node (node (lf 10805715085) (lf 954848891365916700) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 9150503894947532996662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17248821457) (lf 138002668584982) (lf 17248821457) (lf 17248821457)) (lf 3391851)) (node (node (lf 711654513434574986) (lf 868410) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197744801) (lf 8265042170506912530496) (lf 141300197744801) (lf 141300197744801)) (node (lf 1630363545429098570) (lf 138001058758704) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1026915279751708683)) (node (node (lf 2617548835) (lf 8264961094718503436332) (lf 2617548835) (lf 2617548835)) (node (lf 1908937) (lf 954875278302806092) (lf 1908937) (lf 1908937)) (node (lf 2056429) (lf 6124985642184786214924) (lf 2056429) (lf 2056429)) (lf 125354526933016))) (node (node (node (lf 42334217805837) (lf 85770363109404) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 1035940071326974004) (lf 4228259887) (lf 4228259887)) (node (lf 1843401) (lf 138004279394312) (lf 1843401) (lf 1843401)) (node (lf 3244337) (lf 1044946176573243466) (lf 3244337) (lf 3244337))) (node (node (lf 12013756563) (lf 85770363551772) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 1026920777712959542) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 1130493677161185312) (lf 1876069) (lf 1876069)) (lf 3539321)) (node (node (lf 103914654638229) (lf 125357748158536) (lf 103914654638229) (lf 103914654638229)) (node (lf 5570601027) (lf 9150539929242110165056) (lf 5570601027) (lf 5570601027)) (node (lf 69826438324327) (lf 138002669437008) (lf 69826438324327) (lf 69826438324327)) (lf 109955995090955)) (node (node (lf 55528894275619) (lf 9150449846254446313516) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982156300426) (lf 1035940072937799756) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17248821441) (lf 8560081960708442816524) (lf 17248821441) (lf 17248821441)) (lf 7084369463003828371480)))) (node (node (node (node (lf 1138821) (lf 8265060162915189489688) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 8412724198492798189612) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 116556689129556) (lf 1695823) (lf 1695823)) (node (lf 3260681) (lf 1044925280483049494) (lf 3260681) (lf 3260681))) (node (node (lf 385035) (lf 1116978477548388380) (lf 385035) (lf 385035)) (node (lf 4362477615) (lf 900819985864540214) (lf 4362477615) (lf 4362477615)) (node (lf 52232909905995) (lf 1103512759985618956) (lf 52232909905995) (lf 52232909905995)) (lf 3375425)) (node (node (lf 954846693886673028) (lf 13690830900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956087) (lf 109959619084346) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108608643239) (lf 1130517866685792292) (lf 128108608643239) (lf 128108608643239)) (lf 11543085063)) (node (node (lf 1318945) (lf 125358956118106) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 8043735289215570313288) (lf 125907840344261) (lf 125907840344261)) (node (lf 811059) (lf 138002668699728) (lf 811059) (lf 811059)) (lf 119856096428122))) (node (node (node (lf 1409392645) (lf 10469457948) (lf 1409392645) (lf 1409392645)) (node (lf 95669055742090) (lf 1008906378532012084) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436448841) (lf 9150621013826612281444) (lf 5436448841) (lf 5436448841)) (node (lf 3211543) (lf 8781695102167609573408) (lf 3211543) (lf 3211543))) (node (node (lf 927837191354318986) (lf 8043699236229295472668) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959873587) (lf 864791192469504054) (lf 3959873587) (lf 3959873587)) (node (lf 630813) (lf 1103509461987557396) (lf 630813) (lf 630813)) (lf 3391829)) (node (node (lf 101165808427156) (lf 126456051843126) (lf 101165808427156) (lf 101165808427156)) (node (lf 1441187619047604256) (lf 119855223881786) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66527500738633) (lf 1130534359494672422) (lf 66527500738633) (lf 66527500738633)) (lf 868363)) (node (node (lf 123705863938201) (lf 16643981418) (lf 123705863938201) (lf 123705863938201)) (node (lf 126457663258818) (lf 1026930673317609544) (lf 126457663258818) (lf 126457663258818)) (node (lf 8523800679) (lf 104465953177608) (lf 8523800679) (lf 8523800679)) (lf 9150287705672744402968))) (node (node (node (lf 9740205138888510980100) (lf 8043555121041219354652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1116998268757737524) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 138000118136840) (lf 6107603027) (lf 6107603027)) (node (lf 3211559) (lf 855785096081817648) (lf 3211559) (lf 3211559))) (node (node (lf 14027071633) (lf 9150566931048665137180) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 8412670160794827784246) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589553824) (lf 138004682096662) (lf 140752589553824) (lf 140752589553824)) (lf 3309935)) (node (node (lf 1286173) (lf 112163071557696) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 7822338327135587500096) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676941) (lf 1130514568956166192) (lf 15906676941) (lf 15906676941)) (lf 123154631229492)) (node (node (lf 3422904355) (lf 864785690750566444) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 8412697194487219961932) (lf 1663051) (lf 1663051)) (node (lf 2105533) (lf 7010429357724455305228) (lf 2105533) (lf 2105533)) (lf 10201579544))) (node (node (node (lf 81000834017453136398098442) (lf 7527091322972686172188) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 1008922871206674484) (lf 7449468971) (lf 7449468971)) (node (lf 1646745) (lf 1130484879725854732) (lf 1646745) (lf 1646745)) (node (lf 3424565) (lf 1071984267011932264) (lf 3424565) (lf 3424565))) (node (node (lf 46732801122323) (lf 11543199788) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328261784) (lf 100064014712886) (lf 136352328261784) (lf 136352328261784)) (node (lf 1603338648727093284) (lf 138001058627616) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359103)) (node (node (lf 846764701413179532) (lf 13422805064) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624713411) (lf 981890278997311552) (lf 13624713411) (lf 13624713411)) (node (lf 16040902830) (lf 1130511271360757822) (lf 16040902830) (lf 16040902830)) (lf 123154631229498)) (node (node (lf 10773132750418740527108) (lf 9150485875051465343020) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436448843) (lf 8265123246295321624660) (lf 5436448843) (lf 5436448843)) (node (lf 3195139) (lf 936849886958714892) (lf 3195139) (lf 3195139)) (lf 864774695634288664))))) (node (node (node (node (node (lf 155653) (lf 1008889885857628184) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 9150503889449974857772) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323595) (lf 981901275455766612) (lf 130306155323595) (lf 130306155323595)) (node (lf 3293443) (lf 828750302298767380) (lf 3293443) (lf 3293443))) (node (node (lf 112710479093893) (lf 819740901202378780) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 1117012562409111604) (lf 11879702695) (lf 11879702695)) (node (lf 16711852185) (lf 1130494775330652172) (lf 16711852185) (lf 16711852185)) (lf 3424567)) (node (node (lf 83418980732527781374738436) (lf 119858310889516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1414164371814563866) (lf 981890277923356730) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 128108474179749) (lf 1103509462792863776) (lf 128108474179749) (lf 128108474179749)) (lf 10200743947)) (node (node (lf 6375612447) (lf 13691076684) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 1008911878103760960) (lf 1613893) (lf 1613893)) (node (lf 7449944145) (lf 1130531062570352702) (lf 7449944145) (lf 7449944145)) (lf 981896874993221639))) (node (node (node (lf 1335435) (lf 954846692342661144) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652258) (lf 1026915280154820652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449731147) (lf 9150593986731289870426) (lf 7449731147) (lf 7449731147)) (node (lf 3260685) (lf 130854232637462) (lf 3260685) (lf 3260685))) (node (node (lf 81605370723245044590002182) (lf 8265006121918684200988) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 1026920777309962294) (lf 106114751783085) (lf 106114751783085)) (node (lf 16779010202) (lf 1130494775867523092) (lf 16779010202) (lf 16779010202)) (lf 3547567)) (node (node (lf 10256524826167014998022) (lf 15435874356) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 96114251527134608588390430) (lf 112157300195386) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007335) (lf 1130496976098770982) (lf 15504007335) (lf 15504007335)) (lf 13422911560)) (node (node (lf 35736342700049) (lf 126458870415456) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907840311429) (lf 954873080621727816) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007219) (lf 138004682096734) (lf 2007219) (lf 2007219)) (lf 136348770959466))) (node (node (node (lf 11074117765) (lf 119857237147676) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 109955995090996) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858317001) (lf 1117019159479009382) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195163) (lf 1044936279626416164) (lf 3195163) (lf 3195163))) (node (node (lf 5435957261) (lf 9150503880653881835548) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856916) (lf 8412616117599299239990) (lf 169328347856916) (lf 169328347856916)) (node (lf 105785658228184424664121374) (lf 137999715434518) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277151)) (node (node (lf 85231410240267290920763402) (lf 13422362682) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421873) (lf 125351439925306) (lf 106115691421873) (lf 106115691421873)) (node (lf 136355080093924) (lf 1130511270018580522) (lf 136355080093924) (lf 136355080093924)) (lf 1032203)) (node (node (lf 7084274890716363292816) (lf 1008900880973856812) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 57729796874249) (lf 1035937873914544200) (lf 57729796874249) (lf 57729796874249)) (node (lf 25233924214) (lf 1044942872669356040) (lf 25233924214) (lf 25233924214)) (lf 10201022488))) (node (node (node (lf 352267) (lf 864776894657495068) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 1008916274136809524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531270608053633044) (lf 138001460477960) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195179) (lf 936853188446388286) (lf 3195179) (lf 3195179))) (node (node (lf 1812111379) (lf 9150593952646429409308) (lf 1812111379) (lf 1812111379)) (node (lf 104465954168998) (lf 8412697182392592056374) (lf 104465954168998) (lf 104465954168998)) (node (lf 7181492323) (lf 1130500273828397082) (lf 7181492323) (lf 7181492323)) (lf 3391859)) (node (node (lf 18143888187405) (lf 12885770304) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545776) (lf 9150503900445091135552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523735147) (lf 1103512762401538096) (lf 8523735147) (lf 8523735147)) (lf 1008906378532012043)) (node (node (lf 11476983971) (lf 1026915279751823404) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1008918473831350348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438225983) (lf 8559955859918876213260) (lf 69826438225983) (lf 69826438225983)) (lf 83566776451096)))) (node (node (node (node (lf 548871) (lf 7822284261949826400280) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 8486457131592242069548) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 1008922873220038740) (lf 114912724033677) (lf 114912724033677)) (node (lf 3449251) (lf 101165002637332) (lf 3449251) (lf 3449251))) (node (node (lf 7526974222789667537028) (lf 900805692213379100) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 123153758814260) (lf 12819226795) (lf 12819226795)) (node (lf 1117015867118911640) (lf 138001058463756) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3440955)) (node (node (lf 86321931657349) (lf 11543593004) (lf 86321931657349) (lf 86321931657349)) (node (lf 12684992669) (lf 105561572507706) (lf 12684992669) (lf 12684992669)) (node (lf 9003056068993060733092) (lf 1103478676735262756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 85765396856843)) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 7822338331533634011208) (lf 55531042054213) (lf 55531042054213)) (node (lf 202317522337872) (lf 1103512763743715396) (lf 202317522337872) (lf 202317522337872)) (lf 1008918476045942860))) (node (node (node (lf 1597603) (lf 1008889887871205400) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 1035922480751755308) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 1026943868799320160) (lf 16040730831) (lf 16040730831)) (node (lf 3244303) (lf 1044936278955327514) (lf 3244303) (lf 3244303))) (node (node (lf 1695889) (lf 7822320292945868685340) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 7379562420672666271798) (lf 97318457409680) (lf 97318457409680)) (node (lf 745549) (lf 134702523645972) (lf 745549) (lf 745549)) (lf 3244363)) (node (node (lf 18143619768341) (lf 12214288438) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565935550638) (lf 1008922871206674490) (lf 105565935550638) (lf 105565935550638)) (node (lf 7047274597) (lf 1130507971215212582) (lf 7047274597) (lf 7047274597)) (lf 14228217940)) (node (node (lf 87046201075363972919787536) (lf 126459138850916) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412634141899923931268) (lf 9150566955237920948296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 137455329886386) (lf 101165002031112) (lf 137455329886386) (lf 137455329886386)) (lf 702645108243398680))) (node (node (node (lf 13221798021) (lf 10469851164) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458380) (lf 125351036928052) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085524113) (lf 137998104625160) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326235) (lf 8560226090190170095654) (lf 3326235) (lf 3326235))) (node (node (lf 3288604689) (lf 8412670146501176623132) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 8043699250522946633782) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338081) (lf 16845832214) (lf 6510338081) (lf 6510338081)) (lf 3457381)) (node (node (lf 120407194837147) (lf 15033172026) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744825) (lf 8456585274) (lf 141300197744825) (lf 141300197744825)) (node (lf 136355080077512) (lf 1103509463463952426) (lf 136355080077512) (lf 136355080077512)) (lf 981879286095626284)) (node (node (lf 8265006124671624741008) (lf 7379517379178834346028) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15638012101) (lf 8043735291414593568844) (lf 15638012101) (lf 15638012101)) (node (lf 1153058410180968632) (lf 5682263784414951669772) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 116558433779736))) (node (node (node (lf 1400971) (lf 1008892084880834588) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 981896874993221684) (lf 1433647) (lf 1433647)) (node (lf 1745097) (lf 138002668584968) (lf 1745097) (lf 1745097)) (node (lf 3457325) (lf 936856486981271620) (lf 3457325) (lf 3457325))) (node (node (lf 5570256915) (lf 1026906485403975708) (lf 5570256915) (lf 5570256915)) (node (lf 136901614297241) (lf 1008906379203444790) (lf 136901614297241) (lf 136901614297241)) (node (lf 15504007363) (lf 1130517866014703642) (lf 15504007363) (lf 15504007363)) (lf 3424633)) (node (node (lf 88521223397517) (lf 116561655005256) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602263833815416992) (lf 8412670166292385923136) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449927759) (lf 134703329247300) (lf 7449927759) (lf 7449927759)) (lf 100064887128118)) (node (node (lf 15235113123) (lf 7822284272944942678060) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 9150611993433217990732) (lf 120410282221763) (lf 120410282221763)) (node (lf 1720444884026638398) (lf 828755799320117260) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1116976278525083672)))) (node (node (node (node (lf 548883) (lf 8265042148516679974936) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 8265123224305089069100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062963875027697804) (lf 1035944469642133588) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3178761) (lf 8560226080294565445652) (lf 3178761) (lf 3178761))) (node (node (lf 253969) (lf 1008892084880883740) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 126452293746740) (lf 16040583343) (lf 16040583343)) (node (lf 6107586635) (lf 1130517865075179532) (lf 6107586635) (lf 6107586635)) (lf 3277119)) (node (node (lf 702645114753925252) (lf 475188) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35738356244511) (lf 1008916274136809530) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029942616103) (lf 1130507971080994852) (lf 61029942616103) (lf 61029942616103)) (lf 981870490002604060)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 918844282260521032) (lf 117111747289283) (lf 117111747289283)) (node (lf 974947) (lf 1103509465611436106) (lf 974947) (lf 974947)) (lf 116556688949255))) (node (node (node (lf 1409359877) (lf 94568469331996) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 900819985864507444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 123153758896224) (lf 1712209) (lf 1712209)) (node (lf 3178773) (lf 1071957877122252832) (lf 3178773) (lf 3178773))) (node (node (lf 1433759) (lf 900805694495195164) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 8265006136212335362102) (lf 3691421747) (lf 3691421747)) (node (lf 794653) (lf 1103496267847827476) (lf 794653) (lf 794653)) (lf 3178833)) (node (node (lf 101715631349909) (lf 116560447045686) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015575691422) (lf 116556688949306) (lf 105015575691422) (lf 105015575691422)) (node (lf 66527500755017) (lf 137999850127398) (lf 66527500755017) (lf 66527500755017)) (lf 15301959780)) (node (node (lf 123705863954585) (lf 15435907174) (lf 123705863954585) (lf 123705863954585)) (node (lf 1892553) (lf 9150593976835685220424) (lf 1892553) (lf 1892553)) (node (lf 8523817079) (lf 792726996127137800) (lf 8523817079) (lf 8523817079)) (lf 8043483061248158040088))) (node (node (node (lf 40133852274697) (lf 7379472334386467536924) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511141) (lf 954868679756480564) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 137999446966280) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3277089) (lf 936849888971980842) (lf 3277089) (lf 3277089))) (node (node (lf 11879456909) (lf 8265123215508996046876) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 918834387998048310) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101206689) (lf 16845094934) (lf 15101206689) (lf 15101206689)) (lf 3441003)) (node (node (lf 981871590655615114) (lf 16643981370) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115557171377) (lf 8412616123096857378880) (lf 106115557171377) (lf 106115557171377)) (node (lf 1630363545429098538) (lf 1130507971886301232) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94567328989228)) (node (node (lf 2885984291) (lf 8412535047308448284716) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035269) (lf 9150539935839179931724) (lf 128107132035269) (lf 128107132035269)) (node (lf 2056381) (lf 6272559594774731063308) (lf 2056381) (lf 2056381)) (lf 126454038577176))) (node (node (node (lf 80999653353768227677749252) (lf 819740897981153308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1117004865827602484) (lf 7449485359) (lf 7449485359)) (node (lf 2040033) (lf 134706147213320) (lf 2040033) (lf 2040033)) (node (lf 3309873) (lf 1044949475108126800) (lf 3309873) (lf 3309873))) (node (node (lf 97866870849683) (lf 1116978477951549468) (lf 97866870849683) (lf 97866870849683)) (node (lf 1116998273120780440) (lf 9150611981338590085174) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1603338648727339076) (lf 1130494776672829472) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3187075)) (node (node (lf 846764701413228692) (lf 126457259802696) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5570650179) (lf 954868682575216704) (lf 5570650179) (lf 5570650179)) (node (lf 69826438324303) (lf 16845832286) (lf 69826438324303) (lf 69826438324303)) (lf 112155286781959)) (node (node (lf 29140078338053) (lf 7527172396562072010796) (lf 29140078338053) (lf 29140078338053)) (node (lf 981897982089117834) (lf 1117004865827848268) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303889002688) (lf 855785093665898508) (lf 141303889002688) (lf 141303889002688)) (lf 7379517368183718068248)))) (node (node (node (node (lf 1204357) (lf 8043735262827291246616) (lf 1204357) (lf 1204357)) (node (lf 100067236438178) (lf 1008900881645305900) (lf 100067236438178) (lf 100067236438178)) (node (lf 5436465227) (lf 1117009264277127252) (lf 5436465227) (lf 5436465227)) (node (lf 3293449) (lf 1044931877552914454) (lf 3293449) (lf 3293449))) (node (node (lf 253959) (lf 85770363158556) (lf 253959) (lf 253959)) (node (lf 4362477613) (lf 918834384642457654) (lf 4362477613) (lf 4362477613)) (node (lf 52232909905947) (lf 1130534357749841932) (lf 52232909905947) (lf 52232909905947)) (lf 3408193)) (node (node (lf 954848892909928580) (lf 14227767348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956063) (lf 954875276826345530) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040927463) (lf 137999715909668) (lf 16040927463) (lf 16040927463)) (lf 11543085067)) (node (node (lf 35736342749209) (lf 14630600794) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (node (lf 679987) (lf 1103509466014089296) (lf 679987) (lf 679987)) (lf 1117012563684425818))) (node (node (node (lf 2483134469) (lf 105563585773596) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 1026920777309929524) (lf 94569476931722) (lf 94569476931722)) (node (lf 6510223437) (lf 1035953267077333092) (lf 6510223437) (lf 6510223437)) (node (lf 3227927) (lf 828755800930730020) (lf 3227927) (lf 3227927))) (node (node (lf 1187857) (lf 8265060165114212745244) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 7527172402059630149686) (lf 12282388643) (lf 12282388643)) (node (lf 12839366270349736509468) (lf 1130531059751780372) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3539291)) (node (node (lf 1269787) (lf 12214681654) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 1026943867054456890) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032777) (lf 1103478677137915946) (lf 8121032777) (lf 8121032777)) (lf 1138794)) (node (node (lf 106113677893777) (lf 1032298) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 9150611991234194735176) (lf 1646665) (lf 1646665)) (node (lf 8523800631) (lf 107764488110088) (lf 8523800631) (lf 8523800631)) (lf 702645113209454616))) (node (node (node (lf 9740205143287027277830) (lf 774704904928591900) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915460010125) (lf 105561572507700) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470404363979179180050) (lf 134701985955848) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3227943) (lf 1044936280431722544) (lf 3227943) (lf 3227943))) (node (node (lf 14027202705) (lf 981870489130188828) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 954863183674900534) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 1130491477735243802) (lf 1859683) (lf 1859683)) (lf 3408241)) (node (node (lf 18143888236565) (lf 116561118134336) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 8043699256020504772672) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676909) (lf 1103496269726875696) (lf 15906676909) (lf 15906676909)) (lf 136347495333899)) (node (node (lf 11208532131) (lf 900814488306401324) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 8486484170782192386124) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007277) (lf 7231790286609372577804) (lf 2007277) (lf 2007277)) (lf 774702702281457688))) (node (node (node (lf 95118293082253) (lf 7822239228152575868956) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 1026937269984591924) (lf 4228243495) (lf 4228243495)) (node (lf 2039961) (lf 137998104707084) (lf 2039961) (lf 2039961)) (node (lf 3473717) (lf 1044949469739335760) (lf 3473717) (lf 3473717))) (node (node (lf 29139004497941) (lf 105564659515436) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115755) (lf 1116992771602710582) (lf 34638576115755) (lf 34638576115755)) (node (lf 128108474425541) (lf 1130507970812559392) (lf 128108474425541) (lf 128108474425541)) (lf 3383707)) (node (node (lf 1302559) (lf 116561923440716) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 981890280339488832) (lf 15235326147) (lf 15235326147)) (node (lf 131407076245678) (lf 1130514569895690302) (lf 131407076245678) (lf 131407076245678)) (lf 7114014731)) (node (node (lf 125905692565667) (lf 900814491930394668) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 8412697198885266473044) (lf 44535388921869) (lf 44535388921869)) (node (lf 3219847) (lf 1044936278015803404) (lf 3219847) (lf 3219847)) (lf 900803493190123544))))) (node (node (node (node (node (lf 286725) (lf 1026904284635545624) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 918828890439909420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 8412724220483030745172) (lf 114912724082829) (lf 114912724082829)) (node (lf 3318163) (lf 8560081965106489327636) (lf 3318163) (lf 3318163))) (node (node (lf 112711552835717) (lf 9150404801462079504412) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 119855223881780) (lf 12819243183) (lf 12819243183)) (node (lf 15101141145) (lf 1130496974353940492) (lf 15101141145) (lf 15101141145)) (lf 3522871)) (node (node (lf 86321931657363) (lf 123156845821996) (lf 86321931657363) (lf 86321931657363)) (node (lf 1414162721943142426) (lf 1008911876090232890) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 130307497435301) (lf 1130534359092019232) (lf 130307497435301) (lf 130307497435301)) (lf 10470121500)) (node (node (lf 2080595991) (lf 136353133035596) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 9150611986836148224064) (lf 55530236715075) (lf 55530236715075)) (node (lf 7449944113) (lf 1130534361105285182) (lf 7449944113) (lf 7449944113)) (lf 981896878281670732))) (node (node (node (lf 1597579) (lf 8265123213309972791320) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1008926171754922074) (lf 7449862223) (lf 7449862223)) (node (lf 3293453) (lf 1044942872669356054) (lf 3293453) (lf 3293453))) (node (node (lf 1187979) (lf 9150449837458353291292) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 100062672142390) (lf 106114751766673) (lf 106114751766673)) (node (lf 137453651968154) (lf 1130496974890811412) (lf 137453651968154) (lf 137453651968154)) (lf 3227973)) (node (node (lf 10256632915856673923078) (lf 868404) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691372719) (lf 1117004865827602490) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911015) (lf 1103478676869480486) (lf 16040911015) (lf 16040911015)) (lf 13690830855)) (node (node (lf 53330676293657) (lf 15033253984) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 8265123239698251857992) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056419) (lf 1103512766159634536) (lf 2056419) (lf 2056419)) (lf 136347898544139))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 116553870164020) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 126452293779558) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244315) (lf 8560226089090658467876) (lf 3244315) (lf 3244315))) (node (node (lf 2214731785) (lf 918820094346887196) (lf 2214731785) (lf 2214731785)) (node (lf 1387137825643986964) (lf 9150485880549023481910) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913288357382577569822) (lf 137999849668630) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 13690830906) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421857) (lf 1117018059967332410) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108541542600) (lf 1130514568553513002) (lf 128108541542600) (lf 128108541542600)) (lf 1138814)) (node (node (lf 8264866511433774596240) (lf 1035922479140732972) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12101532530700077006856) (lf 1117002666804592712) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 25233924200) (lf 1044949469739221000) (lf 25233924200) (lf 25233924200)) (lf 105563317338136))) (node (node (node (lf 614411) (lf 918820090991247388) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 1026930672914726964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295802005) (lf 138001863180296) (lf 14295802005) (lf 14295802005)) (node (lf 3260715) (lf 1044939579503476798) (lf 3260715) (lf 3260715))) (node (node (lf 5570207763) (lf 1008892086894460956) (lf 5570207763) (lf 5570207763)) (node (lf 104465887019174) (lf 981884781439172662) (lf 104465887019174) (lf 104465887019174)) (node (lf 15504023779) (lf 138001058578458) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 2214830101) (lf 136352327729216) (lf 2214830101) (lf 2214830101)) (node (lf 9445602264933595545760) (lf 918839885556187200) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449960527) (lf 1130534360165761072) (lf 7449960527) (lf 7449960527)) (lf 1008906381418037302)) (node (node (lf 12013854883) (lf 94565114003500) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 9150593979034708475980) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1720444884563640414) (lf 8781316788803793485836) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 954846689523826712)))) (node (node (node (node (lf 155659) (lf 8412580072309605793816) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 954857686116761644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323533) (lf 1026937270387376212) (lf 130306155323533) (lf 130306155323533)) (node (lf 3482023) (lf 1044936278552674324) (lf 3482023) (lf 3482023))) (node (node (lf 7527046280383705464964) (lf 918820090991296540) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 1117018059967332404) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 1130507969470382092) (lf 1794139) (lf 1794139)) (lf 3473723)) (node (node (lf 117108525703317) (lf 136350985551916) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564735) (lf 918844280247222330) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 1130500274499485732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 819740903416971292)) (node (node (lf 6375596055) (lf 125358553464916) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 8043699260418551283784) (lf 55531042086981) (lf 55531042086981)) (node (lf 202317522337840) (lf 1130534361507938372) (lf 202317522337840) (lf 202317522337840)) (lf 981901276328181844))) (node (node (node (lf 873787397950750852) (lf 1026904285038542872) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827831861283) (lf 1116987273641803820) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695947) (lf 1035951066711900256) (lf 1695947) (lf 1695947)) (node (lf 3260687) (lf 8560027928508030550048) (lf 3260687) (lf 3260687))) (node (node (lf 1302667) (lf 8043681221830785957916) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 7527136373262611120182) (lf 105564995960976) (lf 105564995960976)) (node (lf 745501) (lf 138001058529300) (lf 745501) (lf 745501)) (lf 3260747)) (node (node (lf 13745439023113) (lf 105565330604086) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565935550622) (lf 1026937269984591930) (lf 105565935550622) (lf 105565935550622)) (node (lf 66527500755045) (lf 1130514568285077542) (lf 66527500755045) (lf 66527500755045)) (lf 14630871130)) (node (node (lf 88521357631641) (lf 15301689444) (lf 88521357631641) (lf 88521357631641)) (node (lf 8412670170696942895236) (lf 981894678385999944) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040053) (lf 12348211208) (lf 2040053) (lf 2040053)) (lf 702645108646051864))) (node (node (node (lf 73735) (lf 136349911810076) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 126450682773556) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322191048) (lf 137998641561608) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3178785) (lf 828759099868315690) (lf 3178785) (lf 3178785))) (node (node (lf 5436088337) (lf 954848890023739420) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 8265060179407863906358) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 138001460477974) (lf 53332689952801) (lf 53332689952801)) (lf 3457383)) (node (node (lf 120407060603027) (lf 15301640250) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 136347898544186) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076801067) (lf 1130531061228175402) (lf 61030076801067) (lf 61030076801067)) (lf 1008900883859898412)) (node (node (lf 8265006124671490523280) (lf 7527091331768779194412) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1712329) (lf 8265096220299510841420) (lf 1712329) (lf 1712329)) (node (lf 2056411) (lf 5903624713299868942348) (lf 2056411) (lf 2056411)) (lf 119856968712216))) (node (node (node (lf 1663115) (lf 1026906483658752028) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 1008918473160097844) (lf 3288719403) (lf 3288719403)) (node (lf 2040021) (lf 16845094920) (lf 2040021) (lf 2040021)) (node (lf 3178801) (lf 1044942878038360132) (lf 3178801) (lf 3178801))) (node (node (lf 10403094675) (lf 1035913683316555804) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184537) (lf 9150593966940080570422) (lf 136902151184537) (lf 136902151184537)) (node (lf 15504007331) (lf 137999044821018) (lf 15504007331) (lf 15504007331)) (lf 3449251)) (node (node (lf 86322065875085) (lf 119860189937736) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 8486457142587358347328) (lf 1597507) (lf 1597507)) (node (lf 8523735119) (lf 138002266783818) (lf 8523735119) (lf 8523735119)) (lf 100064014286859)) (node (node (lf 8338730055520019054755) (lf 8043645201829859950636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 1026932873683042380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249018081) (lf 8560054939110678544396) (lf 17249018081) (lf 17249018081)) (lf 83571339853848)))) (node (node (node (node (lf 548899) (lf 8412616101106624823320) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 8412697176895033917484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 1035944470984310868) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3211529) (lf 101165807435798) (lf 3211529) (lf 3211529))) (node (node (lf 385041) (lf 1026906483658801180) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 136347898544180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586587) (lf 137998105296908) (lf 6107586587) (lf 6107586587)) (lf 3309887)) (node (node (lf 7822122132367603810436) (lf 12885426228) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 69823350956091) (lf 1026930672914726970) (lf 69823350956091) (lf 69823350956091)) (node (lf 108203214782563847118798886) (lf 1130514568150859812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 85771235967004)) (node (node (lf 12819095707) (lf 14228111444) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 9150503904843137646664) (lf 125907840311491) (lf 125907840311491)) (node (lf 974931) (lf 1130531063375659082) (lf 974931) (lf 974931)) (lf 116557561708628))) (node (node (node (lf 2483101701) (lf 10469408796) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 918834384642424884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465225) (lf 1117015861346893920) (lf 5436465225) (lf 5436465225)) (node (lf 3227925) (lf 8560172043696106668064) (lf 3227925) (lf 3227925))) (node (node (lf 1695903) (lf 900805695837372444) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 864791191127326774) (lf 3959857203) (lf 3959857203)) (node (lf 696397) (lf 1130517865612050452) (lf 696397) (lf 696397)) (lf 3342673)) (node (node (lf 12416393365) (lf 123157516910646) (lf 12416393365) (lf 12416393365)) (node (lf 1581121) (lf 1008926169741606970) (lf 1581121) (lf 1581121)) (node (lf 8121032805) (lf 1103509463195516966) (lf 8121032805) (lf 8121032805)) (lf 15436177510)) (node (node (lf 88521223381137) (lf 136354877866086) (lf 88521223381137) (lf 88521223381137)) (node (lf 1892547) (lf 1008916276150272072) (lf 1892547) (lf 1892547)) (node (lf 8121147495) (lf 101166881308680) (lf 8121147495) (lf 8121147495)) (lf 8264843990133075312664))) (node (node (node (lf 9739988966106397196292) (lf 7527046286976412385308) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 1008911876090232884) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 137999715434504) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178789) (lf 1044936280029069354) (lf 3178789) (lf 3178789))) (node (node (lf 14026940557) (lf 8412697168098940895260) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 8043735279319965663286) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17248821409) (lf 134705744510998) (lf 17248821409) (lf 17248821409)) (lf 3457387)) (node (node (lf 981870491076804746) (lf 1032250) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115557171361) (lf 9150485886046581620800) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630363545428901930) (lf 1103489672657010736) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1116987274916986924)) (node (node (lf 3422855203) (lf 819749697295401004) (lf 3422855203) (lf 3422855203)) (node (lf 15638012101) (lf 954875279644983372) (lf 15638012101) (lf 15638012101)) (node (lf 2105589) (lf 6493920523659648335884) (lf 2105589) (lf 2105589)) (lf 10201415704))) (node (node (node (lf 81000833945388945089052676) (lf 7084369465202851627036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 112158642372660) (lf 3154468903) (lf 3154468903)) (node (lf 1843353) (lf 138004682096648) (lf 1843353) (lf 1843353)) (node (lf 3375413) (lf 1071971072872398928) (lf 3375413) (lf 3375413))) (node (node (lf 1220629) (lf 11543150636) (lf 1220629) (lf 1220629)) (node (lf 136351858475160) (lf 1026920779055136822) (lf 136351858475160) (lf 136351858475160)) (node (lf 1603338648727339044) (lf 1130496975696117792) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3219847)) (node (node (lf 846764701413228684) (lf 13422641224) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 6644392003) (lf 8265123235300205346880) (lf 6644392003) (lf 6644392003)) (node (lf 110621361574202983892762670) (lf 134705745166440) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 112159514787898)) (node (node (lf 55528894341157) (lf 8412616112101741101100) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 112158642618444) (lf 1679437) (lf 1679437)) (node (lf 3162371) (lf 882806691430170636) (lf 3162371) (lf 3162371)) (lf 8412535036313332006936)))) (node (node (node (node (lf 1335429) (lf 8265096191712208519192) (lf 1335429) (lf 1335429)) (node (lf 126455515504802) (lf 9150593961442522431532) (lf 126455515504802) (lf 126455515504802)) (node (lf 6376005711) (lf 8412724223781565628506) (lf 6376005711) (lf 6376005711)) (node (lf 3178765) (lf 104465953177622) (lf 3178765) (lf 3178765))) (node (node (lf 385055) (lf 7527136358968959959068) (lf 385055) (lf 385055)) (node (lf 3288702993) (lf 954863182198292534) (lf 3288702993) (lf 3288702993)) (node (lf 52232909840411) (lf 137998641578004) (lf 52232909840411) (lf 52232909840411)) (lf 3440961)) (node (node (lf 954848893111279748) (lf 14630469684) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 69823216705591) (lf 981896874993221690) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777063) (lf 1103509463061299236) (lf 131407277777063) (lf 131407277777063)) (lf 11543863340)) (node (node (lf 35736342732825) (lf 136354072559706) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907571875973) (lf 8412670170690432434248) (lf 125907571875973) (lf 125907571875973)) (node (lf 1666396739890462770) (lf 1103512764549021776) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 119856096591962))) (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (node (lf 95668988559498) (lf 1116992771199516724) (lf 95668988559498) (lf 95668988559498)) (node (lf 6510223433) (lf 1117018059967381604) (lf 6510223433) (lf 6510223433)) (node (lf 3277079) (lf 8560054952304818077732) (lf 3277079) (lf 3277079))) (node (node (lf 1140957193) (lf 8412634117704157593628) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 7822320307239519846454) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 1130534358286712852) (lf 69825498701915) (lf 69825498701915)) (lf 3342685)) (node (node (lf 32437539397651) (lf 136351656640566) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926223028256) (lf 123152416636986) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608659657) (lf 1130500274902138922) (lf 128108608659657) (lf 128108608659657)) (lf 16643981323)) (node (node (lf 123705863938193) (lf 16644030584) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729796874309) (lf 1026930674659786824) (lf 57729796874309) (lf 57729796874309)) (node (lf 2039929) (lf 114361557975048) (lf 2039929) (lf 2039929)) (lf 94568200896536))) (node (node (node (lf 1138699) (lf 9150359765465805717532) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 918844280247222324) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 138000520839176) (lf 1744981) (lf 1744981)) (node (lf 3260711) (lf 8560226095687728234544) (lf 3260711) (lf 3260711))) (node (node (lf 936845490254913676) (lf 8412724189696705167388) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 855785096552530086) (lf 9150539923744552026166) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6913040483) (lf 1130493676758532122) (lf 6913040483) (lf 6913040483)) (lf 3457393)) (node (node (lf 18143888236557) (lf 119859653066816) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 8265060184905422045248) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906480301) (lf 1130517867491098672) (lf 15906480301) (lf 15906480301)) (lf 864791188308672523)) (node (node (lf 11476967587) (lf 918828887084318764) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 981896876067078220) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007229) (lf 7453151215494289850380) (lf 2007229) (lf 2007229)) (lf 774702702684110872))) (node (node (node (lf 112710479126669) (lf 8043600157037493141532) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 1117009263874179124) (lf 7449468967) (lf 7449468967)) (node (lf 15101239497) (lf 1130488178260787212) (lf 15101239497) (lf 15101239497)) (node (lf 3522869) (lf 8781695128555888640080) (lf 3522869) (lf 3522869))) (node (node (lf 46731190542357) (lf 109962706092076) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 900825483422728250) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474425509) (lf 1130514567882424352) (lf 128108474425509) (lf 128108474425509)) (lf 3408255)) (node (node (lf 2214846491) (lf 119860458373196) (lf 2214846491) (lf 2214846491)) (node (lf 1663171) (lf 8412724209487914467392) (lf 1663171) (lf 1663171)) (node (lf 16040706222) (lf 1130517868430622782) (lf 16040706222) (lf 16040706222)) (lf 9329000506)) (node (node (lf 125905692565637) (lf 8043699245025388494892) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 8486484175180238897236) (lf 42336231399437) (lf 42336231399437)) (node (lf 3252619) (lf 8560226075896518934540) (lf 3252619) (lf 3252619)) (lf 918817891968040984))))) (node (node (node (node (node (lf 548869) (lf 83569997725720) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 8043735273822407524396) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 1008922871877861460) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326211) (lf 855785094202769428) (lf 3326211) (lf 3326211))) (node (node (lf 112711552966797) (lf 819740902544556060) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 1026943867054456884) (lf 16040468655) (lf 16040468655)) (node (lf 16711950489) (lf 1103478675124649996) (lf 16711950489) (lf 16711950489)) (lf 3359035)) (node (node (lf 117108257235091) (lf 125355869110316) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559213) (lf 105560230330426) (lf 12953559213) (lf 12953559213)) (node (lf 9003074085041039229124) (lf 1130494776941264932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 774704907143184412)) (node (node (lf 4228112411) (lf 13691240524) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 105561572851776) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449747505) (lf 1103496271069052996) (lf 7449747505) (lf 7449747505)) (lf 1008918473160097799))) (node (node (node (lf 1335443) (lf 8412724187497681911832) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 1026915281496997932) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448523) (lf 119855224012890) (lf 14027448523) (lf 14027448523)) (node (lf 3162383) (lf 1071984262045827094) (lf 3162383) (lf 3162383))) (node (node (lf 1302673) (lf 864776898818342940) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 1116992771199549494) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 794715) (lf 1103478675661520916) (lf 794715) (lf 794715)) (lf 3408201)) (node (node (lf 10256632915856606773254) (lf 16643981364) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 112158642372666) (lf 106115691372703) (lf 106115691372703)) (node (lf 1071984270166999206) (lf 1130500274633703462) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 13690830859)) (node (node (lf 87045020344130017658339344) (lf 136354475212896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172896167502018) (lf 8412697192288196706376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2056371) (lf 1130534363923857512) (lf 2056371) (lf 2056371)) (lf 136348771008632))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 119852807700532) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 1117019159881777254) (lf 123709085556937) (lf 123709085556937)) (node (lf 3277083) (lf 8781695104366632828964) (lf 3277083) (lf 3277083))) (node (node (lf 3288473609) (lf 8043735265026314502172) (lf 3288473609) (lf 3288473609)) (node (lf 169328347742228) (lf 900819989488533558) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843297) (lf 138000118136854) (lf 1843297) (lf 1843297)) (lf 3391845)) (node (node (lf 85232590957989897477251082) (lf 14227767354) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 125352782102586) (lf 106115691389105) (lf 106115691389105)) (node (lf 1117020816129425608) (lf 1130517867088445482) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 819749699509993516)) (node (node (lf 8265006124671624773784) (lf 1116987273641361452) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14027399365) (lf 109959619362888) (lf 14027399365) (lf 14027399365)) (node (lf 17249018041) (lf 1071984262045827080) (lf 17249018041) (lf 17249018041)) (lf 109961363914776))) (node (node (node (lf 1155211) (lf 954848888547082268) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 1117002666804314164) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134154714382484) (lf 138002265882632) (lf 134154714382484) (lf 134154714382484)) (node (lf 3309867) (lf 1071961177267748926) (lf 3309867) (lf 3309867))) (node (node (lf 1812127763) (lf 1026906484061798428) (lf 1812127763) (lf 1812127763)) (node (lf 106115288719513) (lf 981884782781349942) (lf 106115288719513) (lf 106115288719513)) (node (lf 15369789635) (lf 1130507970409906202) (lf 15369789635) (lf 15369789635)) (lf 3375481)) (node (node (lf 1946329101) (lf 12885934144) (lf 1946329101) (lf 1946329101)) (node (lf 9445602264933595480224) (lf 8043735284817523802176) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449960495) (lf 134702926594110) (lf 7449960495) (lf 7449960495)) (lf 100062672109575)) (node (node (lf 15235080355) (lf 1116987273641410604) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1008918475173527628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1720444884563640382) (lf 828752500785184780) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 981868287690702872)))) (node (node (node (node (lf 286731) (lf 864774699795087384) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 9150539918246993887276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062963875027697860) (lf 9150611997831264501844) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3547567) (lf 1071957876316946452) (lf 3547567) (lf 3547567))) (node (node (lf 7527046286980976582794) (lf 954848888547131420) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 125352782102580) (lf 12819226791) (lf 12819226791)) (node (lf 6376087627) (lf 1130514566540247052) (lf 6376087627) (lf 6376087627)) (lf 3522875)) (node (node (lf 117108257235077) (lf 11543756844) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244535) (lf 954873077803057210) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003074085041038983332) (lf 134702523777060) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 85771235573788)) (node (node (lf 6375858207) (lf 126458065109076) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 8265060189303468556360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 202317522141232) (lf 1130517869235929162) (lf 202317522141232) (lf 202317522141232)) (lf 1008922874092453972))) (node (node (node (lf 1089541) (lf 1026904286380720152) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 94566456573996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1035951068054077536) (lf 16040714443) (lf 16040714443)) (node (lf 3293455) (lf 855785095008075808) (lf 3293455) (lf 3293455))) (node (node (lf 1433739) (lf 8265042150715703230492) (lf 1433739) (lf 1433739)) (node (lf 105564995944592) (lf 7822284278442500816950) (lf 105564995944592) (lf 105564995944592)) (node (lf 794709) (lf 1130507970007253012) (lf 794709) (lf 794709)) (lf 3293515)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935485086) (lf 116555346772026) (lf 105565935485086) (lf 105565935485086)) (node (lf 8121032807) (lf 1103496269055787046) (lf 8121032807) (lf 8121032807)) (lf 15033524320)) (node (node (lf 106113677910173) (lf 136354743648356) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172895966150788) (lf 8412724213885960978504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007269) (lf 101165807435784) (lf 2007269) (lf 2007269)) (lf 7084252369413516525592))) (node (node (node (lf 188423) (lf 10470015004) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 136347495383092) (lf 97318390292621) (lf 97318390292621)) (node (lf 8265082710607389065360) (lf 16844505096) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211553) (lf 8560081977201117233194) (lf 3211553) (lf 3211553))) (node (node (lf 5436219409) (lf 9150539909450900865052) (lf 5436219409) (lf 5436219409)) (node (lf 65424633159703) (lf 918834386655871030) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223393) (lf 138002265882646) (lf 6510223393) (lf 6510223393)) (lf 3359083)) (node (node (lf 120407194820755) (lf 15435874362) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197744817) (lf 7527172407557188288576) (lf 141300197744817) (lf 141300197744817)) (node (lf 61030076604459) (lf 1130534359763107882) (lf 61030076604459) (lf 61030076604459)) (lf 1026915279751708679)) (node (node (lf 1335331) (lf 7822239236948668891180) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 8486457149184428113996) (lf 15638077641) (lf 15638077641)) (node (lf 2105595) (lf 6051198665889813790732) (lf 2105595) (lf 2105595)) (lf 123155503644696))) (node (node (node (lf 1155085) (lf 1116978477548339228) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 1026932871938015284) (lf 3288719399) (lf 3288719399)) (node (lf 1745049) (lf 134705744510984) (lf 1745049) (lf 1745049)) (node (lf 3211569) (lf 936859785516154954) (lf 3211569) (lf 3211569))) (node (node (lf 12013707411) (lf 1035913684658733084) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897432) (lf 1008906380545622070) (lf 105565532897432) (lf 105565532897432)) (node (lf 1035953273856082082) (lf 1130534358689366042) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473785)) (node (node (lf 88521223348365) (lf 123158724870216) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 954868681233039424) (lf 5033730115) (lf 5033730115)) (node (lf 8523735087) (lf 134704134553680) (lf 8523735087) (lf 8523735087)) (lf 105557411708939)) (node (node (lf 1351717) (lf 8265006130714777223212) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1035940071595622476) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17249018049) (lf 828759097855049740) (lf 17249018049) (lf 17249018049)) (lf 819738698957897752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900803496814116888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 981879283881033772) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027648652) (lf 1117009263874359380) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3227913) (lf 1044923081459761174) (lf 3227913) (lf 3227913))) (node (node (lf 647185) (lf 85769020981276) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 864791188308705334) (lf 1450033) (lf 1450033)) (node (lf 6107521051) (lf 1103509461450686476) (lf 6107521051) (lf 6107521051)) (lf 3350935)) (node (node (lf 954848893111279762) (lf 13422362676) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 35738356211759) (lf 1117002666804314170) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638257891) (lf 1103496268921569316) (lf 15638257891) (lf 15638257891)) (lf 85771236130844)) (node (node (lf 104464343359642) (lf 123159932829786) (lf 104464343359642) (lf 104464343359642)) (node (lf 125908377182403) (lf 918844283602698312) (lf 125908377182403) (lf 125908377182403)) (node (lf 974899) (lf 1130534361910591562) (lf 974899) (lf 974899)) (lf 1008926172627337306))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 954863182198259764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 1035953265735155812) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162391) (lf 8560226086891635212320) (lf 3162391) (lf 3162391))) (node (node (lf 1695919) (lf 7822338307344378200092) (lf 1695919) (lf 1695919)) (node (lf 3557187603) (lf 9150449851752004452406) (lf 3557187603) (lf 3557187603)) (node (lf 696349) (lf 137998642167828) (lf 696349) (lf 696349)) (lf 3277139)) (node (node (lf 12416458905) (lf 125356540198966) (lf 12416458905) (lf 12416458905)) (node (lf 35738356162593) (lf 119853881704506) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047258185) (lf 1103512761730449446) (lf 7047258185) (lf 7047258185)) (lf 868359)) (node (node (lf 106113677893785) (lf 15436071014) (lf 106113677893785) (lf 106113677893785)) (node (lf 1892559) (lf 8486529204579442917448) (lf 1892559) (lf 1892559)) (node (lf 8121147447) (lf 1044931877552914440) (lf 8121147447) (lf 8121147447)) (lf 8412417942723020161048))) (node (node (node (lf 79791760533807327459983364) (lf 7822194192156302082076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511117) (lf 1026926274868150324) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229187940496) (lf 137999849668616) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162407) (lf 8781505956480817807402) (lf 3162407) (lf 3162407))) (node (node (lf 11879587985) (lf 981870487788011548) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091763) (lf 8265096208204882935862) (lf 105015777091763) (lf 105015777091763)) (node (lf 141302345375905) (lf 138004279394326) (lf 141302345375905) (lf 141302345375905)) (lf 3285391)) (node (node (lf 981871590588432522) (lf 109964048269376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557105825) (lf 900825487046672448) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630361895557480490) (lf 1130511270421233712) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 119856096297012)) (node (node (lf 2886000675) (lf 819749698637578284) (lf 2886000675) (lf 2886000675)) (node (lf 15638077641) (lf 8265123241897275113548) (lf 15638077641) (lf 15638077641)) (node (lf 2105581) (lf 828743704692031500) (lf 2105581) (lf 2105581)) (lf 136349643374616))) (node (node (node (lf 81000834017446539126980612) (lf 7379517370382741323804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 981901273039798324) (lf 4228243499) (lf 4228243499)) (node (lf 2040009) (lf 1103463281961631756) (lf 2040009) (lf 2040009)) (node (lf 3391797) (lf 127555697705054) (lf 3391797) (lf 3391797))) (node (node (lf 29139004465171) (lf 100067101294636) (lf 29139004465171) (lf 29139004465171)) (node (lf 1116998273120780440) (lf 1035927978309894198) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1603336999258325028) (lf 1130500274231050272) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3416479)) (node (node (lf 846763051944411276) (lf 136352864600136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1614019) (lf 8412697187890150195264) (lf 1614019) (lf 1614019)) (node (lf 16040902862) (lf 138004682702958) (lf 16040902862) (lf 16040902862)) (lf 119856096297018)) (node (node (lf 55528894275589) (lf 900814490588217388) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921925) (lf 1117004866230616140) (lf 44535388921925) (lf 44535388921925)) (node (lf 3187075) (lf 909828289194442764) (lf 3187075) (lf 3187075)) (lf 819738703521300504)))) (node (node (node (node (lf 1597573) (lf 8412670144302153367576) (lf 1597573) (lf 1597573)) (node (lf 126456052375714) (lf 1008900882987483180) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449747535) (lf 8486511200076538052698) (lf 7449747535) (lf 7449747535)) (node (lf 3195149) (lf 114361557975062) (lf 3195149) (lf 3195149))) (node (node (lf 647199) (lf 7822284264148849655836) (lf 647199) (lf 647199)) (node (lf 4362477585) (lf 981884780365168694) (lf 4362477585) (lf 4362477585)) (node (lf 12765570287405265141786) (lf 1130488178797658132) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3473729)) (node (node (lf 30238650343447) (lf 15033172020) (lf 30238650343447) (lf 30238650343447)) (node (lf 96111964126363120197550110) (lf 1008918473160097850) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15638257831) (lf 1103512761596231716) (lf 15638257831) (lf 15638257831)) (lf 12214255627)) (node (node (lf 53328528777241) (lf 14630764634) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 954873079279550536) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056437) (lf 1130534362313244752) (lf 2056437) (lf 2056437)) (lf 1117015862219309152))) (node (node (node (lf 4630814725) (lf 112160655638556) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 100064014286900) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 125352782151780) (lf 5436416017) (lf 5436416017)) (node (lf 3293463) (lf 828759099465662500) (lf 3293463) (lf 3293463))) (node (node (lf 2214731789) (lf 8486421093999130017820) (lf 2214731789) (lf 2214731789)) (node (lf 100067571941522) (lf 8043681236124437119030) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825364451407) (lf 137999044263958) (lf 69825364451407) (lf 69825364451407)) (lf 3211615)) (node (node (lf 50031738724379) (lf 12214845494) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926222913568) (lf 1117015860944044090) (lf 175926222913568) (lf 175926222913568)) (node (lf 136904835899593) (lf 138001058709546) (lf 136904835899593) (lf 136904835899593)) (lf 16644137080)) (node (node (lf 123708011454621) (lf 819749693805723692) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120437257) (lf 1035937872572366920) (lf 44535120437257) (lf 44535120437257)) (node (lf 206716307161192) (lf 127555697704968) (lf 206716307161192) (lf 206716307161192)) (lf 10200973336))) (node (node (node (lf 106507) (lf 819740897712701468) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 954873077803057204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933445) (lf 16443179016) (lf 5704933445) (lf 5704933445)) (node (lf 3309863) (lf 8781695110963702595632) (lf 3309863) (lf 3309863))) (node (node (lf 1204243) (lf 8486511165991677591580) (lf 1204243) (lf 1204243)) (node (lf 104465954169010) (lf 954863185017077814) (lf 104465954169010) (lf 104465954169010)) (node (lf 7181475939) (lf 1130494776270176282) (lf 7181475939) (lf 7181475939)) (lf 3482023)) (node (node (lf 2214830107) (lf 123158187999296) (lf 2214830107) (lf 2214830107)) (node (lf 141300197630113) (lf 8486421113790339317824) (lf 141300197630113) (lf 141300197630113)) (node (lf 1957999) (lf 138000521216048) (lf 1957999) (lf 1957999)) (lf 981884783653765174)) (node (node (lf 12013838499) (lf 954857684640153644) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 981896877409255500) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941693) (lf 7674512144379207122956) (lf 1941693) (lf 1941693)) (lf 8412490000317058220056))) (node (node (node (lf 112711552868493) (lf 8264961085922410414108) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 116556688949300) (lf 7449600047) (lf 7449600047)) (node (lf 15101239449) (lf 1130491476795719692) (lf 15101239449) (lf 15101239449)) (lf 3359031)) (node (node (lf 46732801155093) (lf 112161729380396) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371814629418) (lf 918839882200645690) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 130307497681093) (lf 1130517866417356832) (lf 130307497681093) (lf 130307497681093)) (lf 3441023)) (node (node (lf 2214846487) (lf 123158993305676) (lf 2214846487) (lf 2214846487)) (node (lf 1859779) (lf 1008911876761583680) (lf 1859779) (lf 1859779)) (node (lf 131407076245678) (lf 138001460740158) (lf 131407076245678) (lf 131407076245678)) (lf 136347495383051)) (node (node (lf 94569074278532) (lf 8265060173910305767468) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 981901274113589332) (lf 44535388872717) (lf 44535388872717)) (node (lf 3260675) (lf 8781695091172493295628) (lf 3260675) (lf 3260675)) (lf 954846689523875864))))))
set_option maxRecDepth 524288 in
private def p30989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cbc7938d05017e0a1402f85d31e66353c3008f37032a368c66c8cef02ea057431c812f18e918e6073804f1dca3be479180a304ea34e410d82c9024218dc31c85f70bf6193432181a9028a050c25e822b11e13cde1168f2f050a3cda300c22d1e5e0a143008f379dea0cba300cc9b045a3cbc7938d05004e3c54677815d1e66353c2e985d104ce076c69c827500a200ac05f8ef900be173405a83f31b4633646cb8ee501ce12743004f358dea190a799cc9b045a3cbc7938d05017e3be4142805f047e1734126823d1a42009c015803b1e2a33bc0ae80730c3a17dc3208f33065e02d41f98da319b2365c073849d02893cce1168ef51e5d3cc609481a69e5f174c2e88f2d84ca09a4035828b1e511ab611685d30ba2029405380a9065e0a9435682651e5709a4794c1dd04791ab611680a701520cbc1528d65066a3b8405580a5047e174c2e785cd00fe035406883f11b3e34141b58c751b2e3be416d804d00ca34e41378eee8c03051405186430dea18a2005c1450c86191c2fd86010c521ab4051800b07c13c9e0c98285069a0cba116c22d1aed3c9632681a89e47039c0278f189e430cbc05c83350832069c0518ef10c993c7e2e68f0980d2054a116cf091e1a08b46b28347065e029c1534f0d83260d24197422d840e353c11682411a42090c64d804300ce09b478485cd1a0a3be463a8f1102b202240538ee102a60b2416d8cef19b234e407381d71e193c4602680cb1df209b40318f11032a368c66c8cef1dca04bc78ec0e71e37028c78cc62b0bfa3c5e31d81229e2309b40318333065e0b6c19a8cd91a7204bc0eb8f109e2b06543424f09845a081c6a78063015202bc135828f050a34e46b281d70482090c6908c9b008602240ac8f0906560cd41a48d0518ea3c4e788812f19b13c460658ef900a2069c32686510bee17f431386570c2e028c107805b00aa144421a80371b3e3a7c6c64f09815202bc1038d4f045a0a146b282411a42090c64d804301120a3c69c81d704d602cc1648f0919b13c3e028820d0cae17dc30980c71df23c34097800300a93c2602181ff004e1a14677818501ce3c240b78d0518ea3c36028812f02420834785c63d0dae1972784ccef01ce06140288cbd18ea04b401980c71e0f048402a8f058c6e3c0e37986129e030fd41f04eff9a0a3bf61a48d769deb0d1c6bb420780d6081a776c40507e11c6638c8a2181be039c5104719809e0cac19782c904d60a3c0938d390c7e075c106859f8c0a197a116c5cd120608b40ca8da319de0cb624e8a24845b242c47c871d040e353c115822d0b3e0cb426f87190e361734481890f1dea0c34776832b065e0b2414782851a723594106865b0bfa18ac77e80a3018e31d277ecee507ba17ac2a886fd0da31bdc3684eed9aee0cd448588f90e3a081c6a7822b0e321c6c77a8349068e34147768d649df7197c05186050c5d081e14582388403080400e82069df305fc66c409b813a026c77bc1d704193bd66d1818d19b13bce15080a30cda3bc637986269ddf173406782a10cda17dc31380a308362892776c0cb1dd70a8433685f70c4e028c774cee51b453b9e02080889dcb17342108a259d6a365a2cfc59f14493b8e36e8d209dc3029c05483328dbb076c10d459f8dba3b8419585d10b9e16942cf85090a0e369c2e5804b068e07fc6b281db0a4e162474f8d9e9dc331d451285d10b9e16942cf8ee10a12141c2e5804b05d633640ff80270f7a04b465e846502313b8651286dd8b9235da306c60d0db92896512890d0a520c3422c890e9d7b0dac1974e8f9d1616fa512c90d1b4e167c2e885a50a0e0f2475e4a23803e00ac0ff4a218d0a33ba50ac433081d1a162e6861180d2055a22cc5b31d1d0cb61868a2708b20cb451285b30bce1be430886e70d0a282616d8d768d0b289c2d985a50b8214a4293852f14410cb6239832c88b30cb422c847314490cb62e68a15144e286425e8da286570cb4059832a88b3173450a89d3144e0c342dd85e70df21844342828f0dce169422c8a210a4e14a42e04685866606546d1849119dd1166513830d13a616ec2f386fd0c121b8c4f182b90b9a285451184e30b3a11642348a088c1f183c3424ec79d8e1a1a76fc1e503ce16aa76bcecd1dae1be203ec07d082d3b762d985e89d873b0c3434edb8dd23b6637b86768c171bac305869d06753b5e30886e70b853b5607a82c29da716cc2e14ed19d5200b2767c6110d313b362dd85e89d97069419e4ec98c221a6419e467f8df619fa33cc679067a182c34e4ec78df619d2762c2b305853b0e37d86e69d83182c34182d29d7f1bb433c4457804e00a4277444d889a02ac22b4ebd8a7623f275dc01b00520ea211bc28b046d3ae607781129d6f0df41f64eb580da10b41be83f29d67195c379866c9d630c1c2f04eaf8dae18f2756c42d0a2f0ee428b85aa9d5702c40164ea983be07842d54ea78266044a0e6c1370915071e0e680a7038d3a9606b8ea386b20ab21f6c06d085a0fb226bc4d70bc13a86633849d18d93a7603683791d393a7e21483c706ee0ee274ec401084e0fb274dc30b0bc13a6618485e09d2f170427a8e958dd21b1e37b86c69d2715742f04e918a4a3a02747c5c11d1b179c745c6e71d131bec37c4e878b6e170a742c29b0b213a0e15c830f05fd3a060f18289044539fe21c843d17c9) (ReplayFast.packedGroup 6 0x173421186099d6a35622fdc06304860304004422d845a3cbc103813d0bf6182469f4f398c76048277fc4251a911d4e06f80e71e2a3382304c13d045a17ec14785d30b9e018c304875306d60cac19782c902f6065479c4ebd9d6a33a23a9c609027a08b42fd8f2f051e064c197833305921d4c6454d5180aa000c09047539996090c13c80631aa20614073804f0182090c13c80630ea63af405c84190ce53af606c85871ae11d4e03687530a9e35b26a8c33519ca1a1478f801b004e05640ff8d11018200ec03982a10c3e19be37a866e8c1304f411685fb1aa118060368427017117ee7978207051e174c2e682db1e1a0cac199821b066a02b405a817b032a00ac0e781db02ea0fcc30085fb19ee338c6448d0d1a7a357c6ac815d093a091442c45fb809e3af430485fb0482090c6404609809e182275ec5d302ea17346428d0919c233d46a28d49048e057424e88588c0302b41038601198d08b6147822d03b63bfc147813d0ba6173c75e817b032a064c1b5832b05923d127abcf4f01453c3e78780a29eab1b9431d4f4580ce3bd47a28d509ea7258c2b189669ea3158c3ec4f4f8c763d36372862a9e8b3d2479ccccb18c2013c13980c719f2339479c812f01ce3c3e3168eaf02413af61478ebd045a019c77a813d0ba6173c19780b9066a0dac79b8f0f047e3d12339c0a30c5617f431d81268c0b18143394f4b9e9633b40c68cbe9e9706140c48cd28cc3153c4cd400984e617341508ef30cda002402785f7198e198475a82310a9e333a7a4c06100c633827a3c0cf018e31aa787c1db008607fa116c28f00ce3bd409e85d30b9e08b41978333066a0b6c75e836b01723cdc7878f459a7e332c6a88ce504f206140308419009e3bcc0638c609e87338c0c28cc89e8333840c28cc69e1f35447878d109e7f019c0b78ee69e1f090469f4efd8de618da116c22d051e019c77a813d02f606540c98efd00c609e47878d0d198633746788d1b0196109478e812f18a93c3e09e828f00ce3bd41168efd04f2018c0c9817b1e1e33dc6648d5f084a3cf462e4f1d809e3c7279ec04f006a03140978ef180aa028c77886129e1f04f414780671dea08b477e81d3032606540bd80b50ba6174413082411dfe3c3a79ccccb1ae6013c21280a29e1f019c2e68587199635c402785fb1dda35b2781c28f1dff0b6c10d4efd851e086c16d8d3e9df31b5c32345fb84f2018c2e684230a9e285c11886630bf618a405180cb19b612746804601804e3c5401585cd016a0fcc6648cc3197e333c66982410a9e127450b422d8ba6174414780671dea098409e822d05b6085c3008ef90e9234fa75ec5d30b9e029c0688ebc9df326cc777c56913751d2611489550ae2253a300c90b121e15c4484422d804e3c54015801d0ba6174414780671dea098410485cd061a0cac7708333066a023404480b502f6064c1fa815907e608b46648cc71982334c6618cbf199e09cc03180cb084a127412087491de508b62e985d104c2013c11686090a9e180449d460984f2018c6ac8d1519fa364412080cb084a3bca300c5cd0a9e242c4a8899b13760ae42dd82d10d0218243448301093a346c1208d5e845b33d469e8ce11a923514065827300c2039c212849d001504f62e985d1045a1804033813d0e320a3c77782611deb078c11e4eef8e323acc6bb4ee9866a069a759c34705b60caa38cc13d1a4234e40e88051045a08fc2e985d10e32024c04e817b1df234147938d6504c20a2c199832f14430b2419a8f3294133acc15047199a721c646b28a21045a18041278d4f04ea018c0288da31dca028c31585fd0cb63bdc1648a0894431c646b28f271a0a031463a4a099dea0caa38cc13d1a4234e40e8860100ce08b411f85d30ba20a5c130828b047a009c78a8cef00c23ba435680cb1a0a3c346bb46ad84de01440518ef30c560cd42fe832b0cb618e6164820c827b1804116823f04a209546a78d6500c609b409e817b0326368c66c8d051dca013c06580a30c5617f432d8a091a723bcc77b85f5866a0b24195413d8c0208b412a8d6504a2353c1368063047e18e40ac8f1f19de04f4147832f066a3364027818518ea031c775413d8c72056478f8cef0c0208b41288d4f1aee04f4682834919b2061438c413d8c0208b412a8d6518ea031c1288d4f1a72075c028863902b23c7c67780430d5a019c045826d00c608fc77c8f0f06560cd41508eef0cda367c2fb840b080a17d43308d8d1b2e08bc01b836f027a005a32bcf030cad282614781db1412086a31cceff0252180431c8d051e6e33bc77e82c918ea013479c85f70c6e33645108f3b830a048279cceff02523bf4300822d04aa359463a80c7009a18e468282511a9e09b411f85a70c2619b402a82a100660cd465e832f02660a3c1704eff9dfa0b24300822d04aa359463a80c7009a18e468282511a9e09b43568eff065e070c147816f1a7232f477b80330cae17dc3098055025a336277fc6391dfd3cde0b58f1e9dfb18e46828efd065518e631c8c749e2717dc31b81228c73180411682511a9e18e41478d3903ae09546b2826d00c63c3c19583351e253c3e300822d04aa35941288d4f03ae09b41648f0f19b13cce1508eb304193c4637986568c730664300822d04aa35941288d4f0ba6173c197836b1e2231d2300c601015a3cda300cc9b045a)) (q (ReplayFast.packedGroup 6 0x4b462942eb85d63fb2176c6b91de90bae175807905da17a60988c4e85db32fc7d18c9c85d717344cd82ed05d61f540d285e913491ae637e86f70d123f122f4c469095226422cac6f70d710bae03c82ed066a0cac1648951137605fc2e6899b0e72169c640832f04d60a3c17082eb0d7626e449286870d1e16cc15a86fb0d4619d434c870105860cec2f480e101961652640c5cd133626ec0ca8c8119d90bb603c896305da3fa47f6c7d51dea1bf47f5c6f70d121aea7f4c12b19ca3e8c6564ef58b9a266c4dd847b13723b74640c4bd08ea269239bc12b05850bb64a886bb0d0e0bb437d89b90cea32043ea89250256127e15a82c285db3bd4492407992a2174c2e78cfb199a01e414b849f12c60d9439b82ed124a26e477a8fe7856a0c0277ac9bb12a21694343868b0d1e1bec37686a30dce1a0c38085eb12760ae42dd82d104123f042f385290a26157c29389b28e6f1f540978c628bd70ba476989b8893f25447ee8fc480f333ec2e985cf06ce354c4b1829b1aa6032c6738ccd02fe17344cd89bb0e72174c2e8890b093e3504132826d1f9632bc07086bb0d1e01e435187010bd51aee7e289508bd7179c2f585bb0b2b12fc339449f92a226ec39d85a7044a0c0c34786a30e0201e46c285e7051a16ec77a82e5127501e634786a30e021aec2e6899b137601e421284230bd2165424f407984e6242c2e6899b0e721cdc05186270de6187425684ab1096260c03c808719193f8611e8d409fb70cd47f08fdb16953f960288ef7041a3d946704fe3868e33927f0cfe1061e0c745c34fe195f20c5455a4fdf86023f7619d8ecf9d9e1a1a7edc31915493f6628885769faf0ad41604fd59af6108c6c24fd180d23f427e9c19506653f4611d8239004e02cc3424fcf83223cda7e5c0690b9a3f2a7e6c0690b9a00c40198c8d195e3f2e076816d02a93f2615c831d06013cfe0688f3e9f8f04bc0968ca11e6e31e27e2c301056a24927e1c2930df310ac2be46ad8df61be476e409b81361ab27e0c2b506021a1c37d86e70b813efe670854f19d13a867508c509f7b10ec1ed8d8e81373ef42d382930666026c17082930a4a15e27dec29301360a5c05a81930b0214947b04fbb885602e27dcc26d04de348a7dbc2930e360cca786c4211f2d026e04d82971ebe3edc2e68903121e0a4c78685cf016a10ac19984d905b6241425e8d329f6f026c14b8f5f1f4b0a4c2be4fa381da3c527c2c1db03fd3b9e05380ad1dcd320617682eb0655026e356829301361c6e05a857c81371ab41498f0d1f16026c1378051065e0cd438d8ef3141310642be409b8d5a0a4c786826f040e05ec049870306660cbc16483351412026a3a9ccfd02fe333a0becf85197e05f4660470399ea05fc66346ad921e3e9409e45fd9f46320464245f78ea604f47af85f70bfa108c7cc45fd827a3d7c3a985f7019617f462c80630e9117f6035828b047208f411f8027039e3c54356806118a117de06585f700d60a2c11e802700563c542fe8fb500c21c0c0978cbe8bfb173420c8423084a0fcc6c845f78bfa17dc2118f8d199e04bc3ec85730fa93e9e2e68eef9d6a35122fec0630e0604bc66345f78196014413980a30c4e18ac2fb85fd0c26196c3a48cc7025e01543ec87d5000a15c4107474980a209cc051862b0bfa196c0eb8f630d5a14443a48eee8ea73d7c09e85cd0ea63e2c7d38eb519f93e9e028827300ca108c051862b0bfa196c7d38cf51f6b01ac1458239047a08fc0e786ac9f4f0144139854f1dde3d8a3a9c2730b9a064c7868349015202bc05b828b0656070c1648fb30ea63cbc0438f3707e23ed47d380c718b2314475086609f6b3d246748ccf18ce039c06386729f67108c7d8c4251f5f3e346c847538b9a3ad41a4832b05923c34145805104e61d4c6338d45018e018c0518f4d1ded3d06372865a8ea70d2419582c91e1a0a2c0c9805104e63ebc79b87530a9e3d047d34f8781ce19ca7a0c5cd018e3144750899a8ea7331c3a98f871e813ebe032805104e63ea4051862b0bfa18ec32d8faf198e1d4c7a081691f593ebe02882731ded3eb66638ca518b23eae09681209f53031c0608c4a9f4f3d2402880a30c5617f432d8ef7198e1d4c7a08d449f4b158c4854fa3848e090c6844fa18dca185a7ccc5cd1d6a319a7c1c0511f053d7e116805d1f4233147cc818d1a65017602e806100c6337c69181951ebd3e860638c569f3308b46628f91009e04f47cc8273014618ac2fe863b1f4233cc1a4832b059219ca7d0cfa1025e315a7d0cf911f3f013c0914f9d8a9e34b27cdc12f034d3e662e684231f2f3ad46964673809e19ca7c8c0df01ce3e427cac6fb0d0d3e4e06c84d303953e4678a8cde9f1f02d41994f8d8b9a3ad27c5c0cb018e314a7c4cedb0b813d060328f410ce53e1e10380c718b13e160bf818519b532061208c809f0700cc02a4f818cee0b027bfc5a703263c3417083329efb1bd430f4f7b85923bda7bcc5690ac2309a7bbc0d51eeb010c0444f7380c601440eb8f6304623dc632c8f6f8dea198a7a6cf4d0cb53db60df836a9ed701447b14f698c4e1bcc30e48ef8ac623ba515c56314553bb62138eec9ecf18ac0514f65839e08f27b1c1d7041d3bb603385cd1dd93d862e985cf0b4e0b841b5832a9ebf1a141458f5d804e08f27adc28b04793d6679b8cf69e8b) (ReplayFast.packedGroup 6 0x2b402685cd1ff23f3c6958cf3025e3c3483090651a463f4411e823f004e00ac0aa83f302b234b403283170dea187c0398c83205a349c19b82711de50c5e314864f01460c5c0d35065813204ec03c80b501663e34696854f20c715f469c5061806200cc6418fcb1945417e02680370782015a786c5cd1e193fe605a80b31ff24176212857d1dc9416e13f8d4ea087153c64e4ff9859202cc8218ff90dba41662e68eb51a29342681190471a113fe68218ff8a0af3ad46bd4ff9a0460b247b28191032a05ec05a80b3015a173410d802b07e633f46bd8d4500c63fe2821d02305923d9409d8079032206540bd80652086153c6a08cf504fe411c79e8d08a08f02cc36e50438592410c82385251dc70b240598ee2a08f02d405982230b02076c690504380ca408c7b28191032a05ec05a80b3200a36146828d4f1ff309dc79e4f65813204ec03c8cc52046331c7c68ccf0a9e3364764c0b5016640123aec17b014e02cc2f18323066a0ab228ec0b5016614742c04099832206540bd80b3009a02647fc8cc1199a334c062827b20821d7482380a30c561b9432d80b3015a3bdc1068f65198d1d760ca8ff9199a09ec0c88cc1018a02642d3820905ca04ec03c804d0ba6173c1b38cc9066e1d747644ff98322410c7fc9007818a3e2c67b4ff9813206440bd804d1ff209ec7838fff025e32846808fcb18fe017c82a865f0d8a401a82ac0b3015a3bdc1068f6519e93c1e0268d510d8a197c1068011000a3c1a821c099032205ec05980ad009a3fe413d9055208634040978d510d8a197c77b820d1eca35226a8c04d0c3618fc6a850559ff209ec04c819102f602cc02680c5017a31fc7e5902d194233d409680e11dee3c2c09050439ff209ec04c817b016a02cc02690430dae18b432e820d0426003c28880a30b02414e2128ee4a0873fe404c81950b4e0824172904f208624fa7a6cf4d0425410e0c880b50166410a7fcc099032a06440bd804d1f9a33ec062812f1ff20152828c5cd15ce0c5454f504f8c7a05ec826c04d025e0492825c0a3064618b4824c6d70d25410e2f18c9d8afa34123b7c17b015a01342e6812f0242069c06f9042813302643b74781814e02cc156476f827601e40c88195009a174c2e78cc1199a031413d8c9d06ce40ec19b8ec90ede0c743c04ec9832233040ca8ccd066e334c820817b01663bcc11f8fd1198e08a47648b0a993b334c8208195199a09ec0c88cc1018a04ec03c817b016a02cc056804d0b9a411c05186270de618748248c7b0062412c7ff8c9d01da05540ac807500e60fd411f83f11fa2333c663854f1901412e8248c7b0062334c8208195199a09ec0c88cc1018a05ec02680b3208e3bc2824ccd320820654666827b03223304062817b009a02cc82380a30c4e1bcc3098fcb193a00cc0988054a08f018c02f8cc7208b40b463d50418b9a108475a8cce813306440ca80b3015a01342e682cd1f9a33ec062812f00aa184c30a86f30dea189c31b861f2082026413782751aa635047e8902d047a08fc646802700e6410e0ac8154a08306540c88cfb025e05ec0269041195e03840915041832a064467d80c51afe05ec0268fcb191a017c051903f884240f67c68d7aa077354c1668cc89dd305ec05380b30ba617441338cf11dd20a9a81cc2851fa540de7aa86448ccf1b143334d0d9a1a34f4794c06b1e5140d681a8ceea0430774810503585fa353a352c6e50d4940ce101903183ba0992817c2811a4540b6033824f047140ae143857ca0533da40515027808609440ee81fe9f9f031405e8cf31f9e320a812c0e11989408e0358feca04301ac126823a9fff04b47ff4f0383b63c0a7c2c0471f09407e0968caca03b3e84310501b81ce048280cc195202f0a14197501580c608ba7c0c6f71f01404e34280ed02f1404603485d30b9a006c023804302aa055c0c88178a01f0c5419d500d850208f2805c33f0d42171435186f0a013169c09c8fa305bd401e31780a308423e3467e50058a4a1602801c6fd0d131bdc3445001809a03140bf81a702423d543284fc78dae19920a9c5d300d217340a9868501da05e40378fc7193a3ffe0988cc09ffb029c1564ffb81ae0ab27fcc6130de618dc0924ff78cce189636286249fbf0ad418a8fde9feb019c06982551ee93fce7938ce29fe306dc0b94fef8d761a727f6c1e3051208f27f5c6f10dd53fa6141821a9f8b15f46774ef5850e1be2764c0b519a6178c640c57d19b11ce614186dc8e6f0d1c19546eb8b661702343c1931e4e3c5479b802700363cbc0ff46779d921a1a03cc07912a219dc4b189bb062a066419e8feb0d3519de03c86770dd6339c1a48ce48dd701e42e6899b0e761baa33bc07912a217344cd89bb0e76169c186831d12760b7c17483591372249433b86eb8322054c0df84a713491aee37686ea8cef254415a89bb0b66174c2e88ce30b861ba437b86770d120b0418281ef04820894130890a8d7318bc05145eb88da0be22f4cf271e5d01e64a889bb0ba6173c03c830d062a0c744b1893b06ca0ba417389b9124a16cc15a86b90bd60bb42f487d48bd70b9c3ea89250bd63b6c39b46b992a226ec03c831d1276174c2e7830d062a258c1b28925056a0ba44dc85b305ce330435c82ed85860bae33e86a30de2170a03cc95100f20bac66d8fa31982328417686b98faa))) (q (q (ReplayFast.packedGroup 6 0x12740a28159059e0db4003833987720eec02c42cf814e02b4026801707c200bc01883f501163232165ccfb1ada35a416782cb1eca039c19a804d06e6083c32f86c51f1a35ec210849d06710dce05a80b30a2216046c285131b0604dc2e482f2867301840bd804d0c5e180c32480a3028a031c0ac8fcd0672005c34d837306ea1b8e37b86e30b3935b67b280e702f601346b68ee9993e08326b6c0b50166355e13e857d1b0934a6108805d016a02cc7bf832b0592185c13e8c9c993f197c362863f024d322e6bf8f7f1a012ac610885a7061a0b341728ab08c4b018413d80b3015a013417e813f1a9208f411c902d039e08fc64a820d017a00c403986250cbd2ac649f8737862a24aa30bc0e702f60134093863d0dae197482a44bf89a60f3422a42a781ce01840bd8aa9097e12f43398aa1036611c43f780531531084602e8099016617342d38cdf19e63dfc1728d2b1a660844153856b8b9a414418783191671084605980b50422418a18bc5cd15622dec18e8b02842301746798d3301663dfc695809919be17342f182111a460bf459c82a7893a3e5a108c05d19e634cc0598f7f1a56178c13f8f0d0132337c030817b016a02b402685cd047a08e4015823f07e634b424e8b7b1a520d6469380c71de501761538f5704220c5c02e82c90e6e34a202ec317054e3d5c1088d331e1a3e4402e809919be04bc062817b016a02cc026901b200218f40ae86d7190618b481680a31a4609e483143179eae0a9c1088199016a02cc6938f610afa3d7a108c12f018a013410886510dca185c31d8055025e05ec02680030245084618b812f018a05ec02681ab034e056410886370c7a1bcc36b86130cda18b432e8055005e00040028031006e15ac6af84cd191515ae0bd80b5014e02cc056826f0542028c107823f0ad602242be8c9a9917029c0568c891aae3ba46ae421182f6031409781a702b235b42e7821105920cac2e98199062e0dac04c804d1916337409180df01c2327c0238135022535b618b812f018a026405980ad009a3d1430986170de61b9431b86711916338c13782a1047e090411c8ce0991705ec0738122862f0844164812f018a02640bd804d0e6e33946b980e7062e34447898f44862f02646728061025e03140bd804d204234fc7918275014610847c68d6c842302640bd8ca1062e338c672834704210c5e0bd8ca1025e0314026806101ce406c80086370c7a05640ae86f30dae0844309862d0cba3d1418b834719153d160268f449917322c7fa8d109f9f02d4059857c99e33e8433842a7866a33c41534f139e26184a7e6c0a7015a00bc0188037191a3ba46bc4f65816602b40e781d71fc13d5e0cc8099032d3ba6205808a99e3066404c82c90656065a02dc04d00b50a9e19a812f018a02640bd804d054e084466f8061203618dc31e86f30dae184c3168cf101463ba46838f45806a0152774c0c5014e02b40268055005e00c46418ff50112349c1288fb899e33c346994211813205ec05380b3194208441568ce2842305ec6508211025e0314026901b0c6e1bcc3098781191200c402a4ca1825e03141378f068edf353c8108d20862f05ec05a80b31a1a075c13a80a3042a3d1428885811ac90a9e15385d3033202640ba8211809a04bc0bd8317203618dc37986130c7a1b5c32e812f018a05ec05a80b3009a3c1c02a826f04ea09f400280351a1a084481685110b02353a18bc12f018a02640bd80b31e0e09bc13a8ce3205a3382153c09902b204bc0bd804d0b9a337c03080e7203618ec3728645028a3e5c24e8d32813305ec05a80b3015a17340ca819101323d9418b82a71f9e34ac679906120ca348c7e8823d047e009c015815507e6056469680650ede0cdc693904f205a1b5c641862300e51dbe09790611f9e069c8008653204a1b5c65186231f9601cc64142a7816a02cc81182a7194241743b74ca18b9a018c0328eee8edf408c0c8819502f601346508d4119ea0314678876f014533c681180b5016609fc8028d4e8edf3d940c8902319ea04bc3b74ca19eca06440ca817b015a01342e690071dd23ffc0978cfb20d6328413b803101da028c0aa862702b21bcc30e8073047e09148088cf09dd3401c18b8f65032a05ec0268ee900063f3409082771ead3ba680383171eca06540bd80b3015a01342e68ee902aa009c06f81210c7a1b5c31680a304ee09e410e85251b09401e05e90429dd306447749007032a3ba4837817b009a1dbc051506f84ee09b46a94ee9832a05ec05a80b3009a3ba4821876f014641b613b8279200a36123b7c3171eca05ec026876f0c5541ae63f8fcb1941410e09d8079032202d405980c5019233fc63f8eed208633f2774c159204604ec03c819102f6013403780bd20d608fc11382450146189c379864d1dd240460ed901103fd41ae05e83171eca05ec02680730c421dbe372863b02490a9e81183171eca06440ca817b014e02cc056804d0b9a35fc6808d49018a04bc031827720d6028c313862b0de61b9430e864d0c761dbc0908335066e037c00180e11abe055465b82a702b23f2c11f8073192941ae2e69066862f3d9404c8191032a05ec2e682c9062e34cc6bf8d01204635240318277208e346c79e9067a0ce41a675a8d90a0cf02d40598423200a368a7fcc54f1b210c5e7b28099032206540bd80b50166) (ReplayFast.packedGroup 6 0x1748118f4902f602d4059804d0b9a08cc0c98cfb1616335c68482fd014618a437a86431d6a050c669849d199d2c2e83690231a82401419645f5865a3202119c09900ba408c7a4817b009a335c68481971a1a04f413c80a30c4e18ac37986e50c9a18ec1198b0b19a617d46804b0b80ba408c66b8099032e343409e82791a123d240bd85cd093a3ad467e8ccf025e3c72119c09900ba408c7a48d0902f6013466b81971a1a04f413c80a30c521bd433185cd02b204fc119813f02b2026402e90231e920024684817b009a335c0cb8d0d027a09e405186290dea198c2e6849d1d6a33f40ad815d1962323c7fa8b0b1dcd3436764805c9a1302d405985cd0afa414c83342339a023ad40ad815d1b2232dc64a854f1dce08fc1194a258b9a289267dc5cd1afe3ad424e8d7a99af3e9c24e8d48993b153c6bd4c8b81ce331a640cd4104f236122fac12f034e17d480d4b879572332a5bdc5e309892c2e11f809900ba408c7a4822f0466074c690854f20b12c1e09681229573013409781228d27029c05982aa8c4b0174811809907cf01e47df8cee87bf153c1f3432d84ee416a191c2c90435002602e80b5016600241918d53200a08b2191c05d2046002469e809919c60bf405a80b30b9a3ad46ac90051aca153c5c3432184ee0bf4009801502920f7c11a4009816a02cc2be809900ba408c7a4817b009a08b430b8ab9065a0174811822d0c2e189404c85d30b9e32047d9800919b633d41b382fd16162c1c2a78cd68013017411690230c2e0cb464080991e9205ec02680a30c4e18b437986d70cda1a4c00485e319da352417e831f0592411c5bd8d1a8013026402e90231e9208b430b817b009a028c31686d70d260cb41908009198e0bf465f4009813201748118f49045a185c0bd804d014618b436b8693065a0c8c16483210c4e1bcc33686131902174c2e880091a12411c01a8261054201542fe812d1e7e3292004c09900ba408c7a4817b05fa01e411480089903026402e90231e9205ec0268d4f206a368c77280a30c4e18b437986d70cda1a4c18f8ee316f70904150432d80ba408c116861701323d240bd804d0b9a2dec6408cef206a33646d180e71dca028c31486f50c860cb40a44c81809a026402e822d2046185c5bd85cd1902322c2a78fb119ae327475e4cd78bc63eba64ec2fd0b9a2ce404c805d20463d240bd804d014618a437a8643193a050e07384ad028532767c68cce99173d240bd85cd19c23bfc0518d490c5a1b5c36182cb1ddd32067a4817b00f23f6c1648c811dfe3e1c6634c8185fa25425c3c497166d2dee8118f4902f62ae66738d851a8235fc81f8ccd0146039c31486f50c861aa481e854f093a0514558c4b907c9189602e9023016a02cc05685d30b9a173c2e881990afa08b41b38ab10c4a0cdc6c28d410b0a360c55c802b03b60fcc1308d7b0a9e242a55cc05d01661a4628f821c8c4b017405a80b30afa08b42e785d303320d9c55890230c2e02642e88b7b157233bc6a7862504c2076c02e9023013240d4677817b0166013410d82c9063e3364348812f01ce1b9479c4ab9813201748118f4902f6013455c4b7b813201748118f4902f601346c28ab99de615942b68b86956302d4059857d05362ac47a98d8495630a6c4a0829b016a02cc2be809900ba408c7a99034952f04bc80049d9825e406a317c6270145189619b82fd13b1185e83782711a8117ee2e684211d790dd617e8b3486e70dcc13e827f1a550dce69c827b1b090ce619b8b7a859f184c19c42cb8bc61274262415f8b9a057c67d42118a9e2cda0afccfd05fa153c24e8b3680bb017404c817b016602b40268cbf198a334c03082112082057c663823d00563f3c66c827d05960a9c06380bd208a3322165c0b50a22144c66b83d107710a9e77d820e82bf017405a80b319020174662827519a6410404c8cbf00c205ec059804d0b9a3e34667849d0a9e309c2f18ccd1efe330406280a30c521bd432186a907ce004c0af8144842302cc05681cf03ae08f4663405d8b4e084416582cf061a0b9402e82cd06ea039c13d830d013205ec0268197054e0dcc0e88ee8854f0c3404c81971ae6357c1ac83170c4a2a5a02ec05d04220b2c16782cd0b4e0c341728375009a031c7e782a71b46018413d85fb1a920bf449545fb82f602d405980ad0b9a08f411c802b047e0fcc77984231b210a9e026827b059a031c7e7837500c202640bd80b3015a185c15385fb0bc6109482545fb9dd640d411f823886eb09ec04c817b016a02cc0568ced1fca196c37286910646178c7e2437381660a9c17e8d0d06e60d6418b8ab9027e12f443a81b115650dce69f90211a210a9e2e682a7153d0b3e04c82cf19ce017467d82110166322c1658d6d1ad20dcc04c837519cd17e62a78d4086eb173475a8d7b093a25721b9c09919ce01840bd80a7016602b402681af06b240ec063826f1f9e36142128ef3047e08e46a085fb048232347ba8d12859f02cc02e8c8b042202647bf8cdb1a52026466d806102f602d40598cf9068e33dc0638c9d19ee10947da874919e90b2e02e809901662ac41658ce71efe336a165c0b300ba2ac46458335042202d42d38d2905ca355c7b280e700c205ec05a804d0b9a0b2c6be80c9083a028c31386290c561bcc37a86e50c2617e432186a90cb6083c2888eb51af6)) (q (ReplayFast.packedGroup 6 0x184004804d0b9a0624318902b06e6327405186290dea190c3548eb51af617e405c82811a82153c1ef83e5002612e40a245f98b9a01ac2fc87988c63026403881f9885235f2038c0710b9a07e48298da3084641a20fcc419205501c604c8d0d001217340fc902b00e234cc6988d390bc6036c59c879d01720bf48174071830e0184026809903f240ac1b980a30c5a1b5c3618d0d0b9a3ad4038876f05fa2cdc3188b388edf00243b78d779b32352406d8cf28edf061c32acd0d16f501c60c38061009a028c31486f50d52198c3218d0d0b9a367c3b78a2501b60bf40eb832107c21ddc0a3822f07ea01c40ac823f011e326a0fcc18701323434030804d0b9a02c405b843106e6028c31386f30c3a184c32a84291b32367c2f18b3905fa351c6c29021047a08e40188d19003a009c0e7823f1e8a07e4039812901f605640898cb49a871bd43544cf380d60a0405c42cf80da0fc204ccd0d00c201342e68f49192a0b3c6bf8d2b03123ad46bd902b06e6327405186270c521bcc37a86130d523d7c1b680151e260eec04c4c958b9a107420d9068859f061c7a48d0d00c2002402685cd20560dcc051862d0dae1b0c1678d331a72178c59c879d09860bf42668d2319e60a0406b80b8859f173475a8061030e013405186290dea1aa468682cf192a35dc17e8b391a86061c0308d0d0c521bd43218c809aef18b436b86c30c521bd435481871a1a01847a9876e992b0eec0308187009a0db400a809981320ee2167c5cd1d6a18a437a86a90c86189c3798613030e3434030804d1f0e0b3c17e8b39028e05240ac800300ae04a464a8d4387be3d5a64ac00906ea3c8c6bb42cf8b9a3ad431686d70d8618a437a86a9030e3434030876f192a178c2618bad1a860a04167843b07c1350e7d383e107920fdc6a14f878c4e1bcc3098f129e47035c7914f7581a602e27b2c04d0146189c379861300b200141534f6181ae07127a4cd0d00c201342e680b1016e10647a48d7f03123ad42188d7b06e6327405186270c521bcc37a861d0d523d7c0038f611a820fe62a783f907c93d866888239191a08fc1fd80769ebf0f7c1f08d4107f634446464f578bc636427a9c4330b9a174464a85e3098610dc1f08bdf1f4e34442094c959b2235241f08d1107f632527a4c04d1a1a10c420c8061030e0dcc0518d8d0c5a1b5c3618f49030e10646898b7b19a5363631486f50cc6190c0c38061144a1dbc1908d8c9e93061c20c8f399a662dec69c4d8d8c521bd43548643030e106405580b11a1a0184512876f07c20bf41fa83f707f6051c6c68c9b02b201140454f2386b2070a78bc5e3133d3c4e026800700b10dd621985cf09b234342e68da31a0a1dbc26683749dff32346888d409df73e9464e417d827605f2777c5cd1dd701b41f94ee999fa2a5c6674ee784e609f46934ee596462c9c2b88b209dc70b342a78aa49d930a0c05c4d85992634446a34d839a9e344464d4cfb80da17341f9837907e217441418cf719f602e26b9c2830af935b602680989a27061c0308d129aaf02ac05b82aa8edf18ac372865b1a9e01ac7f68d39061a0dcc026876f03a208341668cd89a530a442be4d1b859a3c1a68ac27104f6349a689c0e7059a19ca686c5cd1d6a3432688c2812059343624884971b2133de0368cf69a130de467dc0d3082d33de21380db0171327609e8d84991700c403b4645818a031c3228cfc991302ac15642cf809a01ac7f6823d1a5a00ac0e781dd04fa345405180350c4e0a9c3798511059d2e1e0268b8698ff031c05e8c8880a7014c0514b879fb20a9a360c4310af919167938d588287174c2e8806b047208f405c81dd02851896120809a898b14442188580897f10bc2be414381aa09a204cc511054d0176146857c80a718ac7d08058801302cc05a8099001202f4064805318fa33ac776857d0c49014e05a80b30b9a050c0c98f8d170e15f426280531afe36446d182fd0421014e2628b871f1a050c0c985cd097e2cdc59c80530bc63272029c4bf02f6026402e90231e922e1c0a18193098a02cc05a8009019215f464086450dca18ec66c80e71b3e01342e68123079a014c58844bf8286064c05a80090192131417e84bf1af9131605980b500ba0024064857d2046353c0a181931a8235242f18cc701ce351c5c3809702f601342e684c5079a1b045d686e500a63c5a5c3c143016a00240648f8d170e12fc6c74b878286127400480c91b322ac605a84bf814e12fa0afc4d308a9050e00480c7018a017467b81431d6633e20a1c009018a02f463f80c919fe3bb402e902319ea3f3c682815f1a01002602e80b5016617340048eb5200a1892004c09900ba408c7a4817b016a02cc02681430012064c5858d09014618a431686f50dae190c33186a90d8640145588145170e322a558c5cd1d6a0b2c640819701ce052417e8d7b0a9e2ac2640ccd919023612165cd411f4e35241658d4e9903039c17e8148970f05140a380e705fa33320cbcccd199e0c841ef400980ba408c0cb8fcf016602d4585813d04f200247598d3e832f3f3c02e80091a1202640cb8eb3027a026402e90231e9205ec02680a30c521bd435481430b9a320475a8b870026039c1ef8cce970f33e404c805d20463d240bd804d014618ac372863b170d320602e90231a7d18c62f18ff8846718c405141438132) (ReplayFast.packedGroup 6 0x1bd432186630d52022410881471afa327475a8d7b0bf2153c1ef83e5002600541fa81450462056411f8243191a035404741478c2e3d2403085cd05fa1ddc0a48147052a004407180e702b208bc11f824304823e340cb8cbd193634840238572852b173459c8b370ac6367a108c0891e920184026837500e207e48118617014618b436b86c3059502261908f4900c201341ba807103f2408c30b80a30c521bd43318643052a02241088d7c81130a441908d0d00c2173417e87770292051c00880e302b208bc11f824304821be465a8c931a3234a402380ab01110a568118d47042310ac69441f986423d246868061009a17341fc8373014618a431586f50dca190c354865b03f208446be8d2b193a3ad46bd8f6307be14441b78e9f1af1084668683730b9a0bf459b8f8d04223e7469c42119e92018468682fd0b9a2ce40268f630ad232020fcc3211e92018402683f906e6028c31686d70d8618a437a86a90c4e1bcc30980711a1a00242e682111afa07e46958d411d6a050c6bd80a9052a3a7c6bc803706de01641f083bb07ea113c26384c11afd0a5605186290dea1aa42d285110a4e0a9c1e7871884233d24030804d07f20dcc051862d0dae1b0c6868f3906423d24030804d07f20dcc1ba8d0d0b9a19b410886091ef22892108c3f906ea0c840388d0d0012174c2e685cf052a353c75982110bc61e7405c80d906ce0ce467a466d8b9a351c6cf8f790c1301ac05186270de619b431882a70592073c2b5823b047e0a822b9c0d501110fe67a4807100c210c41fc906f0ae618244ec8d2a8c13018402680a30c521bd4331864308620dd468685cd05fa1ddc0a4814700220564117823f048609045c386088ae70c847a4806100e20fe4837843113b234c21fcc43107f201746a043f987f23d24218837504e201747d38d230ae60eec030804d014618a437a86a9086234342be8577015235b438cc451002a3c02304cc831eee341a261c3f508a10fe61ba83211a62351c6be827b00d60a3411e8239030e073c11f83f886eb0c840388d0d001217346ae84c30c1235941ba8639885218e43308d3c8cab16cc7c446398516050a304c4c3061a0c840388d5d0abe10ac77d44c380e201840268d53030e2c2c6b2827f014618b436b86c31aa635940c38d0d16f6357a190cc9506410dd62e68608864301c46478321045a1c642c38071191e0c84116871906ea018409d804d1a4e130c7a180a289870024026862b0dca196c2618d3d00d60a2c11e8333039e18e2261c5cd1d6a35646868660864319542c38c8f19fa408c2fa8061009a343432a84c3030e028c31486f50d52198c32186270de6184c09d832099fb323c32a84c30caa161c64783731a7228966898cd887f3018402680a30c561b9432d8d0d1de60834164856a864328946a7903506420fe421c83e08cab01c46478d531aca357c0c38061009a09fc051862d0dae1b0c32a4c8f991e33ee2188fa4991f323c67cc4311a51323e7a48b0b086201846478d2b00ba09bc4ec8d40991f01840268b0b04e2028c31486f50d52190c31386f30c2610c468685cd0aee323c17e83f90292004c00884391ada0f847cb4c8f886215dc2be828d0ae6146c1e18d4c961701c40308d53030e10c402e8d291a7a349c68a89d983ae2e1a2b9c0611a463f647b244c38b0e32721fccd0d00c201340a4800300b10dd61b98ee70e3105f67dc82751a4d057617e894880e3343400485cd00e2408c141815d083205f42be83f9193a108c1ba80db01721e742b9879887f3414c1fc437599f6363a0bec419083e106c6948a2482bb05f41ba80710506408c68680610276002402685d30b9a130c793832f06660cd41648b0b0afa04f467c8279014618ac372863b13b2036c67b80b900ce1e640ba854f0e2633f40ae8c8e99f300246a38cf5198e036c09780e701724004033815d19092c2e030804d1a7e35cc13c80a30c561b9431d842913b3013467f89d919a1130e1ba80710506408c68680091d6615f458584c319f23bda585cd7d193a036c67b8b0b017133e62e68cf89def17346a78d411a8e178c06d879d01713ace2188d3f1ae607e41088d8d8b9a0bf42f18b389ae710c42148d9e9a7f10a46a34cf985fa2ce43bb85e30172036c6cf437586ea05f60be8f271e910dd61ba807100120a0c19982c91d663c9c1868d3f204633e477b43759a7e01c41ba8d29098635fa585c5f91af5130e81183f99a1a08462e68d491b463ad417e82111b210dd6030804d1a7e01c41418b0b014618a437a86a9204634342e68d7307f234fc03882832046343409d80090b9a0dd406b80b90eee1e742f1903486eb18b436b86c300e2408c68685cd06ea178c59c84c305fa133467a4d739a7e35cc0384d3f80e20a0c81180091b1a3c9c1998eb302fa0b24218813d19f301840268d3f04f2028c31586e50c76332c80d812f19f136367a48071204610c42fa8d0d00c201342e680a30c521bd43548d8d07f3350464e8eb507f235ea6c6c071204610c42fa8061009a028c31686d70d8634342e68d8d16f6352417e8b370ac62ce27a4c187031235fa038c0090b4e01c4791c285065e0ccc789c34705c13bde2be8c9c8edf0024142832f068e3c9c67c46319e9a028a04cc2751ded01c62e68071013210648158eb51fa902660388d7f013201c46be80db1a1a)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc20c842f084e01c411e85f5193a35fc031818d0422028a091c013062e333467385cd00d200240ab80ed195e04b406f802707be185c03c8065024634ac8118d410bf2153c64e829103f20c8419cc04d01460cb6026862b0dca18ec191812082470c5c6668123064306346bf412387be0c5c0098ccd19ce1734034800902ae03b4657812d0c2e3e0c30986f30c6e037c02681228423013431586e50c76161c1088cd0862f173475a801300f217ec18b902306ea17ec18b902307f21734034800902ae03b406f83df0c2e0cb40268321199e32c46a2812d00c60ce405190531b210ce60268f18864317ec18b902307f21734034800902ae03b406f83df0c2e0cb40268065064215ac0514321802601e48118339009a18ac372863b0642153c31e43218c561b9431d804d0cbd0c5e00a83df0bf60dcc33685cd00d200240ab80ed0c2e19842fd837307be19b42d382e5062e0c842b5c4210846368a190cfd100ca1734034800902ae03b406f8617009a028c313862b0de61b94309863b0ae60c842b59061198a328c09680548ad7019402680a30c561b9432d86270de6187411f801300f23bcc2b0856b054e084c1ed800503a20b3403b8cc304a231ea190c04d199232a41908d26862f190c18b466d802633bc6718ce919be01942118015018e004c03c804d197e0b342b086308cbf2c1c65e463d960e329219cc33919b118e66ac8d3d0a9e35922fdc4311a5200541ef84310bf601a400486170b9a055c076857d051a345402686391a4641846628ca31a66018c0968f0d1de118e61ef84310bf601a400486170b9a055c076857d051a345431c85770c7a075c031804d0a2235b47b184210cbe334c65b86c5059a04b46a84639994a18e466345fb9a2a004c6748cdf0026017467081d700ca338c063801519da17ec5c346619a5a18f66678cb10c730b340968f068c2f002406280c71eb231fa1f8c5cd00d200240ab80ed194a331c1f88d228bf341bc30b8d3c87e304b47c143df802601e42e682cb07be32741f8854f20ad0fc61ef8071050235021efc2cb001217342e883df0c72408c141815d0bf20fe4219806d07e20fcc6848ec88c73173475a82cb06e60f7c004863902ba0a042e680690012055c07680df002601e40268015062e190c7d38d2d199e32c40eb82cd025a048431e86d70cba158410a46438b9a01a4004815701da037c0098079009a0194211854f1a463294663812d059a048431e86d70c5a028c06280bd19ea3cdc6424317802a1734034800902ae03b406f804d1a9e368c2b9806320a618f436b862d062e028a31cc01300f201346778cdf19d20fe403284232042344466e8c7d002a074405e8561054d0c5e06280bd062d05762e985cd02b90fe600983e687bf0b2c1ef801507f2408c19680b70596408c2fc85cd016200240ab802701be3c7c0ac84190b4e3fa416482df0c7233dc1178cd11a8e018c3394639815602dc00980791d4a0ab419a86090c72153c774463999b22a5c6824609998e2a5c67a45f9802601e40048ceb19de33dc7df43f980260f7c00a80b701620b2c00485cd06e617e40ab802701be03b411e8eb507f210a411745f9885233aa1efc0b701620b2c00485cd002a17e4811832d07be055c01380ed043a3ad4811832d00260054064841900f2013428f860900c6028c31386f30c2618e42a785831b2918e6064804d19b232f46d38033025a0f0c02b46099a9e160c6a645f9802a0b2c1b980c9016e02c400485cd07be055c01380df01da08f475a83f98832004c03c804d07f2018c051862b0dca18ec2b9854f1a5a333c1908cb08ae7013466c8cbd064234e21fcc419016e02c402681431a46331c03282cd01463d3c7d643df8192106405b80b1002601e402685cd19de3ad47df8ce92042344411c806519ba31f411f80a3006a0fec7b4807686eb062c66c8ccf0673153c6634321859a3eaa18bcd051e6e326a165c2870d810a5613d8d2282bb01a478f815701da057405c422f8026002406280bd019233fc6498f3719d508465838cb482bb034c06b817880e3004c00485cd19ce350403480708287004c00485cd19d23514038cf5d02ad00560c5818f19a5004e00485cd1a1a004c05d80c7019200540388c7f1aba019c7768645028618e409e414385263eea038c015002603143b740158286343400980c7017a032400a80710b9a05746468c9d1dda19846bd415d8b9a34340ae81439a1a004c06380150b9a050c6a98d651e2e357a0a1c013017a3bfc00980bd019200546c180091a1a17340a18f171aed050e6868013018e02f40648015085201c66ae8d7d1b3e36146c68d98802b01c4215902b0026031c00485cd1a1a032400a815d1aa501c600980c9017a031c68685cd1aba35f40ae8d84802734340a180710286004c20c8fa483f30a4450441438026050c81f8d7e8287050c17e8d0d032f17344a441478ad60c5a0a1c0130286414c6d184231f5d050e00980891f4e10846a440898832017200acd5d1a7a0a340a140139a1a004c00a8071827a17344cf8563133500560098293064200241998375002a09b437c82c900c2334407381850ce500561ba832100260a4c7e1800906660b241978335009a351c0358fed040e08f4698823f039e09bc799401386ea0c840388d0d00c201342e68f4903f2408c30b80a30c52) (ReplayFast.packedGroup 6 0x31b230bc00918d518260048c648bfb002462b45fb801231522fcc00918a517d60048c4e8ae70024626456b8012312a262c00918e10fe62ac85e087e719ec1f8c6df0cd50f9e2ae826087bf09c4065833705410f76337866286eb17c41838e9286e73f1c32343698d8a1a521b0c3690bb20d820cbc6970d61051e1138015050a0d1c7fe832e82871bcc3204015802a089a051c05f0182091c01d8072802b050c00a8009028e319c631806503223c7c0b481591e6e002462e8c4f1f52312c6268271009e062c01c819700e6187c37a8629014610846364197801208fc1218fd118b1051e0048c630012319c0a18147204617e42e785d306ce0054032800918ba3e2c6278c53009e062c19b8197189a03840958c6d08423c6a0cbc00918b231742e985cd0ba23f2c6258265048627b42478c6c828f0024631800918ce00542d382e50b9e174c0a18367028e04ec03c83dd00ca34540cb80690012173462b8c5d1f16313c62982cd03160cdc05186270c561bcc372864d0c76084462680ed02aa0bbc0ac8f3084230384095812082af034c1564143802a04ec03c8143204600246338c5919f2153c63a4143802a01a42e681430322055c013900d002a050c2d382e50012318c0c88f37027601e4108822780123182108c359028e00242e88c5718ce313c62c82cd07b6153c1138c751dea104a0a1c211002a169c1728142844f089c5564197809e01446624143827601e403480090b9a315c6338c53189e014413d806503020b340a18c750846153c62c8fd12042344411f8c55189602fc01d807107b62b9c2f18c6c828701940288009050e3bd463581430836028c31586e50cb6065c10a81cf03ae08f462c4197850e131200ac2cb0422065c00a432d80123a8200ac0152046048a190c1db04050c5e051862d0dae1b0c2604015802a0b2e0048c50802b0054108422f851a1602113c227062a2b4a00ac01503f200247508c6d0bc617344cf408980d6174c2e88f2b0471005600a822f051a1c6a00ac5d10ba60054117806b051a08e411e81dd04d202240688295886202e2044c015045e01ac1468239047e022468a818700c208ac0048c5718a63e2c02883371de508be091819780123a8417e81968457002462e415d8c5a028a00ac00918c6169c17280150012173462b8c4f18ea3a8463682cd02b9089e2e68aa5153e0f6c54d42118012318a0fcc00918e905f606d84290171005600a8431050215f2038d02900ed00560388f49002a339a038c00905960f9c0be8c630b4e0b9403882fd03f234b46678d9700a2075c07382cd15522a942b88c9f042907e617e85a705ca002462b8c4f1dc631d20bec2cb07ce169c1728d411a46331c6a782cd0b9a352466b815d8bc62b9a0a9c00918cd050e0048c53019a31aa091c00918b101c6038827704ea34aa038c2951a81004e14382ac801301c40098009051e0ccc16d832f2046174c2e7812302a60dac79b8f2f0286026c34385fc8287054c0a18cc9031a357a0a9c12300e2004c004828f06660b2419783351e4e0572091cf4b0285004e2e68eb500e200242e6815300d2055c0138f5b0b9a054c034800902ae006c013812300e2004c03c817d027a18e40fc8f371e5e026c0ff85fc83f3050c00980790e06153c3a9417d80e20024149832f06663dfc19a82c902bb1734034800902ae037c78f81590286057454b818d1a010576660818319a5054e09181430126027403880130012013466f8ce302a601ac103828b047a08fc1978333039e28820a9c07119f60fe20a1cf8d00e2004c03c80090b9a05f4811828f065e0ccc19a82c9028608bc32281f900d23c7c0ab861702b2037c7938ef50c12153c09e414380e205f4004828f06660b6c811814302a608b467d807082a717340ae80690012055c06f8f1f02b201c47d1833305920cbc19a801300f2174c2e78f2702a64024304817904f208ac113813d10021f7477a808709b21ff47de880282bb1b041fc414380e205f4004828f06660b6c197804d0ba617342e7821100d23c7c0ab8fa301be05741b581bb0172106418b80a300c601940a1431780e20024147833305b60b24026862b0dca18ec18b901f02410c5e0388009051e0ccc16d8cca82bb1734034800902ae037c0138f1f02b201c4147833305920cbc19a9023009a3c9c0ae81530c1202ac20c80631e42028c1968cc0842301c40be8009051e0ccc16d801319c905f603885a702fa07e430b90191e2640e20fcc0c7018a01c40098ff319b505f603880090b9a169c0fc826b065e0ccc19a82c9042201a478f81571efe0b840ac802701be0d1c11e817d0c110846038800904d60cbc0098cdf04de3f8c67141f983f201c400980790422159409e421183f210647d2807083f307e4038821105160c5c03180651a890c5e0098079024601c40fc821105160a4c31c813d009a028c31386f30c260fc42a787491a5908462e680690012055c06f80271e3e0564038804d065e0ccc7bf823d066a0b240a9860900c6028c313862b0de61b94326863b034e048466041f9824601c4186801319c633a466f81f90832108c77d41f9802633a40328071001201340518fb50c560fe467086e50526196c7bd8332824701c400485a71e4501c60098009009a17341ef831719ce354c666806902ae185c013802901be03b40918d7b07e6)) (q (ReplayFast.packedGroup 6 0x1d343ab8717015e02b43b284b706661e5418e8795016202bc035857d18f91d963c887070e9a1d5c25b87178e2a02c405780ad00d60ccc38b857d0eb30c7463e47579a1a1d942db8d0d0612019c034817701ea1d64175c2eb093d1d362598d1319ce1d3425387128e9b339c0338069061205dc07a84a70eae34fc743474b895e129c673878c8e0f339c3a584ad094e1c1c686874c9a7f1ba476c849e9a7b03fc1764d3999ce1d7a699c067003201ac011820304cd34c62d7855b0bc134b6033806b04ca097c2ad8cee9a5713d4694c6450cf5349e15980fb0585348e033806902ed3436184806700d23432690cd130ec9342618e84588e5f1ba476c8fd68e0b1cbc6848705095a339c3964d1989be13d2686c1bf02e91cbe686830919ca06fc673872d094e1cba68ac06700420064034811902ed344e67384a70ebd3436236806d0e5612dc25484a10e253426184806700d205d4683c1b705e9341600c802303fd3406018805499ff0ab412f4cfd8ca61a3267dc265015e02941564cf589ca16aa677c0190046080a676c4df0a6a13d2675cec10dfd183e169860f0de133a622a841299cf01b403484a499cb019c034817499c702bc05282aa99c30a240f1821c99bf3c140904cdd8506333a66dc045011933664c6897b071225aa66bc5d50b9e334e0f481eb0b553346031826d0d71333e0ed821c87970ddc1e54ccd89463baa665c065084218ba664c27b031e3d9a663c19502a133162dc85e69987035c0c980b8998310a422846ad8d5a1b9a65fc53509f232f674a85c089ef137c27b4cb199620bda65bc58d196b18343774cb1832611cc0e54caf81b203446ef4ca986920b2409b82ee994b12741f04ca3808e0462650c525044501ce80e8072993f01ac14580b8993703840738dca992b03c43084c93809e3c6a647c04b0059323627585aa80ff0a94183855d00fe09921eec26d05420f7480a40918a1a15642ad8090991709b40e98241046119a62168668990b065414583289907164c2f24c8188d211c41d44c7f84b20abe069808c85530abc05482a88d3b3afc34e4c7d8452158c72b4c7b863a3b5a63ac08702f131c64938c6d8a6a2482635c2850665319e26e84f498cb17bc2f0411d81da054208bc11d0036045a631c5630bcd31863298c4a8cd30df41dc43b189e619a436943a7874e007c1d84c5d8c1a164262cc0d50119315e022840706f20ea262ac3150605314e02f8063049531461cf8466989f0acc18c82d2989b0e7c2864c4b8ac615525c3c4e900592dee145832e96731ba42e14b378b5e0fe2585c11108cd2c1e27484e700592b9e7f7833c957306f40d880b884970a6c1254aad856a0c12554c06500c6288254fc6bb0da5289635d85c29443137c2ab4a0985163f4a4f6c065084618ba31ac01b03fd069e0d3863500e527661678eeb06f2105a30ec039009e02fc4ec82111dfa18724ecc16300e5200e2d78202900300dc06383c100b11ff62ae84148fbb02ac054857c8c6f03b431b479d83160b34090403d818600f41ff80768edf0aac05b84508ea7029c155474981b60aaa38dc08702e91c6601a80588e0714842d546fb89de16aa37bc37f0b55195e32b820e8deb0dec1d4435786be0d5c2f046f388520ee20e1c19303851bb606d82ac87970f2c1dc435386a61782327c28705550d3e1a785e08c6b3df432746218c6a1882372c14302891b0612286c08dc30ad417f46df9fae3b1c17f46d985823b6434d833a84bb10a4227425b84ba096c2f0434b86960be236bc34b0bc11b5601583aa8d9f18bc792457f852615fa366cf9f206e05120e1c16f0266070a365c34905dd098e0c280e71f3d097e13185df04bd1ace35984408d930cd419446c581aa102c04646c386ee0eb2360c03b03a601cc7fb823086f70dec2d546bd80aa3c1431c46b781b2113a35ac65d1d5e049a358c12f0c711aa62e485488d473d54093466581ce049a18fc66520920c7a005c065001501c602f8070854f0144153463180a218c2350c5b71f811a5e0bf8f3c8d2b0df4756468f884a2dea343c27b1a2517de14b85f6842305fc108468382fe2ae233ec17f194119be02f8c8a8cdb09d47b94059809a016202ac04d00a9015e0268056841b0144106407780be01da118c063046105160308144829301840a4407380be01ca1f1c06507c508560288214841f0144107421380a2084a093c04f024d049602781248243013c09043e180ca0f821f2c06507c901d602f8074846b018c11a466b8dda1a0a334c6ed0d91198e37b86688c6b1b9431a462f8de618ba330c6a30d41197e351868e8cb71a8c33e46538dbe1b52323c6df0d99191636f86ca8b3b1bec2ce46438df61b3a25dc6970975190634b86b48c7b1b1436c445b8dae116a31dc6d70d85181e36b86528b3b1b842ce44bb8d7a12ea22dc6b708b5005e30380168c07180c00b45ff8bfe005a04cc051013118e6073804f1e7518de0238ea6846f01ac11b462d808e3ae2048c06701210236033808c8a1316bc28443ef80da0fba11ec06b047908e60358238847701ac11d44a38b9a128a252c5cd094912862e684a08117019c045408f80ce023a283c5af0a0d143e2d7850e8a1716bc285450d8b5e1432233c5b108cd172e2d685ca82a301a40a8415580d20552315c3d9028d18a6035900c8c4f00247cc461f8012) (ReplayFast.packedGroup 6 0x234a2dcc4a9096a2f7a2b8c5710b72179259cc2b30dc62ce23f6c0fd0fd93f86257887e970f143c28483a3170d3f6e07d881c9fb334e47c14d599ab23a1a7eac199067d3f4e2f18a3e9fa314e43a6452d8b6a14b27e6c1f51f970acc1604bcd89c615c42a848b79f962f3445b84b111912f3625984b917993f2e25a84af096e22ea7e3c04301153f1614b82608cf30c6433c4381870213ba296c52d0b813f061be842d07dd35661598d589f7f109c22a4aa58b8a1ba476c849f05860acc5524fbd827e22c27dccf5b0b853ed67758427082d3ece0148eea9f6314d429b8bc49f5f0e845854fad8d1616cc5124fab860e319279bc30f1e6d3ea618c8f369f4f35fc2874f9d804e00a411e80b71dd52a7e05980b5153d3e6607a849e9f2f04ec5564f918052007c08c42c585660b12224c44901713e3607f82c29f0f16b42f685e09f0716ec18c85e69eff06b405c4f7b81b205d2763cec70dc13de618a86eb1d861b8232ac655093d3dde217828d153d3dce1c083790a0d07ae0f581dd0a112a7e11e802b1dd51c3e2da8a9f0e1d1c4e1cc87129ed715a429784589ed3036422a4f0d9ab2171233cc6791d891b4e2d98f0d0da53d8e3688f5f8db6162a6a0c5b91a81304e2b48c129ebb040407f87ba9eb718843744f598ae211627abc69d067d3d4e00f82029e9f06441b34f4d81fe201a632c5ad18c93d2605981ca9e872ab47638fd6982b158460a46ad8d5a170a79ec5630a6a3a3a79dc56308b13ce602584169b0b36147434f3795ce3a1a799c3a31c1f07f42864e0b9c0e383c2f18e0a998b15a46624f318746105a795c0ff02021ed2792c28105593c8e79482689e4313943a244cd9a0636842668d9a9e3f0c747e490030bcd3c762d985b7147d31ee2dd8c7a8eb314b43ac4cc980a2332203bc03b00ed3bde2d885aa9983036c6604cc3850a330a0e1c0d103851a3e0c7868e83cb079477b4eb388363aca633c52b18cd32861488ca09e130c64766463782d218da108c04f042119be05e866e9d7b01842e680651d7905562e6815500523c2405a8eeb032a0052756c5191d593c6e1f7837908cd3c66030806315593c5e14b83669e2703d41634f0d8d761702780c1bf09b13bfe14182209df7009c00d82029def0b6410f4a9f953e170a65ac591196a171277acf0500ad32c61a48cb09dbb035404743df84820f7a117c42f045d1e6e0eb879a987312a425b84b511712f1e29b8edc978714dc298853b18712efe5df8bc30ac22f1a5dfc5690ac62efa774c97712e714bc4b94ee794ca2e7408088b09dc725c476ec53b135d3b6e1c6838b12d12f0629585370a6a2f025dbcbbb0a5e2eda419c03110653b5e78581249d83074413d820c80e3030c20f80709d7f16ac1bd8eb989da00b2747c5b31d1e1792759c36f07ee0f82758c51b0f4d20ce05e807300a915e6419884703ea20d22bbc577016e15e2756c5a10b4a3a9e76f828304391d662da84dd0eb21702750c1d115713a4e1a982f89caf182c2e24cd188de0ea20d3d0150cce334205fc0bf034d39460708f9e9c5306347cf4e15892205120b1c29b067d00e601c80bf02c53806233848a9b6709bc6d94deb996a162a6d9c2751b6536b616481249b470b3433e4077848e01da1adc6ef0b890d4e1ad83529b3f08a47414d998b823b6c1614d97818e09bc6cac62f1926184c00180549b23075c15344f99a5213e26c7c2751ed5363635686ea8c4b18940914d858dd23b647624d8389ca14226bfc54b0a9213942864d7d89ba13ca68dc27b1a35188676c82c682c7058c3104d7b9dfa04826bcc4df0eb217126bbc5b30bc935ce2ae8087082d35b609c848a9acb04d4232848a9abf0c5476e4d5d830a3c726accf810dd1354e23782f89a7f34fc2e24d4f83ea13e2310c0750c42040a6a6c679093d172e17485ca8db30acc36c4d499a520b026a3c12b1b5935166a2812f026238026a2ce03025a385235ac6b5042935062b485e49a730cec690c6610e0131d61858c749a273b641614c7d9e0a049255cc26f054d1fa60e8827d041d1a9635286aa8f4f10c41dc47a38a3e333a332c1850cc91ae6027818d0d711e7e1c085aa8f3709d410a47958316049a3c7c3e909411b360c280e702b604ac366478d82761de61ec84a48ed72ae426c46438c8619d23b2c13b06011d7e3af87650f6e03fc465476581f6040440f475f8fd221b407e8a7a8047087401180b88eb31ba436384f28eaf17c4758474d87161d2e26f84f28e8f11e43a2c66909411c861c4853909e51c5e0c98c9e8e27139438b44d18bae134420b43b18ac6137c1d885508e1f158427185508e0f0c2c2ae808704c91c1618c833c86671c1c38280af015a0ccc05880af0e421d1418e873b0afa158c73345cb8bde172a24bc4970e0f1c4c3bc8d0d0e1e12b438346578cae0162389c4a70e0f339c3bb44978e2611cc3838497016202bc056806b0eaa0ccc3d3857d0eb21e8a389c4970e261e7c67384a70f351c5e29e85068e2b091c6f5471388da339c389878f09521e5a389c46d0e951c3621c858a8e0f34843828d391a1a1c3409f87130e8d125e38287070e9a1d5c24b870d19ce1d7c09f871380d601a471482290ed5125e383874d0eae125c256874d0e2e339c2348796892f339c389870500da01ac0348715045238a424b8e50838307041b547178e0e))) (q (q (ReplayFast.packedGroup 6 0x99c151823c9a730c5469c50ff80ce01b420a50fd8cd21bcc2074b6789ce0e5c2834b5996b22d6c25a8b66a1f7143c28484e707513c9e7938014a1f316a416f50f7861206fc0bc47ef862a1fba5cdcb9b095e12d45c74d239a46043481f50f589d207ec28441eb83d608f27a4c0a91e9143ce0c88610a1e305e40ba80ed194536be0a6810502ed36ae15e861095f72bec5c44d478962246262ac22918a90926114824896b312a42558b589a8b35146d78d471b55190e3218552813708ac04d856aa1df0ad487350ed896a2462866c241067543068608b3509562c7a860c4a709622c72726c2410dc138ee0c990cd03951c5672687151c75418e8609062a1d718440ba50dd80da4372874c5cd2169439e18a83008c4b08ac00a86250bf543964a284b5128d27be4f584af13dd438e2588b58886f252c4a184371289404e2f0901302e9113e11482fe840f029c227409b840e026c1218122a1c306543084635804e18d286fc17502f201a486a80ed1f46012400a90dd86f200b286dc3ed09ce0de428650d9851608f2312c2070c49435e2a78230a1ab00ac01385cd0c223c5405a90d39dde005224dc6890dc6126c18050d1851e0872865d0cb1461313e2dd8c4e95f72d341878afaa19f0c5419e4eab8942128c1f7814d1d55431e0a584a28c1f16cc3078ed29d8f08a476350b5a19216aa584d0b5161142c68588914925b0c5454c4737a18e1cdc49650cd8152029c19750cb989208a45a650c985764322362c0450d89432615e802ca18f0c6418e8940a18b0a4410e4e8d8b663a326cbc0511b2d430e17c822696132c2418e8ab6a18312bc2588bd4a17f0af42d550bd810e104a404c30f101142ee15f837aa173012408c50b796020c7455750b586320c5455350b38cd61bfa858cfd7128103be07785aaa15f02ac05a81ca9eff06d47bf50ad83260cba763cfd7062a3b1a855c2b505662a82854c72f0dd5429e18a8cc4a14b01ec0ba50a3829a128a36cc30f0db1428623885489fe711e417a45b98b723fca163c1f5058d13e627c82c08e43137c3904557844a155a84fc5631461155e1ec8556866302a40538330a13b14dc533509b89be154278bcf3b0ae20c3478b4bdd895212d45ee509989522a1274bc1f51d2d425e0fa90959e1a16648455093871a424a7afc6c71ebd424e1c58b94a12304d417a508f896229ca846c5ab1d7313ac75c43938726119a356c5b30d59422e1ad84f4a11309c40678ef29a9312bc4c444f79a9213da843c5630aa5421661484af181d0f7606783dc86b719141ad4e959d2a17120d3c26d034d2ce62db8b38a10716fc74ace951a3142062548c1c9fb30c642b18fd8a0ff25fc2558996a0fb020c0bc4c2f8ac630ba7c6c2b31f1941ee0fa890ea0f312bc53f5077827605ca641cc830aa541d626f855297f712bc2538bfaa0e707d4838cd491a311a7676584498d3a0b0a221c443089141be0b9817500820462746ce8d0b85113e05a844e88a703640e580b508a5285614d895a92bb0f6450a46d3853625722b8c5630ae1123e24786d2a0db0f641c1840ea0d7416c834c04502ed419e2b18f82a0cb0a6c2c6439d873a142a831cc0b096a2f9a617c561185d41860c180ca8d77175c1b546478d763a1a28ac6ef0c8e145282ec4e50a15416e0b9817701a2023282cc5630b15415e00e802b075133d62d78cf497372e2c2588b9aa0ab12a42578ae09e6315640418f30a0a716ec2f3504f8ab2007c04183a31f69412e827904aa0a30acc2db82d0a09f12bc2548c22a097412c6044ce980ce01b405280b119d1412e2538c0098bb16fc62e86ee80fb036403e4af78b6616dc2da8af6a08310ec21e8a5c94db410453644e389c615842a950498876162a823c19302e5411629d8916a08714ec53150418962129c535503f814a02b40e58ce4a07b12c42538aca9f6b3ed420a503b85360cea4ffc9ff142540e62d982ec9aef158c6bb50378a76171276ac59b1da939d62bb8e749a7334e42f34571996e1baa299c5690a5e162a247c5330dd61b9c744848f0ae11c4e2ac87129bd737ac375503581ea314276aced508cd40be57084ab159940b675481fe93ff12ac4ff502b8ac615442c985e6a05307d429a8e978b663a5a808d011096612c4460502586f20fb280fc5350a762ee27c0c5b30b6e2be274bc6eb1d2e1ba42cc8f809eb73d6c2e2501ba03612c42538bdca03730842558be2a03312cc25388d6a0232f8c25c88e0a01b07d4482500985ea0d92803c4ed0b552a065408c23095a238a540c4a709662362536ca6d09562a02612cc2510d612b45404c25894e12cc4344bdf984a129c2588bdea00b0acc1764ae395d2129c5714c2597ce12ac6125003a0062d742558b74a007129c2588b5a9a57228425388a28da714cc3698bcc858f34ac1634a89951212cc4374ea185663c32461cea1118612c44714ea1897212cc5f240cb81963a82800c3191d0e3ea437384cb1d123b3244ec89d16ba12e4451489d896212cc44e4fff897221127fecffd17ce12e44724ffd896212cc4624ff99ff229b425c886a9ff312c425988649fef29bc25c886c97fb012c0238466979f2ff42558bce9fe7300c2558bd49fdb2b542538ad697f32fe425384ad11912fe65fc84b3118d182e30585c09fcb32f43a54fd5852e3f527f1c1f511f5179625b84a9095e) (ReplayFast.packedGroup 6 0x3c3c6e7827304f23a8e6ea90211ba51fc60978221018a05ec3f88055001a337a3f8c289009a05ec06282210d7a3bc46e5827f032a37623aecf9f032a326a28ec51d1bc50a261448dc88e2f1d746ea4289825e37346eb82891bc602d405380b31d4a37542c38ddf07ae057a144c0a7016616147518dd484430b24059821b0512076c6e98dcf00c609e411087f11b51088616480b30442025428f8de28d2f1ac46e54095812a3f3c6f24095a36236a404a8de1084a1c5c16487391b9e1a5c6a8c28900c6374a38bcdd91bc203140bd8d5106d21d7219cc24d05550c8e073806102f602cc19c4095816a029c0598da9012a09e413f82731ba637646ea81e30e2e06546e68dc91b9604bc8108dcf006a0c8c35e51b78e5202e414291b08fe3064c6e687f11bc1469e13c8de504da375429291a6a36b0a246e951b38b06377a8d8c5851ba946be37b83b88d6b0eec1e083b906ee376a10ac18b009e0b340078f670ce63d040088214801f003400786b4a35b018c0eb8ab88ccb08547858664a35737948d4c4251bc1074e0e98275041d4136782904ca34f36a406d8ddf01ae37348d38dd1015208746d480db1bbe035c6e691a7232637428d3c06304ea1a5c8d2c41d1bc1468e0978dc88d9309b412086c919e146868c58e90a33f0f346ef519d8022083a8cdc15902a1466603182771ecd323e1bd8c8ea32f16246f15195868e375a8c9cc7718f23b7a8c8c5871bbd463e2c48dd4a31b032402c46dd8dba373a8c5c2db1bad36460318d90990b374c6428dcaa2ff16146f146578a2645fc000800f0cad46262c38de4a30f14f42ad8d7ea30b0c2c03d81789013265418a89468fef1fbc404880e8fdf1fbc3fb4afb96122bea8c1ce8715e93e6e0628f9aa30311e417c47ed8fda208a708d1811c220ff46ef518187fe0fdc6ee43218b5e0c8208dc049023545fe13e8f64a2fb16b417c8caa9ebb1efc3e581010f511fc621286968d87011436147ef8fde1fc23f6cf5d0fda21c28bbca3913a207d4574419f833e45da41dc4af096621020cfd17d034a067c41d517d92be067442251778f9e1f140d087a89fc703c40a8492d863224b23cbcadf16660c3c5b9478b922a3f8c4b0477d834a11221e3c3c70a0d1dde14d8d208e571564395472d9d0e3b0c741472b873e43fa394c7290e5614d429d87330e4615648bb472999ce1cb425587288eeb1ddc3ba83db0ef91e1667387970f16129c3c24797895612c43cb47058e0a3c22395c73f08da1caa8bdc06700d6175c2ec82668e5701b403484a50e5612a43964e9b8aba3a6a224c2b5089145e62d7855b0ead33a62ac8ce922ef0e6487f4b878ab22e1a8bac02b00520afa8b9c5590a0d2cae1338cf304d1224e5958893095e223a595c4b3096e2caa8b8cb690966227a65ec539197945be46784af11c5232e25984af11952ca659484ad0952223a594c891096e2ca259ad16f166a12cc448516f895a129c44943b1882e104c1c183d9076134ae69584b3095a2dd28b6c4b10972224a707c55b074a383a15bc4e903f6030207bc2b701ee0b0a8b5c315222e433a8b4c38d0e9519be80e866ea2c30efc8b051678192031c6ad500da01a26828b2c5990581458e2d785ad0a95101620280d5084e11428b0cd8900961b0a8afc27d04de358a8aec1d122b709bc1074ae78b6e2b9a361c5af0b621b0a8acc535173921be46780ff10dd455e15a915584520c128a9c5270766152a724ce491c420b34732515183223d827e2c30f1d060cec1128fc4a21b0a5c8864a918b623a6a526c0f51a7d1b5600e86d48b8f156c284434b8b8e0d2a4e2c9c5149a08a4548514f8bbe05d2678ccf11e8945362d886a58b9a17821c7c36f07c61a941c74c59808631628a5d0d306f2005265eccbd1fa1452618e82b905fd451e25c8076a28b1564287421384f6084a8a1c3590025450605e80589fbb0a3411e4d219d060c3c7ee47059a421c124d5c9ab135e14ac4da513f935e249c0fa890c935714d429789aaa27b18d40894f359e6a051289dcedf043944e60138112a26f12ac42c513581ce0512899c30902e933c667882a0a2630554165512f814e02d4228512d87b21282894c151003644a2895c2b906010816025802d072e0812894c029075542ee015802921750a260f18289043520ae4158b83101e067c453482ba25223940ce882aa25306940d087ba8d530f5435442d5809e014416a46bf876a4324170420580960812260c4c1028a3cd435f50898ad214bc684431f883a063c84441d985f6076418f9014a21b137c3228653221a13d27b1cf630aa1449e02590dc99d716ec6758ecca24b06440a851238aba0aa2029c04d00a51c76035806704be1c72890c51f07950d161a883450bc1445e88b869aa23f031c02c431186220cea88ec61900ad446e15a9038a2330c3c7f3476585721d9288bc6891fcd44562d482e0a2270ad42ce51119db20ad476a859ca21f0ae418782d0a21b41d40f7822504c14316669823c9e6714948624f01810e1ff25fcc5f11e0117962f28bf8989b157479940c18ab2313203bc0c100ed33061e78cc083870d240e150f58ab643d23aec27f0eb93c3e0278f0ea217197430c8055000a083a6aec0611ab93d5e7ab849ea2130a9415180b8a20f040424f510580920ea2573cae70b81440e07d82ec88931124867510184d2)) (q (ReplayFast.packedGroup 6 0x10846ee837d1b9a36a40978419079a1fc422683b91bc6100c20085211bb6141c1e089710f8e14d423d89768417036c117412785220a4c6e88da31bb1037e03190231ba5025e8c5821a801f10a46ef40059b92332c6e4800501be37446eb82cd1bb2025c0078511059209ac04a8127041637541a38328841709ac34b8097001e14446c88dd31b9200141668dd90f3a049e142828b1baa374c34b8d9081bf003c00282c9004e149428f8fe90415025e6d48005059237240138095012e04bc8d48dd71b9a37946508dd1059a376414983490651025e04b809f001e14446e4826b01be3e7c757910b1ba214948d540219bb2327c6e9400f8052003c1dc919f1bc203246e4818d083a36a4014800f07720eec6e4826b01be00847cf8c931d5e000488e4021800a0b246e4812f1bae37340108dd1059a32a46ec4021804e087a007c0050592372413580df004e02dc0558419085a10a41118de11bba377c6e8818d00ca03241668dd91bae324c0948cb11b5204bc6e640059b9209ac06f8005083210b42148de11bba377c0c68065019219ca002cda9004237540078ddf005200141dc8dc901be37840c681271d5e08340978dcd195e057a106c6970a2237241358c7918ee442c6e883230a4a03c46f28dcb084a3572010c00f1bbe008404a86a301b608bc8d5400f9bc203240148005077214446e4826b01be31e463b818d083a19cc030800f1b9637440788322800b326c75786191b5200146e8820d1baa0f241e88c811bb518fe8908de2841b009c04a86a305062ae2002cda919363abc30c863f0b3e0eec135820d000a375404b86a2800b0eec135800499ef0f446f14005800a0162106d11f000b00141064c9b9b92326c665c18d1bc1326e6e480df024d1a8e6e4804f04d6037c0148c9b05060a141408dd11bb2374c0c580630d463d9c0648ddf079a0ee428887951e161e6a64dcdc904d6037c0148021012a31e463b80b902fa02ec06b8ddf1b523734097817f02423c3c7578061000218646e5805701e20eec1e185171bc52ae63a48ab91bc932064008de295630b3410643238a4616aa135cab104d6009c10d8ab11902379413f832299032ac413580271573149410e4ab19ba209d46e9826b0f3b009c11e4749883e108c6ef8cf71bb9195e0c58fa1009e03248cc8dd30c260034317827b1ba214946704639831604bc1b4904d019231e463b80570786378c75685aa86d3062c02780c90002000c01a81211b9e3d5466e85251bca0a9e20f827f1ecd0a266ec818f1bc108be1438fba842709e486b420b9baa081e6f181438b0a3792092c2cd1dae084a04acda902860eec0928ddf019202546e880b5077e0f0c6ed8de30796144428d8de11bca37243f8828904fa08546ae8dd9032a372a0a1c1251bbe46946d482071b9a04946ef80c9012a37440a18061000200346e581951b9237640978ef50f39050e0928ddf0192050c04a8dd102f618e47b24207824a377c0648143012a37440bd8191032636a46e58dd900c209ec7b240c9819236a20a1cda90a2205ec05a820702860ee433483771bba376c032803700a5081e04a8dd104f6082c6ec82a7040e0da20a1c511012a37440bd83d10792378c6ed8657006e3794029806300ca374c1178ddc824b36a40928dd9032606546e68dc91936050c1e9ceaf0d05050e0a18de3024a37646f082a71b92065464d81931b9a03141e987f11b96018404a8dd100a205ec30c8f451b9e1d240ae47f1884a10846f287f11bb91d2604a8dd1016609d4137874887a70eec1e98ddb006e3bd47144125824a37223f8c37d1d6104960a18de3016a029c092812f07ae1d760af8dcc824b02546e882cd02f6049431f859f012a3744166817b0166346c7608099018e373c3a4cdd31baa09343a44143828603145588dcc8c7309ec6ec82a70c72081e782805a828702546e88de1040e05ec3ae8ddd00ca050c1538dd919923d046e4827b059a08340088672854f064c0a4d1a31b99050e1e6875d1bba019404a8dd11bc2081c0bd814320be3d1402a8ddb1b9e001474f8511054e2ae413a8ea28287019404a8dd100a205ec05a80a70c2618647d08efd0286332c3038cc904ea09bc6ec8193032a0da46e68dc91b96115464d849d098e052469081aa8ebb0f343ae465784fa195a3aec0951ba202cc63c8c770cd214443ae8ddb006e0f0402c86131e22363c8628dd28ebb02d4053875c840f02d40538de10842377410383bb0782376c3aec40108a1081e04b8de10eba184c2108ddd06fa01640178037079a376c2008c81040d1d7678880a1012a37443ae85111b1e083c6e981cf016608f23aecde10842377438bc3cd0cd11a5e0638da88c7305ec0ca87f11b9114760638f4486d3064c0ca8dcd0d2e3722191d18b1bb106ce8c98690812b0c8c6f28dc91b520a2404a81b286473ccc19180951b910c8e0ed81e31ba6029c6e681910326372c6ec8dd705fa450c6e98dcf1baa097c12088f8836737340c98dd91bc206446e580b30366086c79982c91bca18e4212827f0c7e0c8c1b480c70e2d06ce6e681931bb206446e580b5016602b40f18dd305fa1f0c0d98f7f129608862598838812b36a4062812f0442379479981db1b9e00d402a86131dfa1d7404a851c8ebb05ec3ae47f199363e7a110cda9025e03140bd91a904421fc40008003006a) (q (ReplayFast.packedGroup 6 0x36a40268d94801b003c05d8da9009a37246ec818b00423d9c7a08f55001a37441668ab100221e52006c00d1b52014c01a8dcf00af076c00780a90435014e6e48dd9031636a4026800f017600843178613006e376c77891a31b9a032465740379b5200dc00780bb1b52008c02a8caf029100860068dc91bb200846e882cd0e3d00866a8800d9b9237640c5800f017636a400282c900423744029806300ca00346e98ddd03c6015c6ed91271b9e047c6578dcd025e024a08fc00d00020b246e480c90c263bf43ca40c99b52003c05d80ab01920162049c1211e0a3d1202bc053001a00041648dc90316003c05d8da90126375406d80d71bbe37341df812f19be015a049c05300c2372c0318dd3001a0b246e4800f1b52001404a8093195e373419b919b152d024e8cb81e3001e02a43484053859237240c5800f017636a4026862f1ece184c3268f550126014c0118dda812737240c5800f1b52001404a8ddf195e036c6e68dd50d620cdc13540539b92062c6d4800f017602ac052800518f231dc6eb82d90126373c01a805301930f0c31f409383b6323a010cdc91bb2062c00780bb1b52346c6d4800f1b9204bc6e6812904120b8c6ec80bb000a025434382151b9614440a8861103761d1423b82f880270934154400f824e004c6e9806b0042377c0078095012602e414691888127003c0108ddf08624622009c0211bbe047c00780131ba209bc6d48697009a018c6c88f670a223e840118ddb06ee024c3d39188812736a40108ddf1f42008c1e48dda804700dc1df918c8043047c00780131ba209bc6d48697009a02542148021024a1ca405c828d1ba6018c0118f671b223e8428888011d3e376a011c02108520254092872901720a4c1444021885236a400780131ba21a5c04a80210512327c6e980230a223a7c6ed803701921aac7d08f4100aa024c04c40c9819210a4011851107720db40d98ddd1bca02540108289193e374c2a7811f09860f8a0a0c17f1b99008e0d98ddd1bca10a404a80c900420a2464f8dd30a9e004c6e881d7023e003c13780051b1e19647b78d43046a11441fa83e5091a05041114021836637740328429023e003c0098dd104de1a5c04a80231b22074c0104023801e004c6e8826f0d2e06cc6ee80651b52013408f8233032e379421480c90a223a7c1dc8ddb06da00dc7788dc9025e008c6e641d3823e003c0098dd104de1a5c31882cd1b9103266f280c9001d06ce38b85110026003c6f281b31bb2047c6e8826f0d2e08546e441b38852047c00780131ba21a5c04a8c9f236e374c6f183cf0cd214448d681279996372208fcdc90832003c6d48095235237946f0841d0842377c6ee83cd0c02049c3ae4093823e3722009c00f00260a446f291910026003c04982911bca03262c283cf1bc5024e00982911bca003c8bf8c7918ee147c379837f0b5607946eb40138026377c04a8429017200943948de30a3e0f3c379402389a6158422683f507c5004e00782970366463c6f1400f9b5237540078de30046377c0098dd10506147c11740138046377c0648dd5002602540e98cf30126106421684311b9e37846ee8de500ca1fa413e859f04a5074e0118ddf01923754009800f1bc602546e9806304ea363c7a0859f0426074c05c84191bc2094e35c8dc883a7374c036873503a63772109cdd300c603246d4804d050e0a146f28dd905120a9a0e9c51b1bca153c39d409386523752011cdd5012a003c6f18429004637440498cf31ba6075c1e78455024a37946608013055a0aa48918285047e37640e986590cba3dbc31d82131bba379475a848d0d1e37820e9c2a918f2074c3cd8dcf0592094c6eb8f8705e1008e141851f0045024e0078de308520f3c63b8c79051604946f2809519e6374c13c8cc107ea004c0eb82ab050a024c6ec8403081237746ed84230a9e0dbc1f186ab0d5e3d04333863d0f3608d418e8574851711441ba8454812731e463b83531bad004e288800f1bc6024c14586690026377c6608e9f0ffa0aa2009c0931e4a003c6f1809300263794288828b0cd237746d48dd3052a376c1e580b705590a562a78433084600dc1df8e11071e13c42a240938a22003c6f180930c9e0aac6f280b70796376c14585450cd20a546ef8cc10ab2105214acda9077e2efa145c00f19ed024e0078de307a20a8c288809501260a2c2188de4851737848ca8dd90bc605f62b089ba812702e401283b8801f36a439480930a2205f46e8828b050636a4117800e82fb024c39480950a260a546f2409386723794394809502fa37442908cf30172374c049828500c6363c6ec8f41235233246f0417d82fa1ca404a83b71d9105f63948da9012a17246e8828302fa08bc6ef45c98672379439480950a4233cc05c8dd30126363c78886131b521ad46d48059006e376c1bb83c9077114863948095016e05f48d943398e52025414ac28705290ca61408338845f08bc2188de50366160c6f1422f845e0254011428b812a08bc764426b9f36466c6e5422f9dfe035c6e680db1bbe375c16482db05b2372431c8dd8824b378c6eb83d70b92146c2a440939b5203146e686971baa03246ef80951b92375c1ac809302523e4a049c6971baa0a0c6e882851bb20a1c6f285130126049204bc283012d088e3088dca843f0f3c6f18729012a05f48d8420d9bc2) (ReplayFast.packedGroup 6 0x195e41a864f896e246a326c87109662a2a31fc4b7148918f68b884b7095e228a2ecc19d0891090e2ee85d30bb2177c1cc824304b6105a2e4c4a106fa339c2e985df0b9233d46c181fd21911726250842d06fa0c1c2ef83b90e8e172417c90f88c773eb487746398bba174c19182e483432a34543886d14ae2a3c0d083e48c5f211c25b898c8c47237425b8c048c3716ec2e186198c321ba2198c5b70b860bac37483310c331a240304607913612dc59946058c0a223c07f87ac8c0b040407d87fe85230c3c15c82911e11101e19182e0807311742338469080e071c01c412b9c0e38bc0958e1c80730cac0078e071c5e38746f980e10071056e0ad90ce8c030c5435645c987a20f24283459f832a3f8a1e9c8e9188230a45c283d315e516462d185a72189098e89582ff04c63c2c6c745758b52169c66990231fba149a2a2c31d1d9914860d283e48a27062470a44c3804e130a285c0db06a9026e797809a885f00c48a0405d885e0172045c16f011510c621885cd1d6a3e9400a44f98d0a03b42e9815500d200a48698cc302f20a147ba44e3879e152a265c3072201130e00d8eaa893b174c86f44778b9a16aa225c2bb200d10ae1bb846686f3011c768434f808a0de420383aa86870d0c1a743f38222042475c43e5a19e3fbc76943e39f8212821f0c297086616421efc1dd1fb90f4e0d0870483db085c0f643cb996e17021d0c0f520ed0e7627280c0871f43c4134437f8eb20e0c29686e922221b9a1bac5630ad2310a1b9cc470ac231221b6ce331c4604bc6e043698ab20fac1ca841486ab10ac22a433981e24492051c6591efa451c051433196e6040445343298ac63d7c3a5417182e20d540e3423788ca08da17ec0d703950bbe8ba86f685b301242328ebb02310b3616f82e1051e44ea155c2b90dc50a9e0fa86c71db2459427a4295862a3b4c35686f109961984867429199d61bf43808ed90d121984148849e8527132c251813b22d50a4686786cd21cd0a363978ed2851304ec8ab427b85e211ec177426d8a6e14d45e4426b966212bc59f41a982fe06a2129c0fb01fe227a126c2b509f1090e1cc9144845f08bc11a8980846f01247c883ac80df01bc1218714846b3364117838712e108be76d8cd8811f034404742238ac641d210fc30f063a2d5a10dc42119490856023804302ed084e026826f1de1072605280ad0391083611484e2840f154c67e82fe81170344020808a83cb2c4c5608b512232298a001cbc30005078e29a845883a72c1c28541b38742119a0d5c4e50a7a0e720c5c19d01f63d5a0a4c30b02e5051616c8f03229616aa0a1ce651caa0bf471541418b66267a093c4b517b50496014801f0225048608f88c701f629da08fc0fd01fe21a206fc3d10a3e19a2002c0051be237a41208dec81bb175c2ef83628193111c20b40c39c3e38240968dbc814316cc23383831fc9027e1599102813b0fcc16040978ab6143204ad1491f9208c41b9814481270e0c1ec8f0080eb08a48a440619f92015e09d84a280ab45bc25b84b31811014e2d885e0806f157485e4021883a063c31740138252045c6a24011880e4092007c7ef0fee0c6418e87f8801b0c241b34007883a030c1fd849d028a192c77c81970c460f840038074800b001472782451c81001612382431c79000e5e08bb68003001416480111ba23724000800f00061ce46e791a72369001600180111ba200046e4800f004237640028dd3234e373c0ed8096800b00846ec80111ba237246d4800d1b9a04bc00780bb000a078c0098dcb0d7a00bc01a8dcf049a07fa010c00f01b6377c0088dd11b9236a40068dcd025e0004050809d017609fc1b48de500aa184c32b8d7a8027331c8c282368023375c007800104de375413d8dd9068e0cc46e48da9001a3734097800f017600446e78f450c263bf4000809d1b590046000827b1bb209bc6ea834704ea004c6e9400d801e035c001cdd5000209c46ec826d1ba609cc6f2826f23423742000c00f0002000c8d28cae80070004008800f01ba00846ee8dcd1b9202a46d4800d1ba2000c3098efd1e2200dc225821f041a379201bc6690a224674341402188423782001cdcd001a37446e48da9025e004400780dd0176015401b80031bb63a7c28883d322150036006800f01521b746e48da9025e00446ea800d001e02ec05480951e8a186c30280211ba60f7c3648dd8804300446ea800d1d023a4428f82068023000400780db234a377a006c001059200346e891a51b92003c6d48ddf195e036c6e6867d1ba90036164809f1b92003c05d8da9001a373c8d28caf1b9a04bc63e8f44801b003c05487a31bc6076c10e800d1baa14940a1400d801e02a404a87490a4a3792000c0011ba200346e48da9002204a40978dd71b9a0b6c36540119b9200840a080011ba2037c0088dd5001e32bc00785870fba3792010c0011ba2037c6e4800f017636a40268ef1000600d47878dcf0592015a000c00d1b5237240008dd7025e37341a48052800300346e4800f017636a403083350002186404986071b9a05fc7cd84b30355000600780bb1b52015409380010041024e1a48dd680c30034029c00f015202541974021804237546e48d971b5100860068dc9001e02ec6d480d71b9a05fc7838dd705920d1c008806300c23212008cdc9001e035c6e6817f0176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c237801305270c2c2f24291a22e0cf2129c1a300260c2c12982910526148425388da856f12c445f429386160a441298013094e1eca148c4b304a7037c009830b04a6209425687b484af12ac45d42538616037c07d88448487222c07d87fa8347004c18580df166905460a88870833712dc440418b867a3fbc3754141909a12dc4c9413f89522362095c5351dc504861e783c681bf11d406f411b817a340206fc013061611cc23480df023604ac08f813f02421ecc25487b0827f236425488ce82432ca42d985c30dd23b6424f863b0c021244090412b8236037c239846900260c2c095813f0fce12a43f2413f833a04fc0a084a9148d05060ce84ad07ca2a0a09fca7d07ca2912095c12b033a03ec2248b28825704ac02a81010c0a18ec09f881a825712dc410911b0ffd046e2348013023612dc2568c02823711a4009830b0236047e43484a910cd046e239830b08d2004c46884a911b21ecc4488141023e0baa06fc46908e6004c18583070236037c234812a82370c1c185818b01bf2284254889e80270c2c183847b002611a406f811b0336229c452888910c61ebc15a82532071066e234812b031712dc4058a5316022dc407d911a825712dc5b9411b88ea004a06fc01308ea11a4251813b098e0c2c24680df0236066c095818b0fda18ec302412b81fa03ec0958a7e8337090c0cd860501fe18ec468411b81be004c23a84710616128c09d84c7091a046c1218257033721c4430870b0e123b4c18a860107ca1bc474684250336068c330831704e6403a12bc30b0026128c09d847501be11ec23484710236177412b88d1113622d415a82eb093e16dc33d86750cb6221c3228f950de223c418085c51fa20c3429485c911d5095e76990390c761ba42cd82b1111e222c2ca8463071611dc790889484871eec3d5863b0f59046e23484a30276046c0c584b7104618ec3ff418b896e1f9208dc469023604ac0a8c4b714fd04ae0ce83e50c7d046e0ce8469096e046c76983e50cf240e43788a9d0562198419e8745061a18e208dc4a107b22ccc175818b093e164c33d865b1832194c37885510b0a171206fc30b08f6004c234847508e2128c18380df02361d1417c812a80ab015443780fd01f629f2095c11702563f8c19c819505c614947058d4500a9046e08b832b05e62c24703803900ab20843dc81010fd500e67038e1d025a36e2009c4a3061611ec01c846b0026015206fc8f3096e306a009c30b007211e42358307038e04ec23d824310560be408b80130fda380a01cc03909420c2c1be842d02760c1c67385dd0ba6046c294851701be0ac486482570b8a1ba476c8151058603d414882930c7618f40d98fc08527224c8b681b3163e12cc446429181ea0c2c7fe81b30d0d0546344864d02a229248738a5484af11ec18583071aa601520a7c4b11351046e1858745007204ec23d8307023618e4095830d05f211bc0a781e5932a12bc4d4414f829e0794121c63d112620ec31d891e83cb158c4dc414f9d1a015208dc30b09423f0401c85dd0ba61d14225837d19ce3f8c07890c90aea02cc053808502363efc250411b860e177c08d412b8bba174c203411b882e0ab4893825e81bf0df421680df0a2e167c171403989423f0401c819101660c1c185832b094210b423d85df023611ac1e483b308f20f342c0811705e6105c6a28257001e1a5a08dc30b0072053c0c884a106fa10b409d847b0bba174c3a2812b0a2e0afc754811b03ca2a241218a8b1472186c524424386161a44185830702a10796183830b08f6079208dc30b060e461c15b82f1023635b2095c30b0e8a0c1c01c814f09420df409d847b19ce177c095824303cb07941488b45188230a41e9829317090a4622b8b3b16fa18ec61541e585220cc40f28b4117062bbc88c8ec31d0d07968558ed30b661ba4176868901ea079429c865d1126028459e465d8c76186c5594331970230d459f88e322d60cc40ce8c0908de20a2148c48d0966115c44c8885114a23cc149829088af12cc22b85b70b861ba4344865d11364464453465d89663f24800888888af21cc443863b10e9090e183830b027611ec32689271da605443748a391492295434481a1861e44aa0a8c4b310c20a54431412b970e139487a91270a0d00e6250830b06fa11ec18385dd0ba604747f181510b56006c7e0845704861d1434a84e50e060c8c01c81a1149500e619584a10bb200e41788e791cee39247e94039865600e423783ad05e204aa2ecc535213904ae7328e610a6a299c1c58a7c80730fd419582f3038e122c095803888af17742e9830b1fc616ac0a8845704870f441214457860e0c2c2ec81c708f60bcc25083f5023a122c6a2803884870ecc1e6824308ad1766183830b0bb204ec23d846f0c7a0154449863b0d1d176622e830b027611ec18388930663117425b833100aa12bc31d88e486632294198887488f70c2c183846d08f611cc44985d90d5612dc31e84af11ca2384795865d093e19ec33a86531d123e54877813b094a0f6481546ab896e12bc43545d98bb21a8e43384b314f117662ec884109663f6a2ecc63d0bb22344464877d0f611766259881d0bb2302a32ec65d0c791a5e7318e590b0e399a348c4b310e11a1e343868f91a212cc6054687896e12bc4724683932212dc425467d896e212232ec3151125) (ReplayFast.packedGroup 6 0xe94583458185c2160416f4155a19200b42d5815501e516062c090d0828b0b7c0a282e4851b3b4c37886610dd21a2418a828d1c9a403a3becf99168d1dc666982608ebb06bc1b2470388ce44a425146c9895e1ad625a897e8d6316c423b409b828e026a350c4b1151518662d890b48c1f037c133446384c2118c13245d9896a261a2a9c37908cd0ff629a83fc892310c410b43fd8b7a04ac23883fd13410ffe257848113190ff62de812b095e11ac4c643cf958212bc55e43398e060f3c5c5427581020eaa131c46f05e9090e2b1904883c70c34176418b86161c6a04ac09512ed015e18e8f9500ae44aa04ac12b0316098c0f1824304ea0ae419c831d0efa1ba4344912b0276128c76c82b9012a12b40b082c314c10ce62db88b514d2366425980fb176a11fc40b427583c62b1c51988770caa0ffc07d847f0fe5090e5de8ac314ca0c74350813b09461e1a0f1ca99148616dc1598d9907fa11fc121418b825605640c5894303c624bc4bc8095863a0ae42db877d1a12363437486e70ade1a24744867f22923f2416982d10276062407381d70129087e55d84b11581078e1848bbd1586299418e86a10caa04ec07a8173094606fc5d384a7175d062e0ac821f0d921df437486e70d123a2433f81e3031616dc15c912b05fe0b4c168813b04ea061407381d7067202562518d8d225616dc631849114c240a404a43398b6e29a45ab8d99212e2b9c07a89fb033205220c5c77d0dd21a245638a33031640a432a8fe70332272c07a813b0291078e3be86e70cfe3a2410f87711532290c58c8afd03c616dc84a90511b1a3314573860b0ada4182176c5f1037e0032136c1ef0eb9098e1318b17158a2f2418e85bb04da2eac3d1865f00c109b62548ba084c71ac4136826317462af4455915914be0c7435081610ca9098e13686b10f361ad43d382ed0bb214bc13142ed84da1e520e0c5f1038109b6358815904da2e8c5ce8abd22b2297c18e86eb0d42425481486551a1236343748189092207c4071856f0ac61a2404a426d8d62154c49783390a6a09b2131c31d057216cc2e182ed0c1e1ba437380ff0d1219fc131905084db09b430c86ea8d5b19b482843398aa614d419c45538d6209b4561831d0d5a3a342b185528d5b2b0c532831d0caa1a8436480f501fe04ec1848ff1102909b65de8ac704da29a42db82b91b32425c07a80ff095e12d44fd8817176a1ab45cb46b1962a2c3c54c8a4316321ac42dd82b31d2e12dc6cc89db095e12d444580f501fe2c4c5868c7503721fea3d1c70118c62f123cac7950f4616cc37586e71d121eac55e831d18c62e7a3d5c7a7063a1bac3738e890b66318c25b88b28f4f12dc43b47a397461e6e25b88b48f2b2c3c25b888a8d2b158c34a468f8dfa318a19cc3390d1e1e6c18e879517451e6e2db85bf0dd21a24895879b17462e643cec49118f51e6e2db85bf0dce3a243ca84a918c62ea23cac4a917591e1e7de8ba684db09b45de477d8b821bac2db8ac686732af42548abe83172b1c562818b1555087e19c8aab0672087c57e433986720c3c4968ac68477334c11d44dd8b623a621bfc4dd0b6a0dfa3b5c1a51e6d1d761c18cbe87ff21dc2598ac087fb222c2598b1287f70fec25c84b3171d0fee45784b111510fde1fe83ff07f60fdc6fa43ff9cd20ffc6fb43fd9bf239bc1fe8e6a8cef19dc0bb472f8e5e245a3acc61122650f861f08d728e933f2c76281ef0e8f03d438b473b87063b5459c4735a1760eaa397c1f511f91c7e5c784ab17491c5e63a8fd50b911c2e53184b114b91c2674a89248d2f0c2c34b46c9962a2eec5a98ac30d922992358c6b1162d1c160ca90468e0712dc25a88a8833b067407d8d4c8dbb02d4897876a8d970cec11282970e0d1b2618785b7056a3664350860b15ce03d409d829b033205244fa46bd8aba3eaa35cc4a912d91ad625b88b08d6314d458a46ad837231d234bc55d010e099a34ac60d221a1632347cb0f09522c42343cba121262eea33cc29b11f919de879817881af035c7924217842e149a32ec2b301ea366231fc535212d18f62f883091ed918ee07f82ea8c730bd41b0461b8ac241922f2c2990a5e1792302c55b1521180618790cd1d0517962da856107950a4e15982928b930c2c043855d04d1145626e85148b3f15842c5459b837642922cac04920d115962b284350b15115e22b858a8b0313a40ed85088aeb403448f4553a03e3ec461e412b82562f1c4bb45518482379a29ec1b9029103262ae80c88a2f243414d896488f7170437486d1079609042a944638086080a217c4b11ffd08c60eb82750461000602c842f00660002053c0a7016a115222bc3f70aa1112e7438e8b1f05060e0c1818d1c2d101e76f852687cb24142578900862f1e1c18b43d3a0f624a21e7c4b9096a22aa1e4c905096223fa1bac0db08a90dce1ba83728663021c2ae8fb4852304ec14840df8616004e00980df03462a0406f801306160cc2181c22506050f1e187867703410cc623685e4852716dc6cc42539f12127a0d1c33104a6068c24f865b0de240dc009830b078e0a4c259846b094e22b21e3c0df00260c2c2f2846b115e12b45d2433d8b2e344a19cc92d16310cc6185801301be3092129c0df00260c2c61280df00260c1c18582531a550c0629e8d8285e70c540c542938026037c149425381be)) (q (ReplayFast.packedGroup 6 0x1edc1ff87b28f6f03cc24287b3826e14d42de898d18e21eb43e843ff87fe26823d5c4af13411b2618e8c628c5f207c25b87b68897158c22541378fee04da0d1cd47123d04de07981370e26068c0a2c6c9131612c44bd413781e6068c0a2813707361eaa19ccc1916662dcc6cf8a10834703cc23581a283572464255891c834703cc24280f303461c4c272862f0b6e01fc29485bd05ea06ac2e186f10cc20ce40f785c705521ecc48d8901142a1f2c3fc8d85026236d23d9c4b50f921eb448c43399ab243b43d941a381e6068c2358338834705143d6848503451eae3f98d8483571c4c18481bf0c7a1eac6c181ab18fe05e489980ed02311eae87886ab055f0954157462f8c5e1fac23e80f28cfb1ee425c87aa8c5f18bc19c852f0cf918be079862f0e2612423fcc90102c6256a317c5350c5d1fde23580f28fd703cc23587ea8fe703d423347eb81e61fac45b47f1894e22ea3f7c7ef119a12d446047ef896e12e45e847ed908e12e44c047eb8fd61c4c09b47eb8a6a188a3f4c56318751f9e5be84af16d51e8e3d18b068e171c2c6ac8ff88fcb367c5a047c7968212c459347b195a612d456f47a78f4e2b3425a8ad68f5f2bac2578ada8f4f12c42578ac88e171c2c25984b915991e6e3cd88d1096a23123cdc4b709722f5238fc7af15ae12cc43d442f885e25fc259883e8e1721e4258887e8c47232c311461d930612e4425421f8f6220ec4c540f3843e03ca1c8c39f0721177e25584b1183d101e3cd8260843f087c29d807f0b7a14a404a84e50b8e07bc3e3904481a3034413242eb8b7a025210fc21f08d21e9a10fc53b0b7a01fc17585290f4e02543f2861d0b9a16f404a87e5043e13942d88ef722ea130c15f8ea91b06177c20342eb8f4e11a4175461d8c3a1c7a203c5bd012a1f9438585b70fca13942d890051ab203d40f784671b0641ac2e88ef701e20afc7e0840709423f3c64a42eb8a7614a43d3807f0b7a02543f283fa80a71574029428985d6170c07a86e902e61a2414447e589ca154a3e9c4b9095a2b2a3dcc8d5095622f23d5c4ad17b11e9e3d584e50f4e14a4822853b0fa6171a3d3c7a70a7625aa3d3d0450f561e9c29d8529096a1ee42db8d590b8607bc37486f11b061a24330855913e62d3c3008b0c8fbb011487b47bb8816127410e47b980fe24ba3d3c7b90f5613942d785290a761e9c3e987bb0a0a12a453085cd043a12bc82147bba2e61eea3e9c1ef0f8f01fc6ac892e8f4f01fc0f790451ab21e9a3ddc4b514b91ee63d585291b06156429d807f096a2e4c5cb8abb0ac63a3418e8b0c8f6b24fc6ac89288f67246c6ac89328f6312dc25788448f5f12dc7f0472d84521cb23d6c5b7056634f23d5c5bd02551e36394852908ca04240e94705896a12ac50346bf861634c235cc39522e5055667081548d57010c02381788d471aac351461d8962129c29d8b8c8aab042408881d28aa70e7c8b943918a521564628914502121eaa1aac22922ae1e342aa421d8be23a6203fc07f08d2087219cc52f131d087610e80f308e201fa10ec07f08e20d541fe807f0b7a0e4410e82f90be2154c2ef85590ab60ce40df90f118b213622a9c07f072216f410e82f90be20d541fe84e50a52141c025855320ae07fc30e83070c6b1734698455386aa0ff429484e50a0e012c2d78729072a432423b861c843b0ff427285290aa645cc10e455386aa0ff427285af06ee154a30ec53b0d7225aa2a9c7290096089c85a439188ea01fa1aac3fd0a5241746c185d109ca16bc394835503560e4485a435586aa0ff219cc53b06711246248897b09722102248c4b7096a20fa1aac559043b14ec4b584b512d10516297892280ff01fc079846b0289068e29787d282ab08741418260828b01fc09bc52f0243268c257898e81e714ec4b9407f876604841fe81a300fe16bc29484e50b8e07f4394855b16ce42d48748507073e0fb400a90f5005a4324232815501e61c141db84f91f4a08b4293407f8b7a122c09083fd0a5213942e381fd0ab6141c87a823f0b5e0b24394807f026a04dc1aa85f50ae617e430e856b076a095412881450e0e05521aac52909ca171c0fe90f50b5e1ca485f8205876a00b203fc12107fa14a427285c703fa156c283807f0e521afc10285a70b9a0b7c75a8cf9045a09541da84130289081629483fd09ca04842e3872903fa156c28390f50b5e42fc016839506a904861fe84e50b5e1ca429487ad0c6a288c09085530096081424890b48aa716bc39485290a0e17442a9412182421b5e2de848a86830d0436b47ad87fa139439485290a1241742e887ad065f0e5c19747ad87fa139429487ad0a110486237812107fa1eb62ac83558a762e6a197c4e5074a1862090c3fd0a52360c27285070242288c0a2c04b19a104861fe85291b0618d439483fd0b5e14a427285071b06012c1ca90c9005a085c21885aa80ff0ff427285bd06aa156c090852909ca171c0fe855b0a0e43d421485af0e52029c226837508aa102c1cf839501b24324016848b015201fc197814480ff02a403f82e7011203bc09c435587fa0ecc294844d0ab2360c2729173009607fc10b87dd06a91e563ca87ab8a522d9c2d787290a0e16942a9409b813600523d1c10908cd0ade15b88df09722f8215bc4b3056d1e6e7e382648b0316a42c047958e5214a428785090f0f) (ReplayFast.packedGroup 6 0x301a249c4af17c5112e19c85b7001e03cc24981b908960ce4007846f16de12d45b044938672003c2378b6f095e2dfa225c49518e90ce619c8475001d0ce6007846f08961ffc2db80f30b821b9c74486e90d120ce483384af09250ce62db80f30b821b9c74486e90d12419c19c444b8c46003c225846f0aba037c2db87ff01e6170437886610dce3a243748689101a419c25b88710fca226a406c5b70b821b9c74490671329188e3ff844b001e188c237880d08ea037c2e68d310b7a17ca406c5b701e6170437886610dd23b643a486e71d1220348338a7e901b419c84c4623901a1ffc079800f08ea188a406c44b0ffe003c07985b70b821bc433086e91db21d24407846f08ea20ea3f2c7e51d411a8e035806704cd188e23786a3101a188a41dca7b095e2a1a407c5c10dd21b4436387ea8fff003c23a800f08de0392064c38301911fae26f8fe510563462225c00f08ea003c23787eb0896418a3f5c00f08de1fac25784b516b91fae8718b688fcb07bc7e2476b8fd62fec84047378b7a1522386c865095621a2372c5630e1919762ac8d7f2289195e18e8f3a8c671b9431944958cba2492007c00f1276003c3ea8495001e03cc2db85bf0dd23b644928d271095125624a865701e616dc2df86f10cc21ba43448ed9001e2494300cfcb121618044a84495801e125449246b7865635a224ac65701e616dc2df86e91db21bc433087490b7a0bdc0078f8d13223b1407a830b0929195e4b1800f81e6003c49f87371e7518be49a84af126500fe2728ef6801f00fc007844b0fb1003e01f80f3101e003c79d44378a0635ca01fc437089600fc07985b70b7e1ba476c89951f1a24a221bc0f3086e296c79d831d148110de01f80f30b6e16fc3748ed91f1a2dcc85b8f3a87ff247c257891a81cb257c257895a81af172406b8696807f11a4072876b0b6e03cc2df803f01ca1ba476c8ec501ea31442de82f708ce0e6c6a290af086d0396234803f01e616dc2df86e91db224544af8ec5096203d46288958807f00fc1ff80e50c0618ba1ffc0e501e600fc2db85bf0dd23b644318656807f03cc2db85bf0dce3a2401f83ff01ca00fc301c0f30b6e16fc3748ed9131a3e3449041a194fe067e25a8a7481cb11a4072403f833e039407985b70b7e1ba43448ed908d21adc2db85bf0dd21b44363874b1a321b9c33f86891db200fc433419f81ca067c23481a0833f03cc07285b70b7e1ba4363874b070634640f784df0da2180c27085b70b7e1ba436387ff08fa1f92072c5bd01e60bdc072819e900f11ac2a5419f838e067c718873b87a2152a072c5bd05ee201c43982eb091603942de80f30a96122c41d844d034639cc39d843d10c121ce40380f30b6e16fc37486891db211ac0a286b78d6e20ee2db85bf0de2198437486d11db21d2441d8920900f03cc40341a183422daa403c5b70b7e1ba436386030da2258441d88068d6f1adc4398f8d1202367c4a3487391ea367c489486f98a20304396c11102122c1a35bc7c30e5a1ef221bcd4503321adc79b8437018521b662880c1022204243958b068ed7244c3df876b123d21ae6b990dd006d219e876891a90c70b543e58d27108120362db85bf0dd21b1c68c874b0da21b9c33f86891db200fe7e682d5007d201e3f2846b0fff256c25a89588fcb256439089568c0725843c58d1887c30f842e445ff895e45da18fc31f0b15155e5e884b1180d125623480f30b6e16fc3748689100e066479b8fa90f8d124e3f28a1e88b727ac5b6820d16010dc621e859e85ab3a1c37385b70566207a0d0c0f30b6e16fc3748ed9101a3e3452b40e581e616dc2df86f10cc21ba434480e508d20bac0d087df1b3e20120d0c0f303421ffc4f141a18e5a0c3c7658a1881cb03cc2db85bf0dd21a2439d855708d203944e18d9f1491039607985b70b7e1bc433081a51e6e0cfc14d89c0807f00fc55484df0b6e0acc76281f116720b541b880e50c0617fc333845b0926125484d8a21034209e480a4861889630aa428cbd109562ffa424ca3715b2425c4e7483ba106137c7f2882b83de0e0c27047d38fa621e4255887c8dbb02cc36e47f18fe222e22cdc3070b351f6e1dd87da842f1ae45c3417189da085a099c13302e1130e01484c28d73139c35c47e38ba61744314c2690c52099a109c0c7042513060c484c0846b0fd411a409f8b6e027a037c29700dd001e0c480068fb70f0c8b04277818e33c20ecc27703b1155e3ed8d9f0fc5138634b85571e010e161c284e109e5201e0b9813b03423514403473b8b8a1ba476c86c709be1cec3a5482981e62a9449247f58fea03ec4404823895a29aa1f7c01f010a01247da411d89420fbc05a811d0945208637586950ddd1c0e05a8702903f137c7f2845f0b3920762e68ce72119206e61984af1831205e60884af1855202e40584b7095221f2405cad5095a21ea400cad9095e2ba23ffc5b70b7e1bbc306872d1d0a10f459d47fb8536403a3fcc3151e751fde82a8fec8fd72fec60247b9912e12dc59747b7910612dc56d47b3939e12dc428452f837e43dc076913287fb42cc631413795b628dc4e79157153903ce297813700fe24e403f81370f6603cc1fe847d0e2624cc25a89308f6714bc09b807f127201fc09b87f707fa03cc38987a6826f03cc235813687ff20b44069067105d04de09b853501e6))) (q (q (ReplayFast.packedGroup 6 0x89a319c0f302fe21cc12186a90f4e18cc00783090f6217143748ed90d12127c07a905b02761f1c2588acf22ae27323e3caeb22ae27423d8ca9b09622a823d3ca35096228e2354c469048705fc12187a684fb275478b89d6848705fc439800f061217c40df80f30f623c5c42a417f82fe1dbc12188730986003c185863522f605fc26580970d52383c1cb802d073603cc18586350ab60c2c13e84b11306261c32b8944848705fc3b7817f01e616dc2e086ef0c1a1ba434484a30276220c3fd89510f8e2514121894a8ff73f2455689bb0452243a354c17f0289108e4c584a9132d0f6e2588944833f245447a89130ff624a20bfc8730b6e03cc2d785bf0dce19fc0cf855b10f6003c86d81bf0eae169400a80970b8e0c347db8c9d07b60acc828822702a617ec2fc82d3068e1aa4032842302fe08ac28880ca90f721ec0cfc469033d21864928f171251067e07985b70b7e21cc00783090be206fc374819f0d123b6476280f502e604ec8728fc90bb221820cfc92510f23c5c0cf488392260184494487f812e1cb63968466879721fc4ff427d8b6e335c130829704fa2f9c58f865717c509f665a83cb04fa10e42b18bb090ff12c425389fc8997156c2748b070102132a43dc8730b9a156c2d78757001d21de50684af14350f6e2ad8925061203cc2d785f1037e087442f90db10ee00542e0830d0dce054c74483db18c629d243ccf1714fd21de78b8a8490e721cc2484875897220da439c469085d21a62ad826890cb049408e466f8992162a13ecbb508722f9a08dc66f023501c613e807090c728145b28bf10c362fd2428caff13ba3b94832445b8b8a1b9c74486ef0c1a1ba4368885108b51c7627d871d160d218649989951202251c03a899090bf17c4352407b80f63dea38ec06b0e52019c38e485980d6019c05280af19fd1c76002871c813302647b8823090af0e5432e46fb9d521bea157c2b922a9010e02182ae8edf1dbc83f485595b612d456747a39c5a38640978db08edf129c258897c887f10fc25684b713111c0e2c282488d0f1c0c2504387870e1a1a1bdc6d506f613ba387c76f0f45049e5e784a9024d167e2cf895d0e1d116e22d8b6e90a31e5c83289df1416429c50844358b1610cc21a4849909212dc2568a069093215c25488588ec712bc59d44c181ce130208ac465022a1d8a421cfbf08291c0e81287031e3520ae3cb84af185e20ac40d47978f2e158c6094797982a30621c3c843070e303a09fc13f180212b4467438b8f2e42dc18a831915390e1e1c3838b17d5210e1c4838b17a510ee73f843a907712b42598bd6905715a461647e98ac21fa2414c35f2265208e6df8e31025e388240cd011118615c47fe42cf8b9a174400a914b059d203e2a5880e8ed31da455d47678a961d9a409c1bf0bf22044176822b1f6e17da408c17f0be9203e09584c4901b102c05390ea8fff19a420747f7887a10e44bf47f39c6a370c0978e2486db2efc1b6443b972a10ec5d947e5897220f23d1c8110876204a3b7c43d087220623b4c43b15811d9e1de80948ec701241d642cf882e0b3a08ac029003e04520e2c0a9016607121e0c0db0edd0ef61e0876307860ef46dd47639b7e0efc7364761887210f4566413f896e04fa3a9c56111dd1d2605b8f8e878339cc6de83c11cd50d961b5836518d60a143a9471f853623fa386cb070c3118ce1d28b0a8c171cac1cf87a28bbf177c5ed84a717c1180625884ab0972234a2ffc70d0972208a2b7c56f097244da2b7c855095a27f208fc11f096e12b453b443f908612a442044358d8e1b443a5906d2135095e256825687c3323475c90b4879f172434b828121890ce68968bcc8627053401641f38b921c1c6b9803703ba449c8518f9c82b743bc0ad849e82070ce4081893a801f0ce4081800f06263e0457c84c702b21d9c3b48ab5025203cc37586ef0de2183433083cf13aa419414d8e8502c615bc2b681f2879f040c0078313079e06e463a80f510510f3e18981030672003c56784b508fe2b6a189c3390206003c23787ae83e70334319860a8207003c23a8102826f273c25789d0821b21fc2568ae082070c4c300833901e617143748ed9021a040c09b84af0bfd04de51b8fd71539040e19c86010626043438f80f3001e0f3c3fb848d02b2171437486891db204a408184af1269040e4e78aaf146e2a7409b81f3056a127c11482ff01c6040a1e7c7f70e3e04a4185808719d20da41e781fd03f636bc01643cf8e3e05642e286f10cc21bbc30685c907c20a5c1cc8cb50b1a0f3c21a843f0ace10f455987630ec20cfc19d863383021b3a086c0f30672003c1cf810d020e07bc319810f147118ce259885f021f1fcc7ad41078e5631440608107021e2c1a086c10d18a117fe51c8fd715410c4e3a48339001e03cc23788011092137c2ff908a8207040c18986328e93180419c800f01e611bc2e286e90da21b1c38f880109be422c415874a8c030ce4007846f0f4d155e81e902e88972f7442843398672112c49285b701e617043748ed90de21984344860112c5124e2ab84b50925188e18e8cc4892b01ac0338cfa88970ce449282b3089616dc00780f31b3211bc42581011321112e19c85b701e6112c2e086e90de23b6433084950e92249224ac00f08ea0ce424a800f08de124c5e84495801e11bc19c84b1096a) (ReplayFast.packedGroup 6 0x3d487b817302763f9c18682ed04b22a4423e880e86030f2c0df85f103420c1c11f83350602115c25a831e88af3c5c4c84301879606fc2f881a1060e003c18084b5034510be35a898a879710bc0d0823f066a003c1e5849108b619f422b831e891f3464591445b88fa21943438554863f1bac3738e890dde18342d989830e4e1c9463185711e7a158c18f44578dd61bbc30686e90da216cc30e844b89be0dc47f243cb88fe124219cc33914ea1a8419c8a75096a11a453f4339801e16f46388339124a246437586e90d8e1d2c36884df0dde0f0630683718ac6115a19cc00f18da06840078a6f06e20ce418385f1037e3c5c4924371801e3fda180cf1717d1090e1a3825e83473c5c60641a184860c040d181a100fe425c48741a1834629d435081a304860c0423481a100fe425c1e541a38602090c03f837103463a5c47f846900fe3a5c25889048347068c23483718486003c03f83c08603003c180800f08d20dc219cc4b1150d090e0798243001e0c0419c8316883717644ca43fb884a13021e5ca05096a2842121c00f08d20f044ca890f1362261c49f8929071a090c1e4cd291a9d0f061b883c11d2e219a1e0c8ff096a24021b8c981096a26321b5d09714fd0ce61e48e9703450c5e48789b1212e24a2180c9a109622602006c3090019090e48789b11f9a24a2006c00d1a0e0d8a04bd07b14d1023e18486a4801f16f4007808f04860c5c18084e51c1e025c1cb8859219200fc6a982268603090c2728317012e156c18080df20ae1aec314431b861618d218bc31707c611a43b7431781e6023c1f185b916b2112c2b8829b0e0a1c7a16bd0dd0941090e047824301e60f8c86084ff20060c545ef42b7924a34fc5a5424388d211c415b808f01e616f4121855b1f4e156c16b830b1d7611d485c85810ced0b5e185855b094218d423a84d51f4e0b6462b81788487116c25a84a904862d642dc8bdd0ff22c72121c4b50b8a1b9c74486ef0c1a1ba4368886310a2090c19c90a716c10ade248846b0a12023c07982d70b7a17143738e890dde18341fd889d20223ff440c85df056e0dc42f28d410aca0a7c18d848f0f120c5a16bc50901e61714377860d07f63ff43729010851b20ec3f8424394022c84538828d16bd07062d2850c811f023c235808f08e20512093c20d1375032e2b488f0811f032c184808f001e03cc2de824306d6156c7d383a5072e0f0486d81c100ce432409382d7007d049e2d78549098a0d4c09341c18ab60a8c13381c10a9207aa1e0c55b1f4e0e5c1d285af0b9a130c67384cb21690dae0658243011e0dac00743a98036044433b436b87c60dac0698cdb161602321b5c6931aae16bc197836b1b5613e4166ccf505990dae3498d5719c644cc0dd834d1d920b8a197c30906b244cc0bc81090c210b5e00a8347044d090e2de80cb011e0a5c07982430ab63e9c19782d682730b9c0db8138865f156c18485af037e087442f849d002300440a34243811e0a5c079824305af124c2b890628487023c06583c117f107062ad830704ce01ac27280970b5e383c1cb90c920461ac486d81470485052643c89248197023c14b80f30b7a2064234808f052e03cc3f785710f35023e00785af011e1394439830905ae156c1308269012e34b404083a9072e408c86486b1204a052422680cb0382089c77b41c186ba0d2400a86048197144477b822b0bf6054c2fc85fd0c2e0194408841b019505261848757037e0bb40e090d905b243540a442d790e6003c047836b05ae16f427285af0f0a0cbc7d385d1047607b485f846702220812197c3a5072e139486486b1204a189419742d7861213942d7863d05da0b5c1e5839b8ba216aa1b5c08f10e60c2400785bd07363e9c2eb86190c661b5c1b5463390e616f4007808f07363e9c31986198ba218f417682d719e90e6e439800f0b5e16f41cd86190daf06dc24546198c321aee02283a986ee0ea230cc30902f20ddc882439b9d760e6a2efd0111e763ff22aac86508cd14262348490879717c42d785e110be436c31241ed857607b2047c00f0b7a023c35d83090796156c1308269010201ac43f83972192408c2a490f521b20b9227fd01b17be3d642ef43cb879616f4007854909fe175c09344ff8b7a1aec04783090a92003c37a86d70f0a13fc2aa43cb8d7616f4007808f0dea0c242a487850aaa0e9427f86d70a120d7438e84c3203629b45ef90c1079616cc14444ff8ba20e5c1d284ff0c311bd618485f10c7a343417682d70a921b5c37a85558aaa119a37ac5d10b5e13fc2d546bb8d7610ba36bc5af0a1216942f046bb88d2023a2b7d0db0029023e2de800f0ade1bd404785490dae0c240db86bb024d1bd6047800f0b7a18ce173848a8b0315247d3804521f515be04788b6824f1604284408f811e1d14176830d0b723dac093450f837e14bc3ac408f8b7a143c3a285af0ba2156c11d85490be215bc76e808f09b115be07980050add143e31987370a1d18ce00785af1d7612441cdc3090c7a06fc17681c120de0b5c85c8f150fba1bd20e0c2e70381090e1a1835305b905fe0df85f106120d92007c8730486003c31985bd02fe1f1c2ab80f302fe16f44398243001e0c2431987c70ab61e9c673887f0736128c3d885c502761ba43448aad044a098414b8cb50ec21da23e3c55b0b5e11bc3ab86a985ea)) (q (ReplayFast.packedGroup 6 0x2ff481644bf8f0e1cb2249c4fb0e5911ee86a906e88af1564809410191d60404547407980f2243a221c569187d04060808c10886b0aa4095854b1c81108e4d384b310990f7660b84af18610f564d384af13250f2e21184a71a91024e19480931ec50eb6421844c86d724940fa890a856f0adc3de435b857a0b82092c12507250c9e088859508cd0c7e61a84af18350c5e18483270eb9042e18481b702150b76226843b0006150473d428d8c020a3215bc1f50f7d0abe50f84af14210aae83c8a8a8547158c492429d80d6019c132427da1b2408c16e42598ac610d200cc019004a0eb487f42539db21a241bf417581063ce20a4c087061631d40a48174824f002c08140eb846e05e203cc9b7024e2552005c535001500c67d98610801705442de84f109fe00c42d8800b0aba01e423e80ea80f31714374827d04a60e0c363874b02a213fc01885b10016157404383091f0209640bb813b00f20d5c2e481ef197d096607a825884fb13fc0a8800b0b8a1ba43638c7501ea094c1c1874b04b33b64492849f12a1094e0a8803109fe002c6b98f01084e11ac1ba84550e0e17240548f288017054400581bf04a60e0c2e286e90d8e1d2c3738925054e130450d84a70925094e0188467001605440b784ff037e00c42358253082e10542138f6884a700c40a884ff001606fc235816f02d204440848497037616c42e88253211a45d41db8455199a1042129c151001606fc27f803108d619a413e818788523da20bfc4090f7503ae407821c801716f4005803102a211fc17a817e801700c400585c507061ba4363874b124a0a9c26089e504b22752005c15100620c5c27f8467021203d423584f105d60c241ea85b107ea05642e286e90dde1a24368860d06b6094c22b83cb056e0a8c2db829309be123440e89c914a20ac41b5843d0aca08a415582af0ace32d451082ff01d6061c14e800a84a71ba42d9831f04a50d6e344830d06b6115c151829309461d94528435b8b6611642b18252862f0f741c1835b062d0f76018846b09e216c42de854108861d241ee84c50b5645d41dc44438b7a2bdc0a884ff006211bc2df86ef0c1a119c07a86e904a60c2418f845720120a4c2eb859f15250f762d485a50e9246ba1eac11120f90c7e0a884ff0612158c1b543179afa1d2c18f847b14510a8e22b83cb0526129c542427d882205bc2334253924a0a9c12989e4829303b485c403182a20c2427f8031036e34540d7827d029216f424585c50dd20c5c1519109088610b401b4317810e13c438385c9044a07bc77d8ca302ee04ec36386891a3224943108aad1e9a2cba16ac50906f100c60a884ff04fa021c8998031032a282463587068063054427f827d010e157463a913301da0c242de84f100620b52105cfcf041612fc01b403198ea021c11f833502b200c216ad0f10232007431440318062152c05fc3d507ae35ca018c129026a38c47328dfb030202fc0188dbe84fb09f40a48151066a06dc18b82d508f60f7432b8136862f24947c090970fc2283431d89e484fb052413e8317061a3cec16ac3cb095e0b5218bc14902a209f427f830909e217141b58563062d0dae37486c70e960e0c377860d0da2426c2c5858d07b210cc14b840f0bae0d9a16ac36b142109f649284f90981042e085907c8293054427f85bd09e205240df8c750be22fe4223854b101e3a6c8488d74829305440df85f106120cd40a485c50dd23b6434482a70af23f5c1bf827d063a41ea0a4c151037e17c418485bd09e23c74492814906ca32f416a82f48af327941ee89e889ff02840f7909509fd14260158f5289ff02840f7870886ff127c1d08fe684b31bac373867f0dd21a242d9831d04b20dfc35686e087970f2c545425b84b643c222bc457147d13e64928e9710ed132e10080a085ab1214175415182a2040a118c469023d0586333823082a314d40b082d502a216dc27f415185aa05440b084cb09f2137c7f283830b821ba476c8ed50dc60acc27fcaef0966221a27cc2d502c2193216ac46902a305844ca84cb02a213e416a84b7126513e60b0884e89970584341892511e22be41598f81220611bc418415182c20542260d097145d115e84b89d682c31bac0b08457060e1bbc439855d0d2905864258161096626920b0c9251096115c18388730aba1bac3748ed90be212dc25684c11d8a058403c8053132113063db914d15c9115e22b83350dd61b9c74486e90b6612b423d849309be3f941c183dd0d921ecc88889be87bb1bac37486c71a32137c377860d0da227042b18571210e07c41ee858a8927279450b805713a911ee37586e90d8e3a5c49284df1a32116e2d9856308f5115e37586e90d8e13c42bc8d19124a425c42d410d821a12cc253887c885f1ba43788ed90d1219840ad42598b823f9426f825888372a1c41388dd1a4e2ba21e5d097143d07b627681ec84af129c12b433982221e3218fc74b1afa31120d0cea705c9053e15982b51255028607980a10342053c4c341a188d2068212cc6e90dce0e0c88841a18836028619c81a1047e0cd4007825907960284258831e81431bac3748ed9085e252c24f89a501ea02821e5c6eb0dce3a24377860d134212c45f483018ac619bc6bb425987961bac37486891db20ce40d08307001e16f42f881bf0602096478b895084b306fc2f88307093e) (q (ReplayFast.packedGroup 6 0x87c0a283e5014a04dc825800b0ed50186028821f028a0f94052813700c2205c005831e80c304dc0288061001618742dd83dd04d60c74251813b1f92197c09ec70118c50186028821f028a0f940528137210a200407985b30b7e1ba434480610ec62cb209bc3e5028a014427d83ca80a301440a240d782ee08947cb405181ae0f540c480d700a204f409b81ad026e039410f85c9052e05820c4c0d7134e035c0288189160a2da409e813714aa2dfc6bc84611a7d06264a580d7031201420d6c1ef0c49062610f8137035a062454541ad86161bac17983150dd21bc40cc86890cc21c6c0d7833a827b087c01481370fce421409e8b3b035a2a1a0d7c29702760c0c38341ad843e062615a85c51a7e3c3435086f0827b12bc10f8029210a1f9c09b813d0b8a1bc43308717165a03d469f8a7a827b087c01484af026e04f453d4161996a0526267900a827b07bc10f8029210a2cb415a8f0c826f03cc1ea410b893e19d47ca82b506161a5c2e48225052e0c147ab813b03321c6a082c30f0521014606b810500a227bc1578315021604dc2cf856310ed042e1648102820b283c2578a1c81af0f9410f83cb028a339c043810500523bec28480d7005a012c2ae830b0d5605d406c83ad042a052c24481ca81af087c0a2802919ce041428480d70b5a00740f090e90c5d04162e685ad079d035e10f81450b9a16b41e7821f19ce035c014830b0a123bec4a58105005a0854355813b03320f1c0724105843e035c0f7894b03ba1c1c14b80e50db2247a06bc4af128e039425782c90716087c148891a81232b7c2578aee8113020c143820a810717241ef870680e3020c1d1841480a3277c25789e080770e8c87440379082246c07d87ca80231694014855b0022171c28380371fea102c11586170b12131201bc5cd1d6a026a008c5cd002200dc2818251011100de00890230052174c2e685a70b4a0fd42ad823f07360e641ca91310bf617f4028803704d215ac0a3803b08023ddc30f861703f2062403840378816093c30b822b0b0e3ac40fc40118b4a31342e985cd0052156c01b8267012200441f340378b9a140c01b80899d6a1ff201bc50300520fd411f8ff5006e3bb400a86092262048c0a9861f1f8608b41b7821b027a17f4357854f02c100de2ad85cd0a063ad42074031902217e2010c0210d6500a62d7830b010e02940148c750e3603b40188e9b0636115c87090d5016602d4167823d0acd00c60148c7506161c6c0768069014a021c01885cf005231d4185871b01da01a404385af006e18d41ca83691e021e7c54f8c94806f172414085cf0b5e4312018c6970e0e18d43c083690c2100a605280870616156c01481ad006e3cc46b984130c420e54044817701ae07ec31a814d00623e7405b8ffb0e0d0226014855b006e35cc1ca8621020a042a01bc029037233a40528037011200dc01481b919d243d410b8029006e06b405280870616156c2d7810502ee053407886290b2a0cc474e80150a0216aa044c0d7010e0c2c28186351b5e0cc201bc029036a06e4043855b0d720e540a44029806e02240158029003e134c4354089806e021c185855b0b5e022422284d70bd2434a044c0870ab6104c01b8621035e02dc2d7830b014a1804383808909aa0fe20d7c1bd03620c2c2ad89d9214618d45954149817e0eb201bc0a5215e00dc04385af029217cc74d8e3b1dde0b3c35c80bf0bbd052605290af006e052435c81ae806f00dc06c86ac835f33a408580a5215e1ad20a4c0a50a7e3da421b80d68217029431a80d6814b06bc08585031e0235cc21380a5037e02fc7b4403180620da418940a5821606bc2818f01014a0c2c63a871b01da0df431a410b835e02942d780870616156c34b85c909f206ec63a871b01da05240858b070a1a0e641ca849d005a087435e81e90a922074308880d153e104a0a4c30b010e052427f853283770c2c2ad85af036e0d5c2d285a70fc643541cd8027217205da0d7c1af014b01b405280b11a1a1ab20d7c6b90616085c0d78c7501da1c6a0d7c5af0ab606bc0dd870706ae44242168f26837706ec04386b9042e14bc2ad81eb016e1ab435ad0a31dd51ab601b8f0107321152350c1ef0cc21d1a148c29101ea127c33a8ed91f2a1a6c36586e08523021c1858c7502ee0664148452d8a8611ee4d58e78873716bc1cd850c86d70dac3a6872e84b73bec355825b08f6080a12dc25b040114562da85150a591a7600e91388d2b1aac0ff46938d263d3a15cc2b505722442343c5bd10ae003a33ec1ef206a3d6a33bc0c10aa607bc29490a886330acc18c869c8cdf07bc05046438452190c24f43fd80fe3a5a168c5bb07fa0b42326c0f30ae115e62bc896082b7198432d865f02b518d60fe81fb005906862d481a081470744051915a8c67012c02286288c4b4254384462180ce01b4209461d95ba12bc57646198be22cda300c0b7191106460bc819102ed17963d484b70f95177e8578f688bb319640c280e71e6916e61cf91448b3f01fc22c459596f6405c132458199ba09922bcc29b120d159e37687068acb1ef414d87c4871f0c2c1c745338ab618a210bd0f5005a07f410b44ff8ab613a40fd850c81a3034420344fb8b9a1af20c8c19105f913e61cf887e899314cc2648d40820f041c00743558dd61ba436886890ac60d52260c5cd0b62) (ReplayFast.packedGroup 6 0x52a0dec7d70fb23b4c377860d0dd21b1c3df81bb0fa211ac0be8539212a052c3ea87210f92157412c41bb837611a43e581bd096a1f220dec7d5037a1f5c0dd87d91ea2193474685e5052e0c3401482ed0ac906f623981bb800e11b43eb80070f9e06f40f781bb09621f220ddc7d7000e1efc0f086e91db206ea0f2c1ef01ea314400741e18b8617142db807f0f8106f600785b9073a11ac2a441bb9e260e7c2358e00836f14d42c5407b861601ea0c2c185226906d6409863c83630eec3ff417d836205940be41b188e605f60d889690fca245c0db81ef036225a44ba897701e606d43919095096a12ac049896b12da043c2618979072e193431a817c836f06c44b4897512ee03cc0da8103001e024c4bc84df0b6604e47f286e90dde1b441e041b5922e25dc0d880a103de250c07990a912f106c60d881b5036e0c1c0148011107a1864259896e836f25dc47e80f3122e25dc84b8093036e001c1cf865d03de043a0dbc1b5122e25dc84b809312f216bc2ac89430be2245c32a80f518a225ac25b84a9107a023c4b641b592ee03cc48b897712f21bac4ab81b5107a10bc4a141b592f206d401481b0836b25dc0be80f30ae225d20d8c09309e225e44bb812b012a1bac37486ef0c1a245c1fe88fd0aba09644ba40cf9fae444c0f784db03110086067841d004104e603f86ea812706dc09c8093177504e65de85b3036a2b0c03f81b7173a06c45a98a65162a195431d80f51dce04e440a41b788d22ebc5de81b5158611b45dd85b300fe17043738e890dde18341808bb8836b06dc5d782c905d606d20dbc4c7000e0b24175846d177506c60db81b1162906de04a816508e602520d8cbb903622ef42b18121036b11cc5dd41b1975e29945de8b15056a0c5425988b109622e4414889f5029a2ee20d7c31d029906b603f85c483530f442a4417d8cf2255a04ec09d02f902f6241800680e715845164001817a01cc00041898182003a0bac46d01250596236800682c3011c89e415f922223dc0fa893682970adc3e84149a27e390a0a2c46f024900ee2b1855d007504f62a9839f0e561cb209bc5631bd5010602080ed02da044a06bc30b010e035c34b4121862a167a062c2a90402048409e80c5026a04dc84b81450536245209bc135018a048409e909511e904d60628121027a1e2c09a829b026e15d42e286e908e211a4363836b120104de263878b026a0a6c062813d01d2152c397843d095e240423782f9056e39cc0d285df1c6104d6090813d196a1e2c1548135029215d209ac47108ea152c17c8e5a818b15e409e82a9018a0be439d8e5a818b15e409e82a9018a396c23c854a818b04a42bc8121027a1714378866102961e2c19f82a905e20b2409b854b026a381470d8db7042203147aa8651196a059426781a8826f0eec09485c50de2198419f8e5703021bbc30686e90cc632d42c684cf083e09fc0af8c530e62033409b415f819a1d3c3a88137826e08ca0a5c57904020aa40a2ce3f230210d209ec0f3024104de367864109721102090c517040244fc15484351c7e0be424282a90402145c89f8e3f05f210d4240800681d311ac00340058e52019c0358ce3000a1d52072c0df10d102962388006813b15a42b189b2812711cc00340918852057a041c247023501e61fa83a680e333bc16a4061a03a00f2028ccbb1972178201dc4df010e0ec42198092800f052c10f8051007605640f280e5062a0a6c19d869b0d3e1a6433186890da2183474481370452158c62a902b01ba092c641858f01d2001a01dc1450076020c030807f00a20ffc84b809c8077018403c871309ca087c1e585af19ce0c24028823f0076288c03883e921d23cc47b486aa80e3014411f821f144613942ac85af19ce01c4874403b879601e427287130ab216bc0308ce701061434343803a80c3020c07983cb00a202940908061027a0d54048412180a2020c2db85c10dd21a240a58075024102960b0808301e6029440d8d090f5d058609b85630122052c090c0830556087c18480510b6e0a240db87d90c76265203cc08300f2052c090908903c901e6317808300fe014411f814b024216d42e086e90dde1b9c368860d1d1201e410684c91349053611480dc8107020c1ff413d947212bc51b408381060f5410f83cb0b9a16bc18485ef07f20512041c083013903762b182ff040e197c2c9813c813b1eac4c64083843e0c241e585cd010631941ea408387aa01440fa814b056a04dc1148083061a1b7a041c05104520f2c0fa809d052e03740418f430cf604ec32987791441052e4a584af128d027615a805103ea02741244137932212bc4d240a5965e12bc59e408380a207d41748fd71f9a018654e84af154101461e5821f00c201440a283e50aba029409b8ce7029a17540b082e702961c1c2e480832046077410181750312138c41589ab1b4906262d091528297021c2ae8309054a0d6438d90f1029612841f48b2a82c3021c2ae8309062e05843c7910882c33cb41b1414d99ce087c03080510b9a05141f280870aba029418486a502c206242d483cf1d5209f4383882906ae12840a686ab07c20e020c4c1450f1e087c02883e5028a157404380610b9a0c24352816119ce0224052813709420fac86390e9079e44240ba87072046454c271882b08f50586173835306ba0e3a030c06100a2))))) (q (q (q (ReplayFast.packedGroup 6 0xeac86985cd1d6a002423782c9046e17d43138573044e187c070806505b60634210809b0bfa051c128840b1b6608ac7a38672804b11bc235803108ce019c010846d003e009440785231ded0096033802500921444010846d01be007c01884690b620ed4022855d03661a8c045822706b63afa045c55d101e0d04172404581420eac022844d025610ec0988e4b1c8a39740518dfc80930094010846d006211a4024855d08ce04cc17c812b1c1a39cc6df870f025a3882024c46d006211a470080df00ce007c010846d0b62012413480450116173c64683ab0b92081a045d0c30bc1012606f80210b62022c1a78049028e1782024c067003e173c77b85230091022e012806708d200842d8860f0502022c862404980924452045c60f0b4a17343f190230a4e1b5475a850b082501c613a846680cf008423685470062008400f80df0b62019c2ae839300e23bdc2778cd303ce098477b85b1077202d417281a1202d01c6010846d00061312033c031004211b400f85b10006131477b837b08cd00c62d8801f004200c42e88ef7015211b42ae846907c601c4033808b01560fcc14640ab8aba150400180d1133a269c4de84bd05b902a637b8edf064613ba038c01f006217442ae8ef708d216c437b83e30152037c88a82e500e213b4669869d0772097c05b80ab016a0cbc156407180e2082c084828c815304441464071a1b2090a018c0df004211b400f85b108d200c477b807101523b7c27782190a32178409580b305be08f4749826081670b6c2f9807506a2208a054c01f05ca00c477b911501be16c41a585e080e3007c0188ef701be16c401584eb0bc202a488a801f01be01c2054c0df0062007c77b84eb00560552018c02108da203a012c02108da152a010c0df0ab6007c0128ef708de008401884e919ea34c4038c15500930d2c1724021803e009477b803108da037c01085010ab616c43968e9305390086018846b08da0be400f80251dee140423484fd19ea156c06f85b11d260d041728577199e338405480b70516101c0d88bbf1dd20082018c5b1003e0b34012c227009211bc2368071002a0b6c00882c902a600942fa809b0bfa051c0328fa3011608ac16580311f1609bc07386730bee10642bf4071809211ac00885cd0ab611b41f685491ee50126234846f08d600442e6846d0a223adc11382c9002a054c16d862b0bea17f4115826f004a35947d184ff0596436433281d702450096113801505b617f40a9862b045609bc2fa8065059215cc07082f9069200c47c586730842187a00fc46d00e200942d4855b08d6141c2a48e0f003e0af42d380df009233941da870c810b423c48f4049804a11bc024808480e311b423580490166007c06f846f19ca0aec15e802508ce044401685b10b4e01c423483b50a8e000c068844d08760dcc2bb8e7c81a3028417c882300e9012601282bd05760122059c46f004a02162348555051901262ae90ff010a11bc233802d02260df47804025857a0aec012804900ce0ddc016404988d20aec012801f01be11940bc8049016631441c98cef219102ce15d82bd004a437400f80df08ca05e4250828c809318a42ae8872804b007c15d80df010a0124022817910e5007e15d8025003e021606f855d010a06cc0238628803f037c00f804510e60f8c1d4401f804a11a400f84670222047414640ad8a960ef2012c469016611bc7a485eb004a11b405980d1057602b4237846b0b4e037c0298453215e156c15e90ad0afa050c00185411cca39e473b8bbf0bc62f7c16b83bc82870aec15e820481a302cc2d38025152211bc0e340b388da02cc15d82bd015a00b42d380df004a014c28480a1134e12c44c240b38ab602b415e82bb005a2d9c2368205035102b601285a701be02b423480b30ab6181414e846f1ec102ce2d380df004a014c23481c908da339c235854b1a5a0d341ac8142804b11a42eb80df004a432414e835f039100962eb85a701be16c4237802506ae02cc0a281c50b220342059c42b042216c42eb85a7004a0d5c1a280df02de099481182e2804b0aec012846f0422175c15e80df038e0854215816f039602cc0c9859105c608142c041cb83960bf405481ea842b0aec23781c70bae169c06f85b10c520f3c045842a8393348c0e4421186ba11bc2f5420d86c217ca098c0a1087611346e28e131ce60d6403a81311c6d082e016903f022506861a181a0840f11b4237846905f2089c43980df0be6014a0fdc4b3108d07ae2c8826482871ca4036806b00d2050c3ba8e7083d332ac65685e083c30f247e641338812113204bc49f1295024e233834f0949017e29a89b4809f33b449240219b8e122c0f08e27009e119c6d38075025e38e473c8133082e37fc208855d0ab2017c1be842d199a024c0b491510c6e397c7238247012e27dc429802113f104ce0998f3f02de014c1ae81c683c301d46e38e27025e061c71c402181e61bac2b1864d0dde12cc22c8e8f04e212e430680210b1506ee18e905281fb131c0034037806e03f407f883480eb1f6403a846d037901d63ea87bf0f9612d43e481bb0fa217940de85ad000e17b43e182b509521f342e68e9b02960b0433a8f950cf619143de8d191d8e01d429487c50b961f020dec1bb0fa21f5c3ec85b31da61ba436386d1037a1f2c2f284b50f921f5407986250fd6) (ReplayFast.packedGroup 6 0x16b423c82f5017e026205dc06b01a616b47f98d74816301e400580b100d616bc2d085ad03de1ce48a9855f01a6116405d8a3b063a292a069c5af0b5a032e1d9812a8177002c2d790a91d422a8a058c0790162002c2d789b0816316b44de409d9aea35bc1e18c5e80f30274035828500f1027604e85ad05e2359c057c10315f502762d1809d050a0a0c172409d80d601e63768157076616b42d780c5047e16c40be854b025635d46cd8c9718de0be41df81291b1201e408d406b8b5e16b42a1806a813316bc2ee85d50b62176c3af811703d101ae2d685af135601ac2d6857706e63692036c5b1000d01ae07985771b4a01ac04e80f30aee36942d7806d0fd230da036c0f3044a16c42bb8da50f2e0a5c2ed8127035a1ba436386d113661d2c8b48a21070602bc1ec8d11082901ae2d880f30aee36943cb806b052e16bc6a5806d0132249461b8c45205216cc62e8a29086612d425b8bef11da1a5c1368d72813316bc3f485b10f2e03cc09381ad0dd21b1c8b480af013203cc2a68127035a1ba436384f503de1d2c1c186d109c228ac31f89c4815f19345f84099896e1d4a036c56101e6352c2d78443024e06b437486c7096a12dc0588099015e02ec3c7806c817715a45fa4099824e03cc49290970592352c14180991a6902be05c80af01a6325a058c4b70196431c03640af84f202e405d86c118cd01b62548569184d01ae2d8806b00da02bc058872919ce352c6c9857b1b4a153c3c884a90f31050e2d685af040216c417a8d0f227e057c0a5800b0c05025607a809482730a6c69c4133a0ce42cc6274131a082247a091cea103ca0a4a04bc2f303320c541bf4043802217c418d86bf05da010c04b411d8b760c74129868e820f0064223862080df1c5403785511bdd03c6100814881cf095405040e59546349c44a40ad831a02b2070c9231fae253a06fc56317fd012607f8048802300448bc40db853615c449240d192a6253401c88f8816b06fc184821d02e6435434a404980921b3a059c049042502b60248c92802f012400b40ab80920572054c0490c61028e0248ef281372fcc50182291649025e2ad80110add025606b8ecf0e2d022e36989028103003c827860b031101be38a806f048a38fa03dc5bb1e3d01c62f886dd0a1d01a604390f680cf1c0c321406381ea035a020c4d10082128a029c5a5098a10c4079852706e607e2013d023047a164401390e105c90126024806300a616dc2d9876c80a7012402985c280cb07bc0834063809206b4029c6e900a61b44031806518961d0a029c6e90d12249478c877a80930124239873c8093059403280630f4a1d6c3d0877f1e32318434640459d0619b48874039807208fc093807f07a6189201cc12700fe0ff409c86ef0dce1834744891f06022492018c5bd0189009604b891e804311ac234844c801b11bc236800305ea003406f802102ee021c235846f08d211b4226817d037a1fdc061402188ca11ac237802508da000c2d8803106563b843a480210516156c01c403188ca11a4235846f08da000c01880210aba156c2268039812a0bd40564021804a00342cd846508d2037c2358327021211b400185b10072113401080491dee011415f835309fe1d9a024ceb909ca34ca010c46b08d21194006859b0072113406f846f064e04242368003066615240108b07012a0bd41de402180060ccc2358469004a1194006859b007211bc084846d000616c402482ef06f202840104049804a042423680df001a0c9c23580030b6213fc283802d057e32342a440458006037c2d88ef7057e077c3b84039810e0eb46b9403188ca11a4235846f001a009407a846d000616c417b810315f639846dc8031077e398c03d825d08520bbc6668f00806301d45aa8bc917662b1418c8a66804b11b4006846f08d6000c2348465004a0bdc0818afb0d6d00962cd8609059617340ac8eb50c4e17d41968f01030a09743258617032e3aca006c46d001a05b4084811100d211ac00185b1004a00c475c82271dee0afc0ef8cd3079e183c2ad80950e6a00e40564031806200e4012800d02d211bc2358049008900e62348025001a05a40b6810908d6000c06f80a7089a00e4342870700a62824106404988d600c42a48025077901162bb836d00e900e606d844d0aba0eb2018c46500190096237800305e90036233837708d60094233846d08de000c03485b1006200e400683ab008a18d428080f105ea089c2d540458ab6037c072826102d6282431c400d80060094018803908ce11b406f801d01022ff4319825f0bae2824006403988ce11b4234846f08d6000c2d880390756152c0958bfd026100e617a82270ab60d5c6a2807480630094236846b0b6215740148c750062203c1ab40319f5e021c014855d01be40cc2e440258856000c081846d08de0bdc23480df06562bec6b48031004a15740438c7503223d247918706806311b423485f30c090096001832b08da11bc17b815908d608fc0388df3007220cc6dc402186e615dc17a852c803f40c4134400388d616c400f8021004a00c423680450006151c26240458a121bea018c0310b620094754802117fa080a018c0090b9a009416483b5076e3ad4869803108ce3e8c75e8f4b0bea189c113861f05960b6c21080e7013617f40a38251038636cc1158f8b0ce500c60128bfd0042)) (q (ReplayFast.packedGroup 6 0x16c2258a6a80b70164492401d933a267c2d9803d00b2014408181ad0dd21b4436380f3003a1fac4924059933600f44ce899f00b22c0c0798571053e2664028801d133a03cc4cf8571052e16cc01e8103035a1b9c7448c630dde183482c84331aee07cc0c7841d047e1ba4368909503e2112c1118783034d01664ce899f0b6600f400e80510616040c0d686ef0c1a1ba436886891db203cc7eb849f012e07bc07a8b7716f2035c2258b5a80a300f4045899d133e19344cd404d933a06b43748ed9003a00a400781ef123a3f5c4a4403d933a00f4005899f009a240c1fe891c809b267401e899f003a266c025c00b035a1ba4363807f1a3200ec337403d933225244ce899f01e60074184803d0be206fc78b899a807b26744cf80f3003a00f485481ef0102001a01ec925133a267c07986eb0dce3a24377860d0602265a01ac6eb0dd21a2432a83a122ad00c62dd831d0a8a3f242f383fb05a500be04a810a803b007421f402389e200c200ec4690039007e0798a4d18a1007600e8d2b004612cc00f80230966224414a899e8047247c00e894b16ea234c4cf802315c20c54217819d035a209405e8c228047267c0ad870120ce308200fc16511b1007600e8175003e06b44cf86e90dce16cc76c8023005e00d401e88d314260ff425c8c1d17ae001c1cf8ed5019e252a01ec469087d00d60118231123d00460088872805f0074001843e804700740ba801f00fe267c26380e902fa10f409b9018803f04fc2348a80803b05d44ce8023003e007401785ff0fa600ce0798122805f314400880f501e63094149810c803b001c008801c8047267c2d98023005e047c40582b3144a1bfc59481af0376037c25b88d6805f2124011c01f08d203cc01181231849008e43e84b315c1007e0a88998803b30e45e584b9118d0066298853b13690006026801900d616bc2d680510a22000400e8c5b1a7634948b38d8f1e22184c00f83bb178e152c6b0401f80d616bc2d8871900b2016c685802f006604a477d8119194d00762d6800100a21444026801900d616bc2ee85db003e080477d823f08c600740e7802322ce00f4697826f22b63d0478886710c260a8419a803507762f1c2a58d9a807b00f41d9817c807b16bc2d683bb0a961f6a01ac5b100b2016c0198129023245f2011c051003200d2000c05f204e00640ee88030096011c01785af040208fc0288061006a176c20b85af0b62008c6488d87196608bc1dd81670001008e2c485870046362428d8d8a8047008c30a8f7d007a325c28d8c9880c301ac6ad8c5b190e3554030802280bf0144035801f00be034c6b0405f80d6007c685804d1a4a074462d801922ce16b402885110b5e152c1dd87190c263c44107851b22bd007e0288019003e00d663485890b0e31bc28d8c72803f01440268019003e34bc2c485871a6a146c69b401f80a216b402f80350a2200642d7915d0cb23c447be8613223e0eec5e3854b1b36007c01186c31b11017e00c8d170b12161c68e851b1a3d014600c85ad0b5e26ac2a18d9b00d635842c385771b49013600c806b0b5e17742d685db041201342a189ab19c235846cd805f00a23474130913f1212241c2c3851480a301ac2d785dd0bb6076c028405f8b5e08fc100806b1ac234741208d4a809b017c02680190a3e14946cd85871b49017e035804d0a3e3582026c06b009a00646ad85830a4a358a026c0190b0a16242928d9c805714ac02f4019803216bc2d683cd025500661e68018803f34740358d610b5e17742d685db04d2325c062913f09960fd403b401980da007c03585af0b5a16c42ed8091014601342a58d611a3a340c06380350106362411782350056006404e80990a390276288842900d6358430986151e223df48ae80771a6a325c147852501aa10146d280b91b2609cc0bd89ec805710a4681806b1ac20ee43348da10056364c66a818321a2108409780b31a69020e0358d610b5e16c41d3840b013a0fd40418c96814716bc2d6854b18dd01b60368c6f07ae458a036c3cd00da458c6ba806b1ac2360413885af0bba17542d680a306ce340c09a82f9066e08fc0948276814716b42d884d30399024606c809080db007c2d785ad09c6347202ec485000d007e1e6801e80a3118c100401f803e458c03585af0bba176c214806d18de358402680c70402142411f83b90a22368466a818d00a2149469a80a30842364c202805d04c9028e13780a901460b2419a827a80a306340358d61018e01342d085dd0baa176c6d2852704e6109405280ab00a23abc0968e5080db16bc2d6812a803f01b46b5804b00d616bc2ee85b10bb608042848803075e102c00f406d8b5e16b403684e31ae901b62d685af025616c4036844701e626bc4c9838d130902960238320813b31bc6818099825e335203ccb4d0ac62d22035c06b013201e42d182e1068e0b92035c06b0a3e026403c809d06b20b9c0528d0319aa01d40978c6e814b16b42d780a50255027603585af0b5a032c6ba4099817602642d782011aae01e42d6847508f20dd40be854b0256027468e8359099a15d205dc099028601e204cc099014b16c40524099813201e415285af0b5a152c0958d7506b20bd405d847508aa13344d340bb876e01aa04cc06b0b5e16b406980990a9635d417a85b1016311d40034099817601e405880a10016) (ReplayFast.packedGroup 6 0x12343448ed90de20fd424f80f508ce001c035895b009e005c24f80f701c643bc468404f809e1e4a00bc007098e005c25d842f1329016e0098127035a1ba43448ed9001602ac3418127035a1ba476c80130162127c07a807f0d8e016c02e40b18016049c0d686e91db21a2400980ab00061ee2055c06312a101760098127035a1ba476c805d0d12002c0318041087d017600581270006049c0d686e9003a12a436886c700fe002c5978b330b661fac594404f82b61c42020c00b0006049a01cc49f1071008e235805d024e06b437486d100fe002c01180130d123b6403186c7007216cc3f589508073004c09381ad0dd21a2476c800b0046018c03a846b0da21b1c03f8b3301fe0cf43f58b4a8047008c2358127035a1ba476c8013093e181c09381ad0dd23b64009849f024e06b4377860d0dd201fc005855d04b21ee2011c46b006d004e0098127035a1ba4363804f03de1b44492800b09be01fc3a5838309c21574011891f10421a42011c013024e06b437486c7009e07bc36889250016137c03f874b07061384377855d0d8e1834278825910e212dc2568a7f003a016c020914c8027049c03f81ad0dd21b1c492874b0706013c0f786d10016137c27080128017008c00581ad0dce3a2437486d10d8e01fc1648335007202ac26f8d1907a616cc2b18f3d0446318c84d818f03b20f642ce8499015102ae01c890a8153128400e40398072008c005807f035a1ba415386c7009e008c005807f035a1ba415382a307a500e6011800b035a1bbc30681b70866008c01c8bf9001601fc0d686e9054e20d425b8469123502962ec8d8e81470a64188409d8b6615c479e905918c6088c14f818f083a069a038c159062a19547bc8fe71abe403c07185130c92199c3fc8c8a80b7339c233839303660e0c86480a309e5010e2358030804f17c40df8d0d08ea016c8bc8029063611c403880430bf2204401382550c7a08ac0da85f7064a1be45fc402780b645e42d2855b0a1a00a423884751a1a17c418d807100860c240df8227068e06d41308325004e0b640b9405b88e20034239805b08ea0c240df85f1013a02841d380750256152c1c387f2808311ac23f81150081028e26d86b080d715740354037806e3d72031cfd7093e07bc031409f8da21b1c26f83710e95000600080b4813b000412d4099800205fa047c001011d0256000885e81270004646409180020872045c0010475020e00090b48103000423b4077800203ba036c0011d7d01ae000875680d30004669406780020d5a030c0011d51017e0688927135e26e4486805989be127c33d83f1056a07d4033907280af05f428383bd09ce1394379405188de058201ec46900a200f401a81ef0e150146237803d006a00c42de8559073e0494628862d05ea089c67a90fc809b000468281ff0a92077c846403d807a03cc081804d124a24a42e286ef0c1a15c482c8f3b052e078c098404d806203cc091803d08d20f8c2ab403d800200c42ac803503de16f4081803d08fe1aa410e403d8e560e7c3968391007a247c4a58ea10cee2bba01ec39f0b8a1bbc373860d1d12043c49283010f6900d6018800f006a00f40c485b90e56124a01ec031006a001c0008103001e156410e81bf0b4a169c1cd817f17f100d6018800f006a0e7439b85b8806b00d401e84b7106d00f601a868301e612dc4278657107100d63418933132a16dc51285630dfe06ec4a3403182060134028805900ae002c0188af5105e1eb46084031801601843748ed9007a0c2401887df000e06fc079882d006a2012018c00b00c21ba476c803d00620074254800700160c242f881bf01e6068a018c00b00c21ba476c803d02b21b9c33f8e890d12123400384c700be2b6415980311659017e2d980ff00bd00f63af803d1d8a066a02bc4690016015c571800b00ae007403086e9094e1a24615894b0f3a3f2202bc00b009a01843748ed900ae127c6c28aa280af002c03080570dd10186769918280af0134028800b01ea01642348ed90d12018418480f30b8a1bbc373860d00ae289c5a38c3f22ae04ec049817680af3a24079800b00ae252c1808b4280af03cc005805713a60d54578406180d201843738ed280c301843fa805700d10186072807480bf03cc0058d851b323ee44e98af10b32116a02cc46f0161014602c800b00a201340be805f00d23b4c03086e91db2106a034caf511d6027c417406180163b4c377860d096614ec21e905911cd0166028805900bf11bc028800680b316f4006848a80a3014402d81bf0be20c1c02c80f502f2461407382ed0e92114426c405980a203cc02c86eb0dd23b6402d804d00161954551866f0589016e00081bf0be20c1c2ae80691d36021c0c5885f07de4354101862880b30144079804d001605f457a85b70b821ba476c805917da1df4034405980162bd42db80f30b821ba40df83070872317414b82ed061a094c5a34051809a002c079805115ea23ac15985b71b3203ec080847f105d0146000804d00a20c1c439855d10be12b400e405181e6002c44088e705661bac37486e71d1221cc00086890b660c1c2ae885f112a00746848545063a45242a6849a809b002c490403d94f63b1456c4019803205f200ec17500a200744ce803d009a040a00ec999133a267c2d9803d00b2040c0d686ef0c1a1ba436880f3003a))) (q (q (ReplayFast.packedGroup 6 0x174440780011f4d039607280a881d30f140be40e7887a05f2072c48d0c210076252801c813306fc04c409588ba025206cc1950d25027e06880d902fa027c074402b82e200aa04fc0d1003e010c073800b08d2027c25a80e50175036600f804301ce002c29b80d9007602ea073c0e7017603bc25a809e81df11a448f80e7096202ea073c02901a10256068800709520c2404a40c182720c542cb814c810703440418007012e124c25384b1003a00f401484c10181025604a801c81cb31c401d40d98a6e10e402183890652007a068c0d908d20342071c53702f901960f0806481c3018415f4049856a0acc02440df817607d405e40639db21a24031400b801626ba02fc00b00bd01e6005807881b7002c078409b8016026a039c00b00e503660058140810b002c04240058016001206bc00b1369034e005913e81a3002c21140cf801610ea02ac00b00a9033600583728197002c86540c780162e0205fc00b15a102f60058a028177002c53940b980162d8a05ac00b17c902ce005885c8163002c52c40ab8016293a050c00b1479027e0058a7c813b002c55b40978016269a047c00b1379020e005873e8103002c50e407f801627c2038c00b146101ae005875480cb002c576405d80162e2202dc00b17ed013e0058b248097002c4f3404980162a9a021c00b152901060058952807b002c4c240398016271a01bc00b121900d600589268067002c4b24031801624f2012c00b1325007e00589b8802f002c84f8a2c8027002c1518a948023428c00e400fa27a119a005c011098e001c007800b1362004c005800f129a1ccc00f80110b7a3b4c3748ed91fae127c0f780f5002e01fc2378003037a241c290896101420e4c7d790c9094e007435889ad09b6116a00bc00f0085004e008800f001607ea007c01f0022003c0128013007a06b43748ed904423f5c0f78016804b11ac009400f8022131c003846b004a003c0f7801f002200f40d686e91db23f5c1ed4025803e16f42ac846b073e0e4409e867d1afd007e00885bd0026007c012803100521564235839f1f4e129c260801c8063351c0084025906a12cc008401f80162482009c0fd0023007c0098011035a1ba476c80310066247c4228025129603ec7eb806500e900ce2348031802600440d686e91db200c4019864f002206b43748ed9002600cc24f84b7128d00ce01c88348063004c0038475006d007e0098011001624844d08847129a06b43748ed90016441c234898c802700440d686e90d123b6403f800b0b7a004c490801f12c2031418589b1012e253200fc00b002600cc008807f061217c40df89b11e2e26b2009c033002206b43748ed900fe004c18485f1037e00c400f801d0b9a023c30c80a103de14147eb810f21c9007e0df85f1061201fc254801f1e2e11a44ca401f88d22642009c0130052003c0f7803500260c2c019855b0052003c24a80110b7a007c2ad90a3094218d48508f72803f00a4007855b061612540fe85cd09ca0ed40414013802206b43748ed900fe007c00781ef0026139401a808105620b0448a892901b623d2009c01f001e07bc00881ad0dd23b640708013216100d600881ad0dd23b6400e84ab03563f5c4a2401f802206b43788661033e00440d6804102b21bc433086ef0c1a1ba476c807f006a259c3a089551d0a058c832903b093e028c00f841f019a06040248808806b00cc2d980351282007c4ad863b08ea1f1201ac011035a1bc433086e71d121ba43448ed900fe00d414d864d12a101060d686f10cc21b9c74486e90d123b6403f88fb121e23e401ac0711fad00ce00589a10022247c0d686e91db2252c7eb81ef000e005e00f800e8023040c00880170066247c4828935129626a40a7831d0c8e1a2c22789a480670c242de85f1037e0d9417a8031029e121401a403181e6218200bc0110096005c488892911ea244c15c81af1249005e00b814f006a00cc2358030806b05f401a853b03de0b04750865b1fd624fa018c713090a2bdc07980371b31005e00585bd0081004608185bd002e012c0088031009e01ac242846b022e0bd401b8cac802f040c0058027002d013e00587ec808300c402089208067013c43a80330921013e48c883f126200cc25b897a8097002c00bc91f002e2682020c93708fa12144c687ad0379005e49a8033000d004e0d686e71d121bbc306807f0026429c2b4906511f1004e0d686ef0c1a01fc487861b1375002e0208127002e06b437486c7002601fc025804f00b613cc22f800b09ea12d43738e890dde1834368823f164e16cc2ce81d516461dcc04e8afe80b712d400984df1645013e00b84b500260284009807f035a1ba4363804b03de123a025c0170026012c25a898300fe06b437485b30dce3a24368881f18c60bec111404b8026005c02584b517e9012e009807f035a1ba436380171db21d2c8b48461093e29d200bc0130016005c5ea8b1b17a2158c09088730096256a011c027000d005e00990e500fe06b43748ed90d12005c0058007004e256c011830b012e2652011c1ad0dd21bbc306807f14fe027c492401790e6004e093800b0006004c02d8127035a1ba4005807f0d8e008c0be8fd10dde18342ae82591665004e02d8127035a1ba436884df0016004c03f909503de1b1c3a5838309c2008c0be8fd103e207dc1c2805d0b9a) (ReplayFast.packedGroup 5 0x1a64744800f98c6007a006c025096a00f2004c0b10142027c0218013007216ec09c4005896a02e2001c46d000a11ac095846d00120014100846d0006002600680d0800711b423580090006001400a801b0032002c007838308ce03d400882c68037039c040401981ce247a00ac47f0a96009a007c0e7001d004626f801e801311b40688019001211b4002846b00060034237801b003a004404c840b080200847b480b70e9202a411c801509ba019c1ae84a700de0202010c30901d50046002846d003a11bc03a800d08d611a4233801100fa05bc1d6401d88d61024206840308d2119c084818708d6029c072914e803711b4002800d01890066010800988de11b400182f5001239ca007c91f00ca0202004c46d100e0016237846d00060bd4236800508de01d4235846918a2033c22680c2800b11b4237846b000600242ac839f000a0bd402b400588de0014007862d08da11ac00182f5044e33d42a4400f801211b42378005008e11ac001800d021204f417a822700990026236800508d600740848465001e1ca43ca84bf0ba2002400c400f88da11ac23480cf089a0074084801b000a011c0078e731ae2013200ec00500a2006e236846f000a11ac001855b001a18b417a822719ea15242328056800b0014236846f00ea11ac006800308d2007443680cf01ea0ce4042804b003619ec258860d01023a14063401d822204240068003092e11b42358b0708d221bc22680cf08ca014c007801d005a14342eb830900d20d9479f804e803b11b400191750126033473a400f88da000c1314009800600fc03b80e0800b11b4068400388da11bc004800308d20e7c04b84b10079000e002846900aa0024001855908ce044c0768fc104ae0072001c00900060154002800f08d63e9a029c5d10381001623480030012119c02a800503fe3e14030808300a50016234800308d6002423381091f4e19742e8808b000a15240f6878502120812002c00503a5015600483a516160342027ce531f820fdc04d400988da0022025c0bd0176013c05a80b9034a0a6c7ab4009801211a407a800300bd004606982010256152c3d1400988da11a4001800b08d6119c071838300aa00e4035808101ce01e4025824d011a1a9c36d80e90962162c00480df1f5e0e4c86484a7002201cc03680d6811b1b1c3a5801e80f312cc0594055806a002c23580e303ea0a9c36d800b08d6038c2338383049a11a44a580e700f2162a013c2f501b5006e02482c28003000400d848701a1006e234800108e60152000c0f5004e17c40df830902e6036487b84d90d8a03542388473080a0004048840d011a006c0724001804e)) (q (ReplayFast.packedGroup 3 0x14a4015400fa0e213dc06480e28013007c0208033011e00dc2b180c0800b00940048041000a05640188049015e003c008807101961dda008c4a90026004414d90cf002a007c00b813301ba0b44052807a802b12a431185690dfa1bfc03d8ed90cd63b143668c4e801f017403f814d003d001605780410012005404e805d000a16ec03186fd001d005605780410012005425a8291017d00561858105000e12d402d801501ea03fc07c8075037214f4129813b0d021a6c37e8fdf00f6313c0518f09053e15b405640158b760c2c11f849f089219d40cc8e890cfe3e5408e90a70089004e7ec801e8013002405540118b76) (q (ReplayFast.packedGroup 1 0x3404a80590ab2002a000c0050002001a002c0d1001a0104002801f0012027c185855d0052021c15a800b000e041c044800f03de00bc314805d0076) (ReplayFast.packedGroup 0 0x175000600d4068800100460012000c001003e001401280370082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30989 : (runProg 6 (evenMask 217) (s30989,get4 s30989 0) p30989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h68 h84 h90 h93 h99 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u99 Z2217 99) 107) 108)
  have u111 := (R u108 (R u107 (R u99 Z2220 99) 107) 108)
  have u123 := (R u108 (R u107 (R u99 Z2223 99) 107) 108)
  have u75 := (R u108 (R u107 (R u99 Z2224 99) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s30989 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4818 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5263,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1951,Z5766,Z1951,Z1951⟩,⟨Z3324,(R (R Z7043 u28 28) u75 75),Z3324,Z3324⟩⟩,⟨⟨Z290,Z4960,Z290,Z290⟩,⟨(R u71 Z1158 71),(R Z5390 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2283 108),Z6048,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3574⟩,⟨⟨Z459,(R (R Z5063 u20 20) u84 84),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5511 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2596,(R Z6340 u111 111),Z2596,Z2596⟩,Z3886⟩,⟨⟨(R u7 Z713 7),(R (R Z5142 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z5636,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6594,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5298,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),(R Z5819 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3375,(R (R Z7255 u28 28) u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z316 7),Z4983,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5424 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u111 111),Z6112,(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R (R Z2342 u105 105) u110 110) u111 111)⟩,Z3619⟩,⟨⟨Z514,(R (R (R Z5082 u20 20) u84 84) u90 90),Z514,Z514⟩,⟨Z1577,(R Z5537 u93 93),Z1577,Z1577⟩,⟨(R u99 Z2651 99),Z6400,(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z774,(R (R Z5172 u20 20) u84 84),Z774,Z774⟩,⟨Z1756,Z5670,Z1756,Z1756⟩,⟨(R u121 Z2951 121),(R Z6702 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4911 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5327 u90 90) u93 93),Z1077,Z1077⟩,⟨Z2052,(R Z5862 u127 127),Z2052,Z2052⟩,⟨Z3441,Z7520,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z337 7),(R Z5008 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5447,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2423 u43 43),(R Z6176 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3753⟩,⟨⟨Z615,(R (R (R Z5102 u20 20) u84 84) u93 93),Z615,Z615⟩,⟨Z1633,(R (R Z5571 u93 93) u127 127),Z1633,Z1633⟩,⟨(R Z2713 u120 120),Z6460,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R (R Z4185 u20 20) u84 84) u127 127)⟩,⟨⟨Z803,(R (R Z5194 u90 90) u93 93),Z803,Z803⟩,⟨Z1834,Z5700,Z1834,Z1834⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6847 u28 28) u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4753 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4938 u90 90) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z5355 u90 90),Z1124,Z1124⟩,⟨(R u46 Z2154 46),(R (R Z5992 u28 28) u68 68),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3517,(R Z7733 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z389 1),(R Z5038 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1391 u75 75) u123 123),Z5481,(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨(R u57 Z2515 57),Z6248,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3833⟩,⟨⟨(R u46 Z659 46),(R (R Z5121 u20 20) u84 84),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1653,(R Z5604 u117 117),Z1653,Z1653⟩,⟨(R u56 Z2826 56),Z6526,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4341⟩,⟨⟨(R u65 Z847 65),(R Z5228 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5733,Z1893,Z1893⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6898 u111 111),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4780 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4825 u93 93) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,Z5271,Z917,Z917⟩,⟨Z1962,Z5772,Z1962,Z1962⟩,⟨Z3331,(R Z7132 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z294,(R Z4966 u93 93),Z294,Z294⟩,⟨(R u71 Z1167 71),(R Z5401 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2288 108),Z6060,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3591⟩,⟨⟨Z473,(R (R Z5068 u20 20) u84 84),Z473,Z473⟩,⟨(R u126 Z1542 126),(R Z5519 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2608,Z6356,Z2608,Z2608⟩,(R Z4057 u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5149 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z5652 u127 127),Z1724,Z1724⟩,⟨(R u56 Z2897 56),Z6622,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4887,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5303 u117 117),Z1032,Z1032⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5841,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3384,(R Z7333 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z321 71),Z4991,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5430 u93 93) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6128,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3663⟩,⟨⟨Z546,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z546,Z546⟩,⟨(R Z1600 u93 93),(R Z5543 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2666,(R Z6412 u28 28),Z2666,Z2666⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨Z780,(R (R (R Z5177 u20 20) u84 84) u127 127),Z780,Z780⟩,⟨Z1760,(R Z5683 u117 117),Z1760,Z1760⟩,⟨(R u121 Z2962 121),(R Z6713 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4733 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4916 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5333 u90 90) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2069,(R (R Z5871 u117 117) u127 127),Z2069,Z2069⟩,⟨Z3447,(R Z7595 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z341 7),Z5014,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,Z5454,Z1341,Z1341⟩,⟨(R u46 Z2456 46),(R Z6192 u75 75),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3778⟩,⟨⟨Z625,(R (R (R Z5107 u20 20) u84 84) u93 93),Z625,Z625⟩,⟨Z1638,(R (R Z5582 u93 93) u117 117),Z1638,Z1638⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6484 u111 111),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4221⟩,⟨⟨Z808,(R (R Z5207 u90 90) u127 127),Z808,Z808⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z5707 u127 127),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u108 Z3117 108),(R Z6884 u75 75),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R (R Z4757 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4944 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R (R Z5362 u90 90) u127 127),Z1128,Z1128⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6010 u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3528,(R Z7742 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z404 1),Z5045,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1427,Z5488,Z1427,Z1427⟩,⟨(R u121 Z2542 121),Z6272,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3859⟩,⟨⟨Z679,(R (R Z5127 u20 20) u84 84),Z679,Z679⟩,⟨Z1657,Z5610,Z1657,Z1657⟩,⟨(R u56 Z2830 56),(R Z6536 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4355 u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z5234 u93 93) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R Z5739 u117 117),Z1899,Z1899⟩,⟨(R (R Z3234 u61 61) u64 64),Z6957,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4793 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4838,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u20 20),(R Z5276 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1972 u110 110),(R Z5778 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3341,Z7158,Z3341,Z3341⟩⟩,⟨⟨Z298,(R Z4971 u93 93),Z298,Z298⟩,⟨(R u71 Z1174 71),(R (R Z5408 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2299 46),Z6082,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3609⟩,⟨⟨Z484,(R (R (R Z5073 u20 20) u84 84) u90 90),Z484,Z484⟩,⟨Z1555,(R Z5524 u93 93),Z1555,Z1555⟩,⟨Z2613,(R Z6364 u28 28),Z2613,Z2613⟩,Z4081⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,Z5657,Z1741,Z1741⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6664 u111 111),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4900 u117 117) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5312 u127 127),Z1046,Z1046⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5848 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3390,(R Z7451 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z326 71),Z4996,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5435,Z1235,Z1235⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6148,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3670⟩,⟨⟨Z557,(R (R Z5091 u20 20) u84 84),Z557,Z557⟩,⟨(R Z1604 u127 127),(R Z5549 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u56 Z2672 56),Z6432,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R (R Z4165 u20 20) u84 84)⟩,⟨⟨Z788,(R (R (R Z5182 u20 20) u84 84) u127 127),Z788,Z788⟩,⟨Z1764,(R Z5689 u117 117),Z1764,Z1764⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6804 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4741⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4922,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1108,Z1108⟩,⟨(R Z2079 u120 120),(R Z5968 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3471,(R Z7646 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z362 71),(R Z5020 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),Z5462,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2497 108),(R Z6216 u75 75),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3803⟩,⟨⟨(R Z646 u93 93),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1642,Z5591,Z1642,Z1642⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6496 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4231⟩,⟨⟨(R u1 Z814 1),Z5215,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z5713 u117 117),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨(R u126 Z3197 126),Z6888,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4762 u20 20) u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z4951 u90 90) u127 127),Z267,Z267⟩,⟨(R u7 Z1137 7),(R Z5368 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6024 u68 68),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3547,(R Z7757 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5053 u117 117) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5495 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2560,Z6296,Z2560,Z2560⟩,Z3864⟩,⟨⟨Z690,(R (R Z5132 u20 20) u84 84),Z690,Z690⟩,⟨(R u1 Z1668 1),Z5615,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2836,(R Z6552 u28 28),Z2836,Z2836⟩,(R Z4375 u93 93)⟩,⟨⟨Z873,Z5245,Z873,Z873⟩,⟨(R Z1921 u117 117),(R Z5746 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3306 126),Z6990,(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4852,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z5292,Z961,Z961⟩,⟨Z1977,(R (R Z5785 u117 117) u127 127),Z1977,Z1977⟩,⟨Z3355,(R Z7213 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z309 7),(R Z4977 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1191 56),(R Z5419 u93 93),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2306,Z6098,Z2306,Z2306⟩,Z3614⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1560,(R (R Z5531 u93 93) u127 127),Z1560,Z1560⟩,⟨Z2643,Z6384,Z2643,Z2643⟩,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨Z758,(R (R Z5166 u20 20) u84 84),Z758,Z758⟩,⟨Z1750,Z5664,Z1750,Z1750⟩,⟨(R u57 Z2946 57),(R Z6680 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5320 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u56 Z2042 56),Z5855,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3424,Z7488,Z3424,Z3424⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5004,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1248 57),(R Z5442 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6162,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3708⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R (R Z5097 u20 20) u84 84),(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5565 u93 93) u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2680,Z6448,Z2680,Z2680⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨Z797,(R (R (R Z5188 u20 20) u84 84) u117 117),Z797,Z797⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5694 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u57 Z3029 57),(R (R Z6839 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4749⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4929,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1118,(R Z5350 u90 90),Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z5984 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3500,(R Z7688 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z369 71),Z5034,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,Z5467,Z1369,Z1369⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6232 u75 75),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3824⟩,⟨⟨Z652,(R (R Z5116 u20 20) u84 84),Z652,Z652⟩,⟨Z1649,Z5598,Z1649,Z1649⟩,⟨(R u126 Z2815 126),Z6512,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4288 u90 90)⟩,⟨⟨(R u1 Z828 1),(R Z5222 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z5726,Z1871,Z1871⟩,⟨(R u126 Z3203 126),Z6892,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4767 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨Z271,Z4955,Z271,Z271⟩,⟨(R u7 Z1145 7),(R Z5375 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6032,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3566,(R Z7768 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z450,(R (R (R Z5059 u20 20) u84 84) u93 93),Z450,Z450⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5505 u117 117) u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6312 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5137 u20 20) u84 84) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1692 65),(R Z5628 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6572,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4396 u93 93)⟩,⟨⟨(R Z885 u20 20),Z5256,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u46 Z1926 46),Z5761,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3319,(R Z6996 u28 28),Z3319,Z3319⟩,(R Z4813 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4819 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5266,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1953,(R Z5767 u127 127),Z1953,Z1953⟩,⟨Z3325,(R Z7072 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z291,(R Z4962 u117 117),Z291,Z291⟩,⟨(R u71 Z1161 71),(R Z5395 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2284 108),Z6052,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3575⟩,⟨⟨Z462,(R (R Z5065 u20 20) u84 84),Z462,Z462⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5513 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2602,Z6342,Z2602,Z2602⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z5637 u127 127),Z1712,Z1712⟩,⟨(R u56 Z2884 56),Z6596,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4521⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4867 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u67 67),(R Z5299 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1993 7),Z5821,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3376,(R (R Z7256 u28 28) u75 75),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z317 7),Z4984,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,(R Z5425 u93 93),Z1210,Z1210⟩,⟨(R (R (R Z2344 u105 105) u110 110) u111 111),Z6120,(R (R (R Z2344 u105 105) u110 110) u111 111),(R (R (R Z2344 u105 105) u110 110) u111 111)⟩,Z3620⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1578,(R (R Z5538 u93 93) u117 117),Z1578,Z1578⟩,⟨(R u99 Z2655 99),Z6404,(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨Z775,(R (R Z5173 u20 20) u84 84),Z775,Z775⟩,⟨Z1757,(R Z5671 u127 127),Z1757,Z1757⟩,⟨(R u121 Z2953 121),(R Z6708 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4913 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5328 u90 90) u93 93),Z1079,Z1079⟩,⟨Z2057,(R Z5864 u117 117),Z2057,Z2057⟩,⟨Z3443,(R Z7529 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z338 7),Z5010,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5448,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2425,(R Z6180 u75 75),Z2425,Z2425⟩,Z3754⟩,⟨⟨Z620,(R (R (R Z5103 u20 20) u84 84) u93 93),Z620,Z620⟩,⟨Z1634,(R (R Z5573 u93 93) u117 117),Z1634,Z1634⟩,⟨(R (R Z2714 u84 84) u120 120),Z6464,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨Z805,(R Z5201 u90 90),Z805,Z805⟩,⟨Z1837,(R Z5701 u127 127),Z1837,Z1837⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6861 u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R (R Z4754 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4939 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R Z5356 u90 90),Z1125,Z1125⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5996 u68 68),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3519,(R Z7736 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z392 1),Z5040,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1392 u75 75) u123 123),Z5482,(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,⟨(R u57 Z2518 57),Z6252,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835⟩,⟨⟨Z663,(R (R (R Z5123 u20 20) u84 84) u117 117),Z663,Z663⟩,⟨Z1654,Z5606,Z1654,Z1654⟩,⟨(R u56 Z2827 56),Z6530,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z4343⟩,⟨⟨(R u65 Z849 65),(R Z5229 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5734 u117 117),Z1894,Z1894⟩,⟨Z3231,Z6899,Z3231,Z3231⟩,(R (R Z4785 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4828,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,Z5272,Z935,Z935⟩,⟨Z1963,(R Z5773 u127 127),Z1963,Z1963⟩,⟨Z3333,(R (R Z7134 u28 28) u111 111),Z3333,Z3333⟩⟩,⟨⟨Z295,(R Z4967 u93 93),Z295,Z295⟩,⟨(R u71 Z1169 71),(R (R Z5402 u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2294 108),(R Z6064 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3593⟩,⟨⟨Z477,(R (R (R Z5069 u20 20) u84 84) u117 117),Z477,Z477⟩,⟨(R u126 Z1546 126),(R (R Z5520 u93 93) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2610,Z6358,Z2610,Z2610⟩,(R Z4059 u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R Z5150 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z5653,Z1726,Z1726⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6626,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4888 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R Z5306 u127 127),Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R Z5842 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3385,(R Z7360 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z322 71),Z4992,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5431,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6130 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3665⟩,⟨⟨Z547,(R (R (R Z5088 u20 20) u84 84) u93 93),Z547,Z547⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5544 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u56 Z2667 56),Z6416,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨Z783,(R (R Z5178 u20 20) u84 84),Z783,Z783⟩,⟨Z1761,Z5685,Z1761,Z1761⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u123 123),(R (R Z6738 u28 28) u68 68),(R (R u121 (R Z2964 u105 105) 121) u123 123),(R (R u121 (R Z2964 u105 105) 121) u123 123)⟩,(R Z4735 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5334 u90 90) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2074,(R Z5956 u68 68),Z2074,Z2074⟩,⟨Z3449,Z7625,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z342 7),Z5015,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1355,Z5456,Z1355,Z1355⟩,⟨(R u46 Z2458 46),(R (R Z6196 u28 28) u75 75),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3780⟩,⟨⟨Z629,(R (R (R Z5108 u20 20) u84 84) u93 93),Z629,Z629⟩,⟨Z1639,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1639,Z1639⟩,⟨(R (R Z2718 u84 84) u120 120),Z6486,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4224⟩,⟨⟨Z809,Z5210,Z809,Z809⟩,⟨(R u99 Z1847 99),Z5709,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z3119 u123 123),Z6885,(R Z3119 u123 123),(R Z3119 u123 123)⟩,(R (R Z4758 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4945 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5365 u90 90),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6012 u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3531,(R Z7743 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z405 1),(R Z5046 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1430,(R Z5490 u117 117),Z1430,Z1430⟩,⟨(R u121 Z2547 121),Z6276,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3860⟩,⟨⟨Z680,(R (R Z5128 u20 20) u84 84),Z680,Z680⟩,⟨Z1658,Z5611,Z1658,Z1658⟩,⟨(R u56 Z2831 56),(R Z6538 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u65 Z856 65),Z5237,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z5741,Z1902,Z1902⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6972 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4797 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4842,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),Z5285,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1974 u110 110),(R Z5779 u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3351,Z7165,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z304 7),(R Z4972 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R Z5411 u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z2300 46),Z6084,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3610⟩,⟨⟨(R Z487 u90 90),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1556,(R Z5525 u93 93),Z1556,Z1556⟩,⟨Z2620,Z6368,Z2620,Z2620⟩,Z4092⟩,⟨⟨(R u71 Z739 71),(R (R Z5155 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,(R Z5659 u117 117),Z1743,Z1743⟩,⟨(R u57 Z2939 57),Z6666,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4585 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4904 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,(R Z5315 u90 90),Z1047,Z1047⟩,⟨Z2030,(R (R Z5849 u117 117) u127 127),Z2030,Z2030⟩,⟨Z3412,(R Z7452 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z330 71),(R Z4998 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),Z5436,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6150,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3689⟩,⟨⟨Z584,(R (R Z5092 u20 20) u84 84),Z584,Z584⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5550 u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2674,(R Z6440 u111 111),Z2674,Z2674⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z791,(R (R (R Z5183 u20 20) u84 84) u117 117),Z791,Z791⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5691,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u57 Z3019 57),(R Z6818 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4743⟩⟩,⟨⟨⟨Z159,Z4925,Z159,Z159⟩,⟨Z1113,(R Z5342 u90 90),Z1113,Z1113⟩,⟨(R Z2080 u120 120),(R Z5972 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3472,(R Z7647 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z363 71),Z5029,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R Z5463 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2498 108),(R (R Z6224 u75 75) u111 111),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3805⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1643,Z5592,Z1643,Z1643⟩,⟨(R (R Z2741 u54 54) u61 61),Z6500,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u1 Z817 1),Z5216,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1856,Z5715,Z1856,Z1856⟩,⟨(R u126 Z3199 126),Z6889,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4763 u20 20) u84 84)⟩⟩,⟨⟨⟨Z268,(R Z4952 u93 93),Z268,Z268⟩,⟨(R u7 Z1139 7),(R Z5371 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6026 u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3550,(R Z7761 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R Z5056 u127 127),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨(R Z1443 u90 90),Z5497,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6300,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R Z701 u110 110),(R (R Z5133 u20 20) u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1677 1),(R Z5616 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2839,(R (R Z6560 u28 28) u111 111),Z2839,Z2839⟩,(R Z4377 u93 93)⟩,⟨⟨Z881,Z5247,Z881,Z881⟩,⟨(R Z1923 u117 117),(R Z5748 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6992 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5294 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),(R Z5788 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3357,(R Z7246 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4978 u93 93) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u56 Z1197 56),(R Z5420 u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2308,Z6100,Z2308,Z2308⟩,Z3615⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1563,(R Z5532 u93 93),Z1563,Z1563⟩,⟨(R u99 Z2645 99),(R Z6392 u111 111),(R u99 Z2645 99),(R u99 Z2645 99)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z764,(R (R (R Z5168 u20 20) u84 84) u117 117),Z764,Z764⟩,⟨Z1752,Z5665,Z1752,Z1752⟩,⟨(R u57 Z2947 57),Z6682,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4908 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5321 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u56 Z2044 56),(R Z5856 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3425,(R Z7502 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z334,Z5005,Z334,Z334⟩,⟨(R u121 Z1276 121),Z5443,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2370 46),Z6164,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3741⟩,⟨⟨Z599,(R (R (R Z5098 u20 20) u84 84) u117 117),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5566 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2683 56),Z6450,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨Z798,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z798,Z798⟩,⟨Z1818,Z5696,Z1818,Z1818⟩,⟨(R u57 Z3031 57),(R (R Z6840 u28 28) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4750 u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4933 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1119,(R (R Z5351 u90 90) u127 127),Z1119,Z1119⟩,⟨(R Z2105 u43 43),(R Z5986 u68 68),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3501,(R Z7695 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z370 71),(R Z5035 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R Z5469 u117 117),Z1372,Z1372⟩,⟨Z2507,Z6236,Z2507,Z2507⟩,Z3827⟩,⟨⟨Z653,(R (R Z5117 u20 20) u84 84),Z653,Z653⟩,⟨Z1650,Z5600,Z1650,Z1650⟩,⟨(R u126 Z2816 126),Z6514,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5223 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5727,Z1879,Z1879⟩,⟨(R u126 Z3204 126),Z6893,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4768 u90 90)⟩⟩,⟨⟨⟨Z287,Z4956,Z287,Z287⟩,⟨(R u7 Z1146 7),(R Z5376 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6036 u75 75),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3568,(R Z7846 u111 111),Z3568,Z3568⟩⟩,⟨⟨Z452,(R (R Z5060 u20 20) u84 84),Z452,Z452⟩,⟨Z1458,(R Z5508 u127 127),Z1458,Z1458⟩,⟨Z2589,Z6316,Z2589,Z2589⟩,Z3881⟩,⟨⟨Z705,(R (R Z5138 u20 20) u84 84),Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z5631 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6580,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z897,(R Z5257 u127 127),Z897,Z897⟩,⟨Z1928,Z5762,Z1928,Z1928⟩,⟨Z3320,(R Z6999 u28 28),Z3320,Z3320⟩,(R Z4814 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4820 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R Z5267 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1954,Z5768,Z1954,Z1954⟩,⟨Z3326,Z7126,Z3326,Z3326⟩⟩,⟨⟨Z292,Z4964,Z292,Z292⟩,⟨(R u71 Z1163 71),(R (R Z5396 u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2286 108),Z6056,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3579⟩,⟨⟨Z467,(R (R Z5066 u20 20) u84 84),Z467,Z467⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5514 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2605,Z6348,Z2605,Z2605⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5146 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,Z5641,Z1715,Z1715⟩,⟨(R u56 Z2885 56),Z6600,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z5822 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3378,(R Z7270 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z318 71),Z4989,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R (R Z5427 u93 93) u117 117),Z1222,Z1222⟩,⟨(R (R Z2346 u105 105) u110 110),Z6124,(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,Z3635⟩,⟨⟨(R Z518 u43 43),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1584,(R Z5540 u93 93),Z1584,Z1584⟩,⟨(R u99 Z2658 99),Z6406,(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R (R Z4145 u20 20) u84 84)⟩,⟨⟨Z777,(R (R (R Z5174 u20 20) u84 84) u117 117),Z777,Z777⟩,⟨Z1758,Z5680,Z1758,Z1758⟩,⟨(R u121 Z2958 121),Z6710,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4914 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5330 u90 90) u93 93),Z1082,Z1082⟩,⟨Z2058,(R (R Z5865 u117 117) u127 127),Z2058,Z2058⟩,⟨Z3445,Z7559,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z339 7),(R Z5011 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5452,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2427 u43 43),(R Z6184 u75 75),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3756⟩,⟨⟨Z621,(R (R (R Z5104 u20 20) u84 84) u93 93),Z621,Z621⟩,⟨Z1635,(R Z5575 u93 93),Z1635,Z1635⟩,⟨(R (R Z2715 u84 84) u120 120),Z6472,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨Z806,(R Z5203 u90 90),Z806,Z806⟩,⟨(R Z1844 u44 44),(R Z5703 u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6876 u68 68),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4755 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4941 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R Z5357 u90 90),Z1126,Z1126⟩,⟨(R u108 Z2177 108),(R Z6000 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3522,(R Z7739 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z396 1),(R Z5041 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1393 u75 75) u123 123),(R Z5484 u117 117),(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨(R u121 Z2535 121),(R Z6256 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩,⟨⟨(R u46 Z665 46),(R (R Z5125 u20 20) u84 84),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1655,(R Z5607 u127 127),Z1655,Z1655⟩,⟨(R u56 Z2828 56),Z6532,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z4344⟩,⟨⟨(R u65 Z851 65),(R (R Z5231 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z5736,Z1895,Z1895⟩,⟨(R (R Z3232 u61 61) u64 64),Z6900,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4789 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),(R Z5273 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1966,(R Z5775 u117 117),Z1966,Z1966⟩,⟨Z3335,(R Z7135 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z296,(R Z4968 u93 93),Z296,Z296⟩,⟨(R u71 Z1171 71),(R Z5406 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z6068,Z2295,Z2295⟩,Z3594⟩,⟨⟨Z479,(R (R Z5071 u20 20) u84 84),Z479,Z479⟩,⟨Z1553,(R Z5521 u93 93),Z1553,Z1553⟩,⟨Z2611,Z6360,Z2611,Z2611⟩,Z4064⟩,⟨⟨(R u7 Z723 7),(R (R Z5151 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5655,Z1729,Z1729⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6628,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,Z4560⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4890 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1041,(R Z5308 u117 117),Z1041,Z1041⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5843 u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3386,Z7409,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z324 71),Z4994,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5432,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6132 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3666⟩,⟨⟨Z548,(R (R Z5089 u20 20) u84 84),Z548,Z548⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5545 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2668,Z6428,Z2668,Z2668⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z785,(R (R (R Z5179 u20 20) u84 84) u117 117),Z785,Z785⟩,⟨Z1762,(R Z5686 u127 127),Z1762,Z1762⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4919 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5335 u90 90) u93 93),Z1103,Z1103⟩,⟨(R Z2077 u120 120),(R Z5960 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3469,(R Z7633 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z343 7),(R Z5017 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,Z5457,Z1358,Z1358⟩,⟨Z2463,(R Z6200 u75 75),Z2463,Z2463⟩,Z3789⟩,⟨⟨Z632,(R (R (R Z5109 u20 20) u84 84) u93 93),Z632,Z632⟩,⟨Z1640,(R (R Z5586 u93 93) u127 127),Z1640,Z1640⟩,⟨Z2732,Z6488,Z2732,Z2732⟩,Z4228⟩,⟨⟨Z810,Z5211,Z810,Z810⟩,⟨(R u108 (R u99 Z1849 99) 108),Z5710,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6886,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4760 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4946 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5366 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z6020 u68 68) u111 111),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3545,(R Z7746 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z418 65),(R Z5047 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1439,Z5492,Z1439,Z1439⟩,⟨(R u121 Z2548 121),(R Z6284 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3861⟩,⟨⟨Z683,(R (R Z5130 u20 20) u84 84),Z683,Z683⟩,⟨Z1659,Z5612,Z1659,Z1659⟩,⟨(R u56 Z2833 56),(R Z6548 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4367 u127 127)⟩,⟨⟨Z859,Z5239,Z859,Z859⟩,⟨Z1919,(R Z5742 u127 127),Z1919,Z1919⟩,⟨(R u126 Z3302 126),Z6980,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4798 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4843,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5286,Z943,Z943⟩,⟨(R Z1975 u110 110),(R Z5782 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3352,(R (R Z7192 u28 28) u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z305 7),(R Z4973 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,(R (R Z5417 u90 90) u127 127),Z1177,Z1177⟩,⟨(R u46 Z2302 46),(R Z6092 u111 111),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3611⟩,⟨⟨Z488,(R (R (R Z5075 u20 20) u84 84) u90 90),Z488,Z488⟩,⟨Z1557,(R Z5526 u93 93),Z1557,Z1557⟩,⟨Z2635,Z6380,Z2635,Z2635⟩,(R Z4108 u117 117)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,Z5661,Z1744,Z1744⟩,⟨(R u57 Z2940 57),Z6668,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4588 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,(R Z5316 u90 90),Z1049,Z1049⟩,⟨(R u56 Z2036 56),(R Z5852 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3415,Z7466,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z331 71),(R Z5001 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z5439 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6152,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3696⟩,⟨⟨(R u108 Z588 108),(R (R Z5095 u20 20) u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1606,(R Z5559 u93 93),Z1606,Z1606⟩,⟨(R u56 Z2677 56),Z6442,(R u56 Z2677 56),(R u56 Z2677 56)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z795,(R (R Z5185 u20 20) u84 84),Z795,Z795⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5692 u127 127),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u57 Z3020 57),(R (R Z6829 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4744⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4926,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1114,(R Z5345 u90 90),Z1114,Z1114⟩,⟨(R Z2081 u120 120),(R Z5976 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3488,(R Z7650 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z364 71),Z5030,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),Z5465,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2499 108),(R Z6226 u75 75),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3806⟩,⟨⟨(R Z650 u93 93),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1644,Z5596,Z1644,Z1644⟩,⟨(R (R Z2743 u54 54) u61 61),Z6502,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4248⟩,⟨⟨(R u1 Z819 1),(R Z5218 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u108 Z1858 108),(R Z5716 u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 Z3200 126),Z6890,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R (R Z4764 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z269,Z4953,Z269,Z269⟩,⟨(R u7 Z1141 7),(R (R Z5372 u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6028 u68 68),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3563,(R Z7762 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z440,(R (R (R Z5057 u20 20) u84 84) u90 90),Z440,Z440⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5498 u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6304,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1678 1),Z5625,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2851,(R Z6562 u28 28),Z2851,Z2851⟩,(R Z4380 u93 93)⟩,⟨⟨Z882,Z5252,Z882,Z882⟩,⟨Z1924,(R (R Z5749 u117 117) u127 127),Z1924,Z1924⟩,⟨Z3317,(R Z6993 u28 28),Z3317,Z3317⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5296,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),Z5817,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3372,(R (R Z7248 u28 28) u75 75),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z314 7),Z4980,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1198 56),(R Z5421 u93 93),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2310,(R Z6104 u75 75),Z2310,Z2310⟩,Z3616⟩,⟨⟨(R Z492 u90 90),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1566,(R Z5534 u93 93),Z1566,Z1566⟩,⟨Z2646,Z6394,Z2646,Z2646⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z770,(R (R Z5170 u20 20) u84 84),Z770,Z770⟩,⟨Z1754,Z5666,Z1754,Z1754⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6686,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4909 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5325 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u56 Z2047 56),(R Z5858 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3427,Z7510,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z335 7),Z5006,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5444,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,Z6168,Z2404,Z2404⟩,Z3749⟩,⟨⟨Z605,(R (R Z5100 u20 20) u84 84),Z605,Z605⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5568 u93 93) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2695,Z6452,Z2695,Z2695⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z799,(R (R (R Z5192 u20 20) u84 84) u127 127),Z799,Z799⟩,⟨Z1830,(R Z5697 u127 127),Z1830,Z1830⟩,⟨Z3071,(R (R Z6843 u28 28) u68 68),Z3071,Z3071⟩,(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,Z4935,Z194,Z194⟩,⟨Z1121,(R Z5352 u90 90),Z1121,Z1121⟩,⟨Z2136,(R Z5988 u68 68),Z2136,Z2136⟩,⟨Z3503,Z7725,Z3503,Z3503⟩⟩,⟨⟨(R Z386 u68 68),Z5036,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1389 u123 123),Z5471,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u57 Z2509 57),Z6240,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3829⟩,⟨⟨Z654,(R (R Z5119 u20 20) u84 84),Z654,Z654⟩,⟨Z1651,Z5601,Z1651,Z1651⟩,⟨(R u126 Z2818 126),Z6516,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4319⟩,⟨⟨(R u65 Z843 65),(R Z5224 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z5728 u117 117),Z1885,Z1885⟩,⟨(R u126 Z3206 126),Z6895,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4770 u93 93)⟩⟩,⟨⟨⟨Z288,Z4958,Z288,Z288⟩,⟨(R u7 Z1148 7),(R Z5380 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2279 108),Z6040,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3570,Z7848,Z3570,Z3570⟩⟩,⟨⟨Z453,(R (R Z5061 u20 20) u84 84),Z453,Z453⟩,⟨Z1461,(R Z5509 u93 93),Z1461,Z1461⟩,⟨Z2590,Z6328,Z2590,Z2590⟩,Z3882⟩,⟨⟨(R u7 Z707 7),(R (R Z5140 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5632,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6584,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z909,Z5260,Z909,Z909⟩,⟨Z1931,Z5763,Z1931,Z1931⟩,⟨Z3322,Z7029,Z3322,Z3322⟩,(R Z4815 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4822 u93 93) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5269,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,(R Z5770 u117 117),Z1957,Z1957⟩,⟨Z3327,(R Z7128 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z293,(R Z4965 u127 127),Z293,Z293⟩,⟨(R u71 Z1165 71),(R Z5397 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2287 108),Z6058,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3589⟩,⟨⟨Z470,(R (R Z5067 u20 20) u84 84),Z470,Z470⟩,⟨(R u126 Z1541 126),(R (R Z5517 u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2607,Z6352,Z2607,Z2607⟩,Z4056⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R (R Z5649 u117 117) u127 127),Z1723,Z1723⟩,⟨(R u56 Z2888 56),Z6610,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4525⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R Z5302 u127 127),Z1027,Z1027⟩,⟨(R u71 Z2007 71),(R (R Z5834 u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3382,(R Z7292 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z320 71),(R Z4990 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5429 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6126,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3653⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1585,(R (R Z5541 u93 93) u127 127),Z1585,Z1585⟩,⟨(R Z2661 u123 123),Z6408,(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨Z779,(R (R Z5176 u20 20) u84 84),Z779,Z779⟩,⟨Z1759,Z5681,Z1759,Z1759⟩,⟨(R u121 Z2960 121),Z6712,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4915 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z5332 u90 90) u93 93),Z1088,Z1088⟩,⟨Z2067,(R Z5868 u127 127),Z2067,Z2067⟩,⟨Z3446,Z7566,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z340 7),Z5013,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5453 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2454,(R Z6188 u75 75),Z2454,Z2454⟩,Z3776⟩,⟨⟨Z623,(R (R (R Z5105 u20 20) u84 84) u93 93),Z623,Z623⟩,⟨Z1637,(R (R Z5576 u93 93) u127 127),Z1637,Z1637⟩,⟨(R Z2716 u84 84),Z6476,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z4196⟩,⟨⟨Z807,(R Z5206 u90 90),Z807,Z807⟩,⟨(R u99 Z1845 99),(R (R Z5704 u117 117) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u108 Z3116 108),(R Z6883 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R (R Z4756 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4942 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R Z5361 u90 90),Z1127,Z1127⟩,⟨(R (R Z2187 u105 105) u110 110),(R Z6008 u68 68),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,⟨Z3524,(R Z7740 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z398 1),(R Z5043 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1426,(R Z5487 u127 127),Z1426,Z1426⟩,⟨(R u121 Z2541 121),Z6260,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3858⟩,⟨⟨(R u46 Z670 46),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1656,Z5609,Z1656,Z1656⟩,⟨(R u56 Z2829 56),(R Z6534 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4353 u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5233 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z5737 u127 127),Z1897,Z1897⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6949 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4791 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4837 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),Z5275,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1971 u110 110),Z5777,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3339,(R Z7136 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z297,(R Z4969 u93 93),Z297,Z297⟩,⟨(R u71 Z1172 71),(R (R Z5407 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z2297 46),Z6080,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3596⟩,⟨⟨Z481,(R (R (R Z5072 u20 20) u84 84) u127 127),Z481,Z481⟩,⟨Z1554,(R Z5522 u93 93),Z1554,Z1554⟩,⟨Z2612,(R Z6362 u28 28),Z2612,Z2612⟩,(R Z4068 u93 93)⟩,⟨⟨(R u7 Z725 7),(R (R Z5152 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,Z5656,Z1735,Z1735⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6656,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z4564⟩⟩,⟨⟨⟨Z35,(R Z4893 u127 127),Z35,Z35⟩,⟨Z1044,(R (R Z5309 u117 117) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z5846 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3388,(R Z7444 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z325 71),Z4995,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5433,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6136,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3668⟩,⟨⟨Z551,(R (R Z5090 u20 20) u84 84),Z551,Z551⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5547 u93 93) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u56 Z2671 56),Z6430,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z4164 u20 20) u84 84)⟩,⟨⟨Z787,(R (R Z5181 u20 20) u84 84),Z787,Z787⟩,⟨Z1763,Z5687,Z1763,Z1763⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6783 u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5338 u90 90) u93 93),Z1105,Z1105⟩,⟨Z2078,(R (R Z5964 u68 68) u75 75),Z2078,Z2078⟩,⟨Z3470,Z7641,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z344 7),Z5019,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1361,(R Z5460 u117 117),Z1361,Z1361⟩,⟨(R u46 Z2469 46),(R Z6212 u75 75),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3801⟩,⟨⟨Z638,(R (R (R Z5110 u20 20) u84 84) u93 93),Z638,Z638⟩,⟨Z1641,Z5587,Z1641,Z1641⟩,⟨Z2735,Z6492,Z2735,Z2735⟩,Z4229⟩,⟨⟨Z811,Z5212,Z811,Z811⟩,⟨(R u99 Z1850 99),Z5712,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u126 Z3195 126),Z6887,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4761 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4950 u90 90),Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z5367 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6022 u68 68),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3546,(R Z7754 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z421 65),(R Z5050 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5493 u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2556 u117 117),Z6292,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3862⟩,⟨⟨Z689,(R (R Z5131 u20 20) u84 84),Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z5613 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2834 56),(R Z6550 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4371 u93 93)⟩,⟨⟨Z864,Z5240,Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z5743 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3303 126),(R Z6982 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4848 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z5288 u117 117),Z958,Z958⟩,⟨(R Z1976 u110 110),(R Z5784 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3353,(R Z7200 u75 75),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4975 u93 93) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R Z5418 u93 93),Z1182,Z1182⟩,⟨(R u46 Z2304 46),Z6094,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3613⟩,⟨⟨(R Z489 u90 90),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1558,(R Z5530 u93 93),Z1558,Z1558⟩,⟨(R u99 Z2642 99),Z6382,(R u99 Z2642 99),(R u99 Z2642 99)⟩,(R Z4120 u127 127)⟩,⟨⟨(R (R Z754 u75 75) u111 111),(R (R Z5165 u20 20) u84 84),(R (R Z754 u75 75) u111 111),(R (R Z754 u75 75) u111 111)⟩,⟨Z1746,(R Z5662 u127 127),Z1746,Z1746⟩,⟨(R u57 Z2941 57),Z6672,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4624⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4906 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R Z5317 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2041,(R Z5853 u117 117),Z2041,Z2041⟩,⟨Z3422,Z7481,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z332 71),Z5002,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),Z5441,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6160 u111 111),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3703⟩,⟨⟨(R u108 Z591 108),(R (R Z5096 u20 20) u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1614,(R (R Z5562 u93 93) u117 117),Z1614,Z1614⟩,⟨(R u56 Z2678 56),Z6446,(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R (R (R Z4173 u20 20) u84 84) u117 117)⟩,⟨⟨Z796,(R (R (R Z5186 u20 20) u84 84) u127 127),Z796,Z796⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5693,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u57 Z3022 57),(R Z6837 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4745⟩⟩,⟨⟨⟨Z163,Z4927,Z163,Z163⟩,⟨Z1116,(R Z5346 u90 90),Z1116,Z1116⟩,⟨(R Z2082 u120 120),(R Z5980 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3498,Z7659,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z368 71),(R Z5032 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1368,Z5466,Z1368,Z1368⟩,⟨Z2500,(R Z6228 u75 75),Z2500,Z2500⟩,Z3823⟩,⟨⟨(R Z651 u93 93),(R (R Z5115 u20 20) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1646,(R Z5597 u127 127),Z1646,Z1646⟩,⟨(R (R Z2744 u54 54) u61 61),Z6504,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4284 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5221 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1861 108),Z5725,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u126 Z3201 126),(R Z6891 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4766 u20 20) u84 84)⟩⟩,⟨⟨⟨Z270,Z4954,Z270,Z270⟩,⟨(R u7 Z1143 7),(R Z5374 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6030,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3564,(R (R Z7766 u28 28) u111 111),Z3564,Z3564⟩⟩,⟨⟨Z446,(R (R Z5058 u20 20) u84 84),Z446,Z446⟩,⟨(R Z1445 u84 84),(R Z5502 u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6308,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R Z703 u110 110),(R (R Z5136 u20 20) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5626,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6568 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4392 u93 93)⟩,⟨⟨Z884,(R Z5254 u117 117),Z884,Z884⟩,⟨Z1925,(R Z5752 u127 127),Z1925,Z1925⟩,⟨Z3318,(R Z6995 u28 28),Z3318,Z3318⟩,(R Z4812 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5297 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),Z5818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3373,(R (R Z7252 u28 28) u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z315 7),Z4981,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1202 56),(R Z5423 u93 93),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2321 u61 61),Z6108,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3617⟩,⟨⟨Z499,(R (R (R Z5081 u20 20) u84 84) u90 90),Z499,Z499⟩,⟨Z1574,(R Z5535 u93 93),Z1574,Z1574⟩,⟨(R u99 Z2649 99),Z6398,(R u99 Z2649 99),(R u99 Z2649 99)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z771,(R (R (R Z5171 u20 20) u84 84) u127 127),Z771,Z771⟩,⟨Z1755,(R Z5668 u117 117),Z1755,Z1755⟩,⟨(R u121 Z2950 121),Z6688,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4668⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4910 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z5326 u90 90) u127 127),Z1076,Z1076⟩,⟨(R u56 Z2049 56),(R (R Z5859 u117 117) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3428,(R Z7512 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z336 7),Z5007,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5446,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2415,(R Z6172 u75 75),Z2415,Z2415⟩,Z3752⟩,⟨⟨Z609,(R (R (R Z5101 u20 20) u84 84) u127 127),Z609,Z609⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5570 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2706,(R Z6456 u28 28),Z2706,Z2706⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z800,(R Z5193 u90 90),Z800,Z800⟩,⟨Z1831,(R Z5698 u117 117),Z1831,Z1831⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z6846 u28 28) u68 68),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R (R (R Z4752 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4937 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R Z5353 u90 90),Z1123,Z1123⟩,⟨(R u46 Z2141 46),(R (R Z5990 u28 28) u68 68),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3505,Z7732,Z3505,Z3505⟩⟩,⟨⟨Z387,Z5037,Z387,Z387⟩,⟨(R (R Z1390 u75 75) u123 123),(R Z5472 u127 127),(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨(R u57 Z2512 57),Z6244,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3830⟩,⟨⟨(R u46 Z656 46),(R (R Z5120 u20 20) u84 84),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1652,Z5603,Z1652,Z1652⟩,⟨Z2825,(R Z6524 u111 111),Z2825,Z2825⟩,Z4340⟩,⟨⟨(R u65 Z845 65),(R Z5225 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z5731 u127 127),Z1888,Z1888⟩,⟨(R u126 Z3208 126),Z6896,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4778⟩⟩,⟨⟨⟨Z289,Z4959,Z289,Z289⟩,⟨(R u7 Z1149 7),(R (R Z5381 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2281 108),Z6044,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3572⟩,⟨⟨Z456,(R (R Z5062 u20 20) u84 84),Z456,Z456⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5510 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2592,Z6332,Z2592,Z2592⟩,Z3883⟩,⟨⟨(R u7 Z710 7),(R (R Z5141 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5634 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6592 u111 111),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4415 u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5261,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,(R Z5764 u117 117),Z1937,Z1937⟩,⟨Z3323,Z7036,Z3323,Z3323⟩,(R Z4816 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30989 ok30989)
