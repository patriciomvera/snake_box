import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28253 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128653061865496) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 128655075131446) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178546321) (lf 7305703363693911605260) (lf 132505178546321) (lf 132505178546321)) (lf 3293453)) (node (node (lf 1695919) (lf 8855446047466539712540) (lf 1695919) (lf 1695919)) (node (lf 131953275011216) (lf 123159664394326) (lf 131953275011216) (lf 131953275011216)) (node (lf 69825498701911) (lf 855785094336987158) (lf 69825498701911) (lf 69825498701911)) (lf 3424597)) (node (node (lf 118209782145171) (lf 117656200593448) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911309471) (lf 1117004866230616140) (lf 105015911309471) (lf 105015911309471)) (node (lf 7584145481) (lf 96768029491236) (lf 7584145481) (lf 7584145481)) (lf 981868290710913048)) (node (node (lf 1302559) (lf 13690830900) (lf 1302559) (lf 1302559)) (node (lf 99740291179273090748661770) (lf 7305631303900850290696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16174948529) (lf 13557497930) (lf 16174948529) (lf 16174948529)) (lf 112158642372619))) (node (node (node (lf 1105927) (lf 8855464059666025971736) (lf 1105927) (lf 1105927)) (node (lf 102266259734699) (lf 119859250413626) (lf 102266259734699) (lf 102266259734699)) (node (lf 14430134467) (lf 122055186694156) (lf 14430134467) (lf 14430134467)) (lf 3195163)) (node (node (lf 14026940557) (lf 131948911951912) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 128657893703776) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843297) (lf 7010483408616565243930) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 101715094462613) (lf 126452293746728) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235375299) (lf 8486484176279750525014) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 108862791794726) (lf 1925227) (lf 1925227)) (lf 425995)) (node (node (lf 12819095707) (lf 1008918473160097844) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921869) (lf 8781397851398063046664) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 8191291226307494019142) (lf 8523817079) (lf 8523817079)) (lf 1117012563415990362))) (node (node (node (lf 83572548509830) (lf 1080949679992504348) (lf 83572548509830) (lf 83572548509830)) (node (lf 1433647) (lf 8412724206189379584058) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 93468420816916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326251)) (node (node (lf 10403111059) (lf 15033172008) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 136355548954736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789635) (lf 114359544709146) (lf 15369789635) (lf 15369789635)) (lf 3342703)) (node (node (lf 85231410240267290920763402) (lf 8412553061706957799468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 114360618450986) (lf 62129856929895) (lf 62129856929895)) (lf 13422878792)) (node (node (lf 123705863905425) (lf 117656200593460) (lf 123705863905425) (lf 123705863905425)) (node (lf 7449731147) (lf 114358336749576) (lf 7449731147) (lf 7449731147)) (lf 1117028512710705334) (lf 136348502573176))) (node (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 123158993305676) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275530) (lf 828747003898052630) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227975)) (node (node (lf 954848893111279762) (lf 109959619084328) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 102816351084699) (lf 9150611991234194735176) (lf 102816351084699) (lf 102816351084699)) (node (lf 127008828350631) (lf 108862389141536) (lf 127008828350631) (lf 127008828350631)) (lf 3219847)) (node (node (lf 981886983952621714) (lf 8043681230626878980140) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8486466154191170060422) (lf 1117019159881777254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407411994799) (lf 108863462883376) (lf 131407411994799) (lf 131407411994799)) (lf 16107044875)) (node (node (lf 15302230181) (lf 1080990361923141684) (lf 15302230181) (lf 15302230181)) (node (lf 62128917192781) (lf 7305604284502109274124) (lf 62128917192781) (lf 62128917192781)) (lf 3260675) (lf 83571339755544)))) (node (node (node (node (lf 286731) (lf 8855337958876459368472) (lf 286731) (lf 286731)) (node (lf 2751782921) (lf 9150503894947532996662) (lf 2751782921) (lf 2751782921)) (node (lf 8855446076609906966672) (lf 12349177868) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3244303)) (node (node (lf 2214731789) (lf 11543085096) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 131955757547606) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195727) (lf 999900282413105174) (lf 123710025195727) (lf 123710025195727)) (lf 3424599)) (node (node (lf 7896026202252887867526) (lf 119855223881768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015575691422) (lf 9150548947436481200212) (lf 105015575691422) (lf 105015575691422)) (node (lf 6912811049) (lf 114360215797796) (lf 6912811049) (lf 6912811049)) (lf 10470088732)) (node (node (lf 6375612447) (lf 15033172020) (lf 6375612447) (lf 6375612447)) (node (lf 120410282221763) (lf 6493992579054663139336) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 1071971072872398928) (lf 811091) (lf 811091)) (lf 116557293273172))) (node (node (node (lf 581639) (lf 85765396955164) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 128655343566906) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043744303020015894674) (lf 828747003763834900) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211553)) (node (node (lf 11879587985) (lf 954863182198259752) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 126459138850916) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520556703776) (lf 8191075029336124031002) (lf 193520556703776) (lf 193520556703776)) (lf 3391845)) (node (node (lf 88520954912905) (lf 136347898544168) (lf 88520954912905) (lf 88520954912905)) (node (lf 14295867587) (lf 8486511197877514797142) (lf 14295867587) (lf 14295867587)) (node (lf 1630363545429098538) (lf 8781587019075087368230) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 119855827861556)) (node (node (lf 14966841503) (lf 1008922871206674484) (lf 14966841503) (lf 14966841503)) (node (lf 14027432139) (lf 96766150443016) (lf 14027432139) (lf 14027432139)) (node (lf 8523800679) (lf 8781650087062056714310) (lf 8523800679) (lf 8523800679)) (lf 1053965465221333003))) (node (node (node (lf 900803498022609030) (lf 7822257242551085383708) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (node (lf 118211661586583) (lf 12349243412) (lf 118211661586583) (lf 118211661586583)) (lf 3375413)) (node (node (lf 14161240211) (lf 16107044904) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297241) (lf 8486457146985404858440) (lf 136901614297241) (lf 136901614297241)) (node (lf 1053968771944571074) (lf 6493992592248802672672) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3359091)) (node (node (lf 102815008792731) (lf 116559775957036) (lf 102815008792731) (lf 102815008792731)) (node (lf 98531217821735768159698950) (lf 9150612004428334268512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574767) (lf 855785096081817648) (lf 69826572574767) (lf 69826572574767)) (lf 14362402902)) (node (node (lf 1008894837821472912) (lf 1080983764853276724) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14966989007) (lf 828743704692031500) (lf 14966989007) (lf 14966989007)) (lf 16712122552) (lf 8412417942723020161048))) (node (node (node (lf 112160656195725) (lf 10470015004) (lf 112160656195725) (lf 112160656195725)) (node (lf 1450033) (lf 136353133035596) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 828750302432985110) (lf 122610245066955) (lf 122610245066955)) (lf 3162443)) (node (node (lf 1237015) (lf 1080976068271767592) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 1035937873914544200) (lf 102816283967642) (lf 102816283967642)) (node (lf 135805189808295) (lf 8191291205416773091360) (lf 135805189808295) (lf 135805189808295)) (lf 3408255)) (node (node (lf 15944730714125) (lf 8855464070661142249516) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453641) (lf 7453115184498247565320) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317913600174) (lf 114361021104176) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1032203)) (node (node (lf 1368103) (lf 1117021358502264884) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461298454544) (lf 8191048000041778364428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3482023) (lf 10200973336)))) (node (node (node (node (lf 1204359) (lf 8043744270026546003992) (lf 1204359) (lf 1204359)) (node (lf 3288670217) (lf 1035927978309894198) (lf 3288670217) (lf 3288670217)) (node (lf 5839167571) (lf 108861046964236) (lf 5839167571) (lf 5839167571)) (lf 3162391)) (node (node (lf 3288473609) (lf 94566456066088) (lf 3288473609) (lf 3288473609)) (node (lf 102266796662930) (lf 125358956118106) (lf 102266796662930) (lf 102266796662930)) (node (lf 122610245099727) (lf 8191246163922941165590) (lf 122610245099727) (lf 122610245099727)) (lf 3440987)) (node (node (lf 18143619768341) (lf 123153758814248) (lf 18143619768341) (lf 18143619768341)) (node (lf 1630403) (lf 8486511196778003169364) (lf 1630403) (lf 1630403)) (node (lf 8121000009) (lf 7674638259462424887334) (lf 8121000009) (lf 8121000009)) (lf 85770967695388)) (node (node (lf 4228112407) (lf 16107044916) (lf 4228112407) (lf 4228112407)) (node (lf 129207314800843) (lf 8191093033839028895752) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023651) (lf 108864402407486) (lf 2023651) (lf 2023651)) (lf 1035945571099918422))) (node (node (node (lf 1630343) (lf 1116978477548240924) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 8265042167208377647162) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922681647124) (lf 84672327663636) (lf 186922681647124) (lf 186922681647124)) (lf 3211559)) (node (node (lf 1204243) (lf 1008908577555300392) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 15301853284) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206689) (lf 828759098794573850) (lf 15101206689) (lf 15101206689)) (lf 3211625)) (node (node (lf 6789122479188201341064) (lf 1026915279751774252) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15369609417) (lf 9150621006130030886998) (lf 15369609417) (lf 15369609417)) (node (lf 131407411962027) (lf 96768432144426) (lf 131407411962027) (lf 131407411962027)) (lf 8456142859)) (node (node (lf 53328528744465) (lf 1080980466318344244) (lf 53328528744465) (lf 53328528744465)) (node (lf 114362968260748) (lf 12349145096) (lf 114362968260748) (lf 114362968260748)) (node (lf 7986798647) (lf 122059750096976) (lf 7986798647) (lf 7986798647)) (lf 123153758814219))) (node (node (node (lf 614411) (lf 837755301054070812) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 125357748158536) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951430) (lf 7674737328758622568468) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3424567)) (node (node (lf 46731190542357) (lf 954873077803057192) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475160) (lf 963880279876485192) (lf 136351858475160) (lf 136351858475160)) (node (lf 15369781412) (lf 96767761055776) (lf 15369781412) (lf 15369781412)) (lf 3252619)) (node (node (lf 120409073885339) (lf 125355869110316) (lf 120409073885339) (lf 120409073885339)) (node (lf 118211393167559) (lf 1117015861346893920) (lf 118211393167559) (lf 118211393167559)) (node (lf 110620845065368920025317422) (lf 12349472816) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 15033171979)) (node (node (lf 3422871587) (lf 1053965465221333044) (lf 3422871587) (lf 3422871587)) (node (lf 16040714443) (lf 5682272791614206427148) (lf 16040714443) (lf 16040714443)) (lf 1720444884563509310) (lf 9150287705672744402968))) (node (node (node (lf 1302673) (lf 900805695837372444) (lf 1302673) (lf 1302673)) (node (lf 62125695639569) (lf 123159530176596) (lf 62125695639569) (lf 62125695639569)) (node (lf 122060489244874) (lf 8191075027137100775446) (lf 122060489244874) (lf 122060489244874)) (lf 3391821)) (node (node (lf 84023517546404981246148614) (lf 1008922871206674472) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 483357) (lf 9150666034429723279432) (lf 483357) (lf 483357)) (node (lf 1108012517094375590) (lf 6494001601647080685604) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 83571943604235)) (node (node (lf 88521223397525) (lf 1116992771199516724) (lf 88521223397525) (lf 88521223397525)) (node (lf 13490512009) (lf 7674521149379438624776) (lf 13490512009) (lf 13490512009)) (node (lf 7584211025) (lf 891817192172601406) (lf 7584211025) (lf 7584211025)) (lf 981894678989979720)) (node (node (lf 88859811120685952352403462) (lf 136347898544180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085573321) (lf 7305631306099873546252) (lf 123709085573321) (lf 123709085573321)) (lf 3178761) (lf 1116976278525083672)))) (node (node (node (node (lf 872488965) (lf 8265123213309972791320) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 109963645616186) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698586323) (lf 8191264172823892541452) (lf 14698586323) (lf 14698586323)) (lf 3293463)) (node (node (lf 5436219409) (lf 119852807651368) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 136354072559706) (lf 1499191) (lf 1499191)) (node (lf 1008928926708973726) (lf 122055857782806) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3342687)) (node (node (lf 1261025489527685140) (lf 125352782102568) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 13624729795) (lf 9150639019429028773972) (lf 13624729795) (lf 13624729795)) (node (lf 8121098281) (lf 12349390886) (lf 8121098281) (lf 8121098281)) (lf 126452897726504)) (node (node (lf 10805829783) (lf 1008916274136809524) (lf 10805829783) (lf 10805829783)) (node (lf 1053962173398221003) (lf 7010510420318724866056) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1859763) (lf 130854635290686) (lf 1859763) (lf 1859763)) (lf 117656200593419))) (node (node (node (lf 79791760533807327459983364) (lf 10469408796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96768634470564) (lf 9150503897146556252218) (lf 96768634470564) (lf 96768634470564)) (node (lf 1761367) (lf 7674566191972782178324) (lf 1761367) (lf 1761367)) (lf 3326247)) (node (node (lf 10134659219) (lf 13690830888) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 15436071014) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 12349292570) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 828750302635278472) (lf 94566456131628) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125358017413314) (lf 1117010363788755030) (lf 125358017413314) (lf 125358017413314)) (node (lf 130857656139946) (lf 104465013653546) (lf 130857656139946) (lf 130857656139946)) (lf 12482723851)) (node (node (lf 123705863954585) (lf 1008923970718318644) (lf 123705863954585) (lf 123705863954585)) (node (lf 6376005711) (lf 108860778528776) (lf 6376005711) (lf 6376005711)) (lf 16712130743) (lf 1117019160485757030))) (node (node (node (lf 81000834017446539126980612) (lf 117658213859356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 136352864600136) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553853078) (lf 114359142055956) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3350935)) (node (node (lf 117108257235091) (lf 1035937872303685672) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576050203) (lf 9150593976835685220424) (lf 34638576050203) (lf 34638576050203)) (node (lf 6912794663) (lf 12349341728) (lf 6912794663) (lf 6912794663)) (lf 3449251)) (node (node (lf 120409073868947) (lf 136350985551916) (lf 120409073868947) (lf 120409073868947)) (node (lf 127008023044291) (lf 9150666049822886068324) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192090799) (lf 104465416306736) (lf 132507192090799) (lf 132507192090799)) (lf 15435874315)) (node (node (lf 55528357437477) (lf 1080989262411497524) (lf 55528357437477) (lf 55528357437477)) (node (lf 8781650092566125297862) (lf 82472767504396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1974497) (lf 954846689523728408))) (node (node (node (lf 1433735) (lf 8265105201110486532124) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 131955623329876) (lf 132503030833297) (lf 132503030833297)) (node (lf 999919527894007962) (lf 93468555034646) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244369)) (node (node (lf 118207768879251) (lf 116556688949288) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 9150539935839179931724) (lf 1564735) (lf 1564735)) (node (lf 8121016421) (lf 8781397866791225835556) (lf 8121016421) (lf 8121016421)) (lf 83571943735320)) (node (node (lf 87971467575444) (lf 1035930175722176564) (lf 87971467575444) (lf 87971467575444)) (node (lf 1663051) (lf 84671522357256) (lf 1663051) (lf 1663051)) (node (lf 1657386792661942320) (lf 936857586492899398) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 109959619084299)) (node (node (lf 126456052375686) (lf 117659958689846) (lf 126456052375686) (lf 126456052375686)) (node (lf 123709085556881) (lf 90169349013516) (lf 123709085556881) (lf 123709085556881)) (lf 3178765) (lf 109961363914776))))) (node (node (node (node (node (lf 155653) (lf 131951596797976) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 131953610063926) (lf 2751782949) (lf 2751782949)) (node (lf 8855446076609906966728) (lf 96766418878476) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3326221)) (node (node (lf 927837191354318982) (lf 9150593952646429409308) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1466419) (lf 125358687682646) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 891813891356016662) (lf 69825364451415) (lf 69825364451415)) (lf 3473749)) (node (node (lf 118209782210711) (lf 1008926169741606952) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015844192430) (lf 8043744303011894837332) (lf 105015844192430) (lf 105015844192430)) (node (lf 7584145449) (lf 909828290805055524) (lf 7584145449) (lf 7584145449)) (lf 1116976279532273688)) (node (node (lf 2214846491) (lf 14227767348) (lf 2214846491) (lf 2214846491)) (node (lf 113813212455107) (lf 7674566185375712411656) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507124760752) (lf 999910180299456586) (lf 132507124760752) (lf 132507124760752)) (lf 1035944471588290644))) (node (node (node (lf 73735) (lf 8855473066865280729112) (lf 73735) (lf 73735)) (node (lf 128654538801323) (lf 123157785346106) (lf 128654538801323) (lf 128654538801323)) (node (lf 14430134419) (lf 828744804740546580) (lf 14430134419) (lf 14430134419)) (lf 3244315)) (node (node (lf 10805715081) (lf 136347495333928) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 131956428636256) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332689952801) (lf 7305631313796454940698) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 88520954929289) (lf 1117021358502264872) (lf 88520954929289) (lf 88520954929289)) (node (lf 13758963907) (lf 8855419057754612645974) (lf 13758963907) (lf 13758963907)) (node (lf 61030076801067) (lf 8191246172719034187814) (lf 61030076801067) (lf 61030076801067)) (lf 109960223064116)) (node (node (lf 14966579355) (lf 1080976068271767604) (lf 14966579355) (lf 14966579355)) (node (lf 182524299550794) (lf 93467615510536) (lf 182524299550794) (lf 182524299550794)) (node (lf 8121147495) (lf 8781587036667273412678) (lf 8121147495) (lf 8121147495)) (lf 119855828156506))) (node (node (node (lf 900803498022609030) (lf 1116978477548339228) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288719403) (lf 8486511182484352008250) (lf 3288719403) (lf 3288719403)) (node (lf 12618104419007622332438) (lf 96766955749396) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211569)) (node (node (lf 12013723795) (lf 15301640232) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 16107159664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772475619) (lf 8191291202118238208026) (lf 15772475619) (lf 15772475619)) (lf 3441009)) (node (node (lf 85232590831888008332066826) (lf 8486340038001930223660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630687899719) (lf 1080983765792981082) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574827) (lf 8191291210914331230250) (lf 69826572574827) (lf 69826572574827)) (lf 13691314252)) (node (node (lf 725166411895472272) (lf 1008926169741606964) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6375989319) (lf 8191291192222633558024) (lf 6375989319) (lf 6375989319)) (lf 2039929) (lf 85772107743256))) (node (node (node (lf 112711552868493) (lf 128653330300956) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 125358016593996) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275482) (lf 7010456384819777716246) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260743)) (node (node (lf 116558434312338) (lf 954875276826345512) (lf 116558434312338) (lf 116558434312338)) (node (lf 104466155454634) (lf 8634112164368642523208) (lf 104466155454634) (lf 104466155454634)) (node (lf 135805726941383) (lf 8781541979780278698016) (lf 135805726941383) (lf 135805726941383)) (lf 3416479)) (node (node (lf 1286173) (lf 8043744281021662281772) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 9150666053121420951658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080995317913796814) (lf 8191246178216592326704) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 16644104312)) (node (node (lf 1867941) (lf 1117019159478976564) (lf 1867941) (lf 1867941)) (node (lf 53331750395921) (lf 7453178237092054122508) (lf 53331750395921) (lf 53331750395921)) (lf 3318163) (lf 774702702281457688)))) (node (node (node (node (lf 286739) (lf 8412670144302153367576) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 8855401025763917086774) (lf 26940786647049) (lf 26940786647049)) (node (lf 8855446076609906933904) (lf 999900281742016524) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3260687)) (node (node (lf 3288473613) (lf 1008900880973791272) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 136353804124246) (lf 12550856883) (lf 12550856883)) (node (lf 123710025195679) (lf 104463671476246) (lf 123710025195679) (lf 123710025195679)) (lf 3490135)) (node (node (lf 7896026205551489900678) (lf 1035951066443415592) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 860289795624386718) (lf 8265123246295321624660) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8121098341) (lf 122056797306916) (lf 8121098341) (lf 8121098341)) (lf 10469212171)) (node (node (lf 2080595991) (lf 15301640244) (lf 2080595991) (lf 2080595991)) (node (lf 129206375243971) (lf 828752500516749320) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 14899675230) (lf 811059) (lf 811059)) (lf 116556688949259))) (node (node (node (lf 1122439) (lf 10469310492) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 131953878499386) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 7010456383720266088468) (lf 1744981) (lf 1744981)) (lf 3244321)) (node (node (lf 14027071633) (lf 12482723880) (lf 14027071633) (lf 14027071633)) (node (lf 135802505339063) (lf 128658162139236) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321425) (lf 828752501724708890) (lf 15101321425) (lf 15101321425)) (lf 3424613)) (node (node (lf 101715631349909) (lf 11543150636) (lf 101715631349909) (lf 101715631349909)) (node (lf 15369609411) (lf 8855446079352376918102) (lf 15369609411) (lf 15369609411)) (node (lf 1630363545428901930) (lf 122056931524646) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 125353386082356)) (node (node (lf 8191210140627843104918) (lf 1026937269984591924) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912724082829) (lf 855785093397463048) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 8191291228506517274698) (lf 8523800663) (lf 8523800663)) (lf 1080987063388209163))) (node (node (node (lf 106507) (lf 7896044218846057807900) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 117661166649416) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068487) (lf 999900282278887444) (lf 135804653068487) (lf 135804653068487)) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 16643981352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630936) (lf 8855392028460266979400) (lf 12416630936) (lf 12416630936)) (node (lf 1876069) (lf 90170691190816) (lf 1876069) (lf 1876069)) (lf 3391859)) (node (node (lf 120407194837147) (lf 117659287601196) (lf 120407194837147) (lf 120407194837147)) (node (lf 113812943986883) (lf 1026943868799320160) (lf 113812943986883) (lf 113812943986883)) (node (lf 69826438324327) (lf 891813893100847152) (lf 69826438324327) (lf 69826438324327)) (lf 14630838362)) (node (node (lf 1008894837687255184) (lf 1117012562409111604) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 16040730831) (lf 7010429357724455305228) (lf 16040730831) (lf 16040730831)) (lf 69826438225983) (lf 8486204919017992585240))) (node (node (node (lf 112161729937549) (lf 8043681221830785957916) (lf 112161729937549) (lf 112161729937549)) (node (lf 26941055115281) (lf 13691240524) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610245066907) (lf 7010483406417541988374) (lf 122610245066907) (lf 122610245066907)) (lf 3195211)) (node (node (lf 47832447000599) (lf 1117004865827602472) (lf 47832447000599) (lf 47832447000599)) (node (lf 855786745484361882) (lf 8855491107652069310536) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108016365720846534) (lf 8781587015776552484896) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441023)) (node (node (lf 18143888187405) (lf 1026915281496997932) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528713) (lf 76974940848136) (lf 4899528713) (lf 4899528713)) (node (lf 1080995317645164718) (lf 8191291214212866113584) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 918844280247222283)) (node (node (lf 56628540153895) (lf 128651317035060) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912858317001) (lf 8781343810401557757964) (lf 114912858317001) (lf 114912858317001)) (lf 3514795) (lf 1008889885857579032)))) (node (node (node (node (lf 1597575) (lf 8265105198911463276568) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1053942376819408950) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 8781541968785162420236) (lf 6107603027) (lf 6107603027)) (lf 3211543)) (node (node (lf 5435957257) (lf 426024) (lf 5435957257) (lf 5435957257)) (node (lf 3557187621) (lf 126458467762266) (lf 3557187621) (lf 3557187621)) (node (lf 122610245099679) (lf 111060741341206) (lf 122610245099679) (lf 122610245099679)) (lf 3473755)) (node (node (lf 13745439023113) (lf 1035953265466703912) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 8634103163766457532500) (lf 1663171) (lf 1663171)) (node (lf 8120999977) (lf 96768163708966) (lf 8120999977) (lf 8120999977)) (lf 9060122664)) (node (node (lf 6375596055) (lf 16643981364) (lf 6375596055) (lf 6375596055)) (node (lf 129207314768067) (lf 8781388844198808289288) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 111063425695806) (lf 2023635) (lf 2023635)) (lf 1053959967663112203))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 9150485882748046737466) (lf 97318390292621) (lf 97318390292621)) (node (lf 22817710100) (lf 828750302298767380) (lf 22817710100) (lf 22817710100)) (lf 3227943)) (node (node (lf 1543675923) (lf 1035930175722176552) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 128658296356966) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709957996704) (lf 7010555466210603302938) (lf 123709957996704) (lf 123709957996704)) (lf 3359083)) (node (node (lf 720660063086346376) (lf 1035922479140732972) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15369674953) (lf 1035945570495938646) (lf 15369674953) (lf 15369674953)) (node (lf 131407411765419) (lf 8781442906086034505770) (lf 131407411765419) (lf 131407411765419)) (lf 12214919222)) (node (node (lf 10625473221738958618640) (lf 1117009263874179124) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1695823) (lf 999900281473581064) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 130855843250256) (lf 7986667575) (lf 7986667575)) (lf 1035953267681312868))) (node (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (node (lf 999917328870719638) (lf 108861583835156) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522871)) (node (node (lf 46732801155093) (lf 981894675969933352) (lf 46732801155093) (lf 46732801155093)) (node (lf 136351858475160) (lf 8265123239698251857992) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892455) (lf 8781442900588476366880) (lf 1892455) (lf 1892455)) (lf 3375481)) (node (node (lf 102815008776339) (lf 126455380754476) (lf 102815008776339) (lf 102815008776339)) (node (lf 127007486189767) (lf 8855473108646722584676) (lf 127007486189767) (lf 127007486189767)) (node (lf 110621361578709332299202606) (lf 999900284157935664) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 15301927012)) (node (node (lf 6644097059) (lf 1080987063388209204) (lf 6644097059) (lf 6644097059)) (node (lf 14966972615) (lf 828744804203675660) (lf 14966972615) (lf 14966972615)) (lf 1720444884026638398) (lf 774702701744554008))) (node (node (node (lf 1433745) (lf 8412670146501176623132) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 125358553464916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060489244826) (lf 90170020102166) (lf 122060489244826) (lf 122060489244826)) (lf 3457357)) (node (node (lf 84023517546408279781031942) (lf 1035944469373550632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434221) (lf 1080973870188331080) (lf 434221) (lf 434221)) (node (lf 1108016365720617126) (lf 828753601907441700) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1105931)) (node (node (lf 88521223397517) (lf 12482723892) (lf 88521223397517) (lf 88521223397517)) (node (lf 114912455614601) (lf 82472499068936) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584210993) (lf 936853188446388286) (lf 7584210993) (lf 7584210993)) (lf 1008916276754251848)) (node (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (node (lf 132505178595529) (lf 7453205258689818394636) (lf 132505178595529) (lf 132505178595529)) (lf 3211529) (lf 100065759117336)))) (node (node (node (node (lf 1409359877) (lf 981868290106933272) (lf 1409359877) (lf 1409359877)) (node (lf 129204361732267) (lf 112162668904506) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916739) (lf 8781559983183671934988) (lf 14295916739) (lf 14295916739)) (lf 3326231)) (node (node (lf 9731940489) (lf 123151745187880) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 14630764634) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708908190) (lf 130851950936086) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375457)) (node (node (lf 1261025489527668744) (lf 1053968763756265512) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 14161600707) (lf 9150666041026793046100) (lf 14161600707) (lf 14161600707)) (node (lf 7583899689) (lf 1071957877524906022) (lf 7583899689) (lf 7583899689)) (lf 11543085067)) (node (node (lf 12819112095) (lf 1053952271081603124) (lf 12819112095) (lf 12819112095)) (node (lf 1053962173263995074) (lf 7674593206973476683784) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1728691) (lf 111063962566726) (lf 1728691) (lf 1728691)) (lf 1008926169741606923))) (node (node (node (lf 79791760605864921497911300) (lf 963856087936040988) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96768634470540) (lf 954865384040333370) (lf 96768634470540) (lf 96768634470540)) (node (lf 47834326425623) (lf 87970862596116) (lf 47834326425623) (lf 47834326425623)) (lf 3195179)) (node (node (lf 10403094675) (lf 14227767336) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 131957099724906) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181492323) (lf 999900282681540634) (lf 7181492323) (lf 7181492323)) (lf 3506539)) (node (node (lf 828750302635262088) (lf 100067101294636) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 125358554284226) (lf 8412724223781565628506) (lf 125358554284226) (lf 125358554284226)) (node (lf 130857655943338) (lf 108863060230186) (lf 130857655943338) (lf 130857655943338)) (lf 900822189115768890)) (node (node (lf 88521223381137) (lf 1053959967663112244) (lf 88521223381137) (lf 88521223381137)) (node (lf 7449747535) (lf 8191246156226359771144) (lf 7449747535) (lf 7449747535)) (lf 16577781975) (lf 1080992560946429963))) (node (node (node (lf 81000834017453136398098442) (lf 119857237147676) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 13422805064) (lf 16040468655) (lf 16040468655)) (node (lf 9076798001593970114710) (lf 8191291198819703324692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 117108525670547) (lf 1053952271081603112) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276715) (lf 1008916276150272072) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029808136231) (lf 999900283084193824) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 837756402579759250) (lf 11543756844) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 127008023109831) (lf 1080989263351119972) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507192058063) (lf 8191210149419573297200) (lf 132507192058063) (lf 132507192058063)) (lf 15704580202)) (node (node (lf 55528894308389) (lf 1117018059967332404) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 6272586616372495335436) (lf 1712209) (lf 1712209)) (lf 16644964576) (lf 963853888912687128))) (node (node (node (lf 1695879) (lf 8855401011470265925660) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 136353669906516) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 828759098526138390) (lf 1826911) (lf 1826911)) (lf 3342673)) (node (node (lf 100615985504407) (lf 981902372551442472) (lf 100615985504407) (lf 100615985504407)) (node (lf 69823216705591) (lf 9150548943038434689100) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040457) (lf 93469494558756) (lf 6913040457) (lf 6913040457)) (lf 837753102634795032)) (node (node (lf 87971467575436) (lf 1080966172666970164) (lf 87971467575436) (lf 87971467575436)) (node (lf 58829979623499) (lf 6051252706886319079432) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194321) (lf 13289062470) (lf 16175194321) (lf 16175194321)) (lf 981896874993221643)) (node (node (lf 1035927981531652230) (lf 123157516910646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132505178579089) (lf 7453232280287582666764) (lf 132505178579089) (lf 132505178579089)) (lf 3195149) (lf 116558433779736))))) (node (node (node (node (node (lf 286725) (lf 136349643374616) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 136351656640566) (lf 26940786663433) (lf 26940786663433)) (node (lf 8265082710607389065360) (lf 8781442889593360089100) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162383)) (node (node (lf 1187857) (lf 1008892086894460956) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 126458199326806) (lf 3691421747) (lf 3691421747)) (node (lf 105784551419033653416149022) (lf 909828289865531414) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490133)) (node (node (lf 6715326495144419672198) (lf 1035947767908483112) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015844192414) (lf 8265105231896812109908) (lf 105015844192414) (lf 105015844192414)) (node (lf 8121016393) (lf 12349374500) (lf 8121016393) (lf 8121016393)) (lf 83571944439832)) (node (node (lf 2214846487) (lf 14362001460) (lf 2214846487) (lf 2214846487)) (node (lf 120410416455883) (lf 87970057289736) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 13960151120) (lf 974947) (lf 974947)) (lf 1080980466318344203))) (node (node (node (lf 188423) (lf 1080947481909264408) (lf 188423) (lf 188423)) (node (lf 128655344124075) (lf 125356808634426) (lf 128655344124075) (lf 128655344124075)) (node (lf 14698569923) (lf 7674521155976508391444) (lf 14698569923) (lf 14698569923)) (lf 3277083)) (node (node (lf 11879456905) (lf 8456142888) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 136354475212896) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520556818512) (lf 7674566195271317061658) (lf 193520556818512) (lf 193520556818512)) (lf 3539297)) (node (node (lf 101715631349911) (lf 128651317035048) (lf 101715631349911) (lf 101715631349911)) (node (lf 14295834819) (lf 9150566962934502342742) (lf 14295834819) (lf 14295834819)) (node (lf 61030076604459) (lf 114360350015526) (lf 61030076604459) (lf 61030076604459)) (lf 112159246352436)) (node (node (lf 12819095703) (lf 1117004865827602484) (lf 12819095703) (lf 12819095703)) (node (lf 1495239061920104460) (lf 828759097586614280) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147479) (lf 122059079008326) (lf 8121147479) (lf 8121147479)) (lf 119855223881739))) (node (node (node (lf 109960827576454) (lf 100066027552796) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719399) (lf 8855446063959214129210) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631495) (lf 855785094202769428) (lf 122609976631495) (lf 122609976631495)) (lf 3244337)) (node (node (lf 14161207443) (lf 15435874344) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 16644030584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007363) (lf 122056126218266) (lf 15504007363) (lf 15504007363)) (lf 3457393)) (node (node (lf 85232590957989897410068490) (lf 109962706092076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98530627489893313900199942) (lf 1117012562812010586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574823) (lf 122057199960106) (lf 69826572574823) (lf 69826572574823)) (lf 13690830859)) (node (node (lf 1008894837821505688) (lf 1026940568519524404) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14027448523) (lf 122054918258696) (lf 14027448523) (lf 14027448523)) (lf 25233924214) (lf 7526974227183351070744))) (node (node (node (lf 112711552966797) (lf 131951865233436) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 126457528238156) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224209946) (lf 84672461881366) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293511)) (node (node (lf 116558702747794) (lf 1008918473160097832) (lf 116558702747794) (lf 116558702747794)) (node (lf 104466155454618) (lf 8855473093253559795784) (lf 104466155454618) (lf 104466155454618)) (node (lf 135805726941351) (lf 111061412429856) (lf 135805726941351) (lf 135805726941351)) (lf 3359103)) (node (node (lf 18143888236565) (lf 8412697176895033917484) (lf 18143888236565) (lf 18143888236565)) (node (lf 1646665) (lf 1117021358905032810) (lf 1646665) (lf 1646665)) (node (lf 1080995317913796782) (lf 7674755358550294872112) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 16643981323)) (node (node (lf 15302230181) (lf 126452293746740) (lf 15302230181) (lf 15302230181)) (node (lf 62128917192777) (lf 7674539165976971395084) (lf 62128917192777) (lf 62128917192777)) (lf 3350935) (lf 94568200896536)))) (node (node (node (node (lf 548899) (lf 8486457120597125791768) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 9150548930943806783542) (lf 3288670245) (lf 3288670245)) (node (lf 8855446076609772716176) (lf 7453340366678639755276) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3293455)) (node (node (lf 5435957261) (lf 1026915279751708712) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 14362329174) (lf 12282388627) (lf 12282388627)) (node (lf 123710025162959) (lf 8191210135125922136086) (lf 123710025162959) (lf 123710025162959)) (lf 3359067)) (node (node (lf 7896026205551422750854) (lf 1053965465221333032) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1597507) (lf 9150566961834990714964) (lf 1597507) (lf 1597507)) (node (lf 7584129097) (lf 828759099599880230) (lf 7584129097) (lf 7584129097)) (lf 963856091224653852)) (node (node (lf 4228112411) (lf 15435874356) (lf 4228112411) (lf 4228112411)) (node (lf 129207314784459) (lf 7674584199774221926408) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 15973417070) (lf 679987) (lf 679987)) (lf 981902375571374166))) (node (node (node (lf 1237127) (lf 1008892084880736284) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 136351925076026) (lf 24741897609229) (lf 24741897609229)) (node (lf 22817710162) (lf 7305604288900155785236) (lf 22817710162) (lf 22817710162)) (lf 3277089)) (node (node (lf 14027202705) (lf 954865381221548072) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 131956697071716) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025113761) (lf 7674611231267590848538) (lf 123710025113761) (lf 123710025113761)) (lf 3457381)) (node (node (lf 101715094446217) (lf 900814488306352172) (lf 101715094446217) (lf 101715094446217)) (node (lf 15369674947) (lf 9150593984532266614870) (lf 15369674947) (lf 15369674947)) (node (lf 1630361895557480490) (lf 130853024677926) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 128651921014836)) (node (node (lf 1318945) (lf 1035944469373550644) (lf 1318945) (lf 1318945)) (node (lf 13758980237) (lf 891813890416492552) (lf 13758980237) (lf 13758980237)) (node (lf 8523800631) (lf 122059347443786) (lf 8523800631) (lf 8523800631)) (lf 1117015861950873696))) (node (node (node (lf 221195) (lf 8855274910680699322396) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (node (lf 122609976533143) (lf 104463537258516) (lf 122609976533143) (lf 122609976533143)) (lf 3473717)) (node (node (lf 1220629) (lf 1032232) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 8043744296414825070664) (lf 16644513974) (lf 16644513974)) (node (lf 195719848542244) (lf 828759099197227040) (lf 195719848542244) (lf 195719848542244)) (lf 3424627)) (node (node (lf 102814874558611) (lf 119858310889516) (lf 102814874558611) (lf 102814874558611)) (node (lf 118210990497987) (lf 9150639026026098540640) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826438324303) (lf 909828291610361904) (lf 69826438324303) (lf 69826438324303)) (lf 14630469643)) (node (node (lf 2617548835) (lf 119855223881780) (lf 2617548835) (lf 2617548835)) (node (lf 13893198023) (lf 7305577262904345001996) (lf 13893198023) (lf 13893198023)) (lf 1720444884563640414) (lf 8633778871607937433624))) (node (node (node (lf 81605370723245044590002182) (lf 8265042150715703230492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 117661971955796) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245001371) (lf 7674566193072293806102) (lf 122610245001371) (lf 122610245001371)) (lf 3342667)) (node (node (lf 84022336846697872777953286) (lf 963886874261880872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 483381) (lf 9150639012831959007304) (lf 483381) (lf 483381)) (node (lf 1108016365720846502) (lf 122056528871456) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473791)) (node (node (lf 2214830101) (lf 12214255668) (lf 2214830101) (lf 2214830101)) (node (lf 5436416009) (lf 7674512142180183867400) (lf 5436416009) (lf 5436416009)) (node (lf 1076488969238724782) (lf 122057602613296) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 954873081225707592)) (node (node (lf 88858040197222780681601030) (lf 1117024657037197364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 123709085573325) (lf 828750301761896460) (lf 123709085573325) (lf 123709085573325)) (lf 3547567) (lf 1026904284635496472)))) (node (node (node (node (lf 1597587) (lf 8855401009271242670104) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1080963974583681078) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 7674755338759085572108) (lf 6107619411) (lf 6107619411)) (lf 3227927)) (node (node (lf 3288604689) (lf 116553870114856) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 128657491050586) (lf 3557072917) (lf 3557072917)) (node (lf 1008928926708973774) (lf 114359276273686) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490139)) (node (node (lf 18143619768329) (lf 1080989262411497512) (lf 18143619768329) (lf 18143619768329)) (node (lf 1728707) (lf 9150611997831264501844) (lf 1728707) (lf 1728707)) (node (lf 6778593321) (lf 855785095410728998) (lf 6778593321) (lf 6778593321)) (lf 100064618266664)) (node (node (lf 6375858207) (lf 1032244) (lf 6375858207) (lf 6375858207)) (node (lf 981897982156300482) (lf 6494001586253917896712) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023603) (lf 114361960628286) (lf 2023603) (lf 2023603)) (lf 1117010364392734806))) (node (node (node (lf 40134926082057) (lf 8412490002516081475612) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 900822188511789114) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916693) (lf 7010483405318030360596) (lf 14295916693) (lf 14295916693)) (lf 3260711)) (node (node (lf 1812111379) (lf 102263037575208) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 131956831289446) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 96767358402586) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 828750302635278484) (lf 1080958476085526572) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15369674957) (lf 9150639020528540401750) (lf 15369674957) (lf 15369674957)) (node (lf 129207851638955) (lf 12349423658) (lf 129207851638955) (lf 129207851638955)) (lf 963870384875814966)) (node (node (lf 88521357631641) (lf 116556688949300) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436465227) (lf 104462731952136) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 8781650092559614853200) (lf 16712130791) (lf 16712130791)) (lf 1053967664244621323))) (node (node (node (lf 80999653353768227677749252) (lf 112160655638556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 128656283091016) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 8191246162823429537812) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277119)) (node (node (lf 46732801187861) (lf 1008916274136809512) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644513944) (lf 9150566955237920948296) (lf 16644513944) (lf 16644513944)) (node (lf 7449927751) (lf 855785095008075808) (lf 7449927751) (lf 7449927751)) (lf 3408249)) (node (node (lf 120407194820755) (lf 128654404042796) (lf 120407194820755) (lf 120407194820755)) (node (lf 127008023060679) (lf 9150621013826612281444) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192090855) (lf 1071957878195994672) (lf 132507192090855) (lf 132507192090855)) (lf 15301640203)) (node (node (lf 1351717) (lf 1117015860944044084) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 7305586270103599759372) (lf 16040714439) (lf 16040714439)) (lf 2040049) (lf 83566373699608))) (node (node (node (lf 1695889) (lf 8486457122796149047324) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 126458065109076) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122060489179290) (lf 7305658333195195957270) (lf 122060489179290) (lf 122060489179290)) (lf 3490125)) (node (node (lf 87421443301523) (lf 1053958868151468072) (lf 87421443301523) (lf 87421443301523)) (node (lf 434205) (lf 1117002667207360584) (lf 434205) (lf 434205)) (node (lf 9076870067985174806694) (lf 7674593222366639472676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 136348502523915)) (node (node (lf 86322065875085) (lf 963872580610506804) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027399305) (lf 7305604282303086018568) (lf 14027399305) (lf 14027399305)) (node (lf 62129856716849) (lf 12752191550) (lf 62129856716849) (lf 62129856716849)) (lf 1008916274136809483)) (node (node (lf 100067236438150) (lf 9150422830154240180278) (lf 100067236438150) (lf 100067236438150)) (node (lf 132505178579145) (lf 7674566187574735667212) (lf 132505178579145) (lf 132505178579145)) (lf 3227913) (lf 102264782405656)))) (node (node (node (node (lf 2483101701) (lf 1008889887871205400) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 116560715481146) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 114358605185036) (lf 14295916691) (lf 14295916691)) (lf 3424537)) (node (node (lf 10805715085) (lf 125351036878888) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 125359358771296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008928926440472734) (lf 6272613645666841002010) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408225)) (node (node (lf 88520954929301) (lf 1080990361923141672) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235342531) (lf 1117009264277127252) (lf 15235342531) (lf 15235342531)) (node (lf 8120770601) (lf 104464745218086) (lf 8120770601) (lf 8120770601)) (lf 900814492534374444)) (node (node (lf 14966595743) (lf 1080973869248479284) (lf 14966595743) (lf 14966595743)) (node (lf 1053962173398212802) (lf 91268592222216) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 135255098540210) (lf 8781560015069509140550) (lf 135255098540210) (lf 135255098540210)) (lf 1053962166686400523))) (node (node (node (lf 79791760605869320014209030) (lf 1026906483658752028) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95119165653132) (lf 8265105217603160948794) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232641372183) (lf 7305658332095684329492) (lf 52232641372183) (lf 52232641372183)) (lf 3260715)) (node (node (lf 12013707411) (lf 14362001448) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 136355146301546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504023779) (lf 104463939911706) (lf 15504023779) (lf 15504023779)) (lf 3285391)) (node (node (lf 1269787) (lf 102266124582956) (lf 1269787) (lf 1269787)) (node (lf 125358554316994) (lf 8486511200076538052698) (lf 125358554316994) (lf 125358554316994)) (node (lf 129207784521898) (lf 111062083518506) (lf 129207784521898) (lf 129207784521898)) (lf 963872583899070522)) (node (node (lf 123705863938201) (lf 1080981565829988404) (lf 123705863938201) (lf 123705863938201)) (node (lf 5302214727) (lf 7674755336560062316552) (lf 5302214727) (lf 5302214727)) (lf 16577781943) (lf 128651317035019))) (node (node (node (lf 81000834017453136196747268) (lf 123155772080156) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745452199) (lf 116561923440716) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 122055723565076) (lf 1794139) (lf 1794139)) (lf 3162439)) (node (node (lf 117108525703317) (lf 1080973869248479272) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276699) (lf 8486529204579442917448) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143526599) (lf 104464342564896) (lf 131407143526599) (lf 131407143526599)) (lf 3539321)) (node (node (lf 981871590655615122) (lf 7822320301741961707564) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7896134315035445444742) (lf 9150639029324633423974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192058031) (lf 8781505959779352690736) (lf 132507192058031) (lf 132507192058031)) (lf 15704342539)) (node (node (lf 55528894341157) (lf 125352782102580) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750395977) (lf 828747003226963980) (lf 53331750395977) (lf 53331750395977)) (lf 3187075) (lf 981868287690604568))) (node (node (node (lf 1433759) (lf 8265123215508996046876) (lf 1433759) (lf 1433759)) (node (lf 131953275027628) (lf 14228111444) (lf 131953275027628) (lf 131953275027628)) (node (lf 53332690034775) (lf 96767089967126) (lf 53332690034775) (lf 53332690034775)) (lf 3375445)) (node (node (lf 118208171548823) (lf 1008923970718318632) (lf 118208171548823) (lf 118208171548823)) (node (lf 11732412989545260630046) (lf 9150593979034708475980) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040425) (lf 828759099465662500) (lf 6913040425) (lf 6913040425)) (lf 10201653272)) (node (node (lf 86321998758028) (lf 102263037575220) (lf 86321998758028) (lf 86321998758028)) (node (lf 58829979639883) (lf 6125039683181291503624) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194289) (lf 1071965575314260038) (lf 16175194289) (lf 16175194289)) (lf 1008918473160097803)) (node (node (lf 1035927981531652230) (lf 125356540198966) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353737) (lf 7453250294686092181516) (lf 132506252353737) (lf 132506252353737)) (lf 3244301) (lf 123155503644696))))) (node (node (node (node (node (lf 548869) (lf 10201579544) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 12214845494) (lf 3288670247) (lf 3288670247)) (node (lf 8855378520966094717072) (lf 855785093665898508) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3211535)) (node (node (lf 1140957193) (lf 9150666010240467468316) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 128657222615126) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195735) (lf 12349259798) (lf 123710025195735) (lf 123710025195735)) (lf 3359063)) (node (node (lf 7895918115861830975622) (lf 1117012562409111592) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015844126878) (lf 8486466160781729382484) (lf 105015844126878) (lf 105015844126878)) (node (lf 8121016361) (lf 108862657576996) (lf 8121016361) (lf 8121016361)) (lf 819740903148535836)) (node (node (lf 4228128799) (lf 14630469684) (lf 4228128799) (lf 4228128799)) (node (lf 129206509478091) (lf 6125057697579801018376) (lf 129206509478091) (lf 129206509478091)) (node (lf 974931) (lf 999913478834339920) (lf 974931) (lf 974931)) (lf 1117009264881107028))) (node (node (node (lf 319495) (lf 774704900767809564) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 126456320278586) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 82473304375316) (lf 14698569875) (lf 14698569875)) (lf 3326235)) (node (node (lf 14026940553) (lf 12214255656) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 15033417824) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556818464) (lf 87971265249306) (lf 193520556818464) (lf 193520556818464)) (lf 3375461)) (node (node (lf 101715094462601) (lf 1117024657037197352) (lf 101715094462601) (lf 101715094462601)) (node (lf 15369576643) (lf 8412724221582542372950) (lf 15369576643) (lf 15369576643)) (node (lf 1630363545429098570) (lf 8191291208715307974694) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 117656804573236)) (node (node (lf 14966579351) (lf 981901273039798324) (lf 14966579351) (lf 14966579351)) (node (lf 182524098199564) (lf 7010555456314998652936) (lf 182524098199564) (lf 182524098199564)) (node (lf 8121147447) (lf 130855172161606) (lf 8121147447) (lf 8121147447)) (lf 1035951068658057312))) (node (node (node (lf 109961364447366) (lf 102265050841116) (lf 109961364447366) (lf 109961364447366)) (node (lf 4228259887) (lf 112163608428616) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631447) (lf 936849887495585812) (lf 122609976631447) (lf 122609976631447)) (lf 3309873)) (node (node (lf 12013756563) (lf 15704342568) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9150503904843137646664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442819) (lf 6125057710773940551712) (lf 15772442819) (lf 15772442819)) (lf 3482023)) (node (node (lf 87421711769747) (lf 112161729380396) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217785703672605851654) (lf 8855464099248444571744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574799) (lf 130853293113386) (lf 69826572574799) (lf 69826572574799)) (lf 14228185172)) (node (node (lf 1008894837821505680) (lf 1053962166686400564) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027448519) (lf 130851011411976) (lf 14027448519) (lf 14027448519)) (lf 16712130745) (lf 8043483061248158040088))) (node (node (node (lf 94568470151309) (lf 136349911810076) (lf 94568470151309) (lf 94568470151309)) (node (lf 16040583343) (lf 131955086458956) (lf 16040583343) (lf 16040583343)) (node (lf 1558295504352788506) (lf 8191048005539336503318) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342663)) (node (node (lf 116558702772373) (lf 1035940071326973992) (lf 116558702772373) (lf 116558702772373)) (node (lf 104466155389082) (lf 9150620998433449492552) (lf 104466155389082) (lf 104466155389082)) (node (lf 131407143297191) (lf 114359947362336) (lf 131407143297191) (lf 131407143297191)) (lf 3383707)) (node (node (lf 18143888236557) (lf 8486511174787770613804) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416071) (lf 1117024657439916144) (lf 5436416071) (lf 5436416071)) (node (lf 8855513644349823500462) (lf 111062486171696) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1106046)) (node (node (lf 15302230181) (lf 1080992560946430004) (lf 15302230181) (lf 15302230181)) (node (lf 101553901283135817486237712) (lf 84671790792716) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3449251) (lf 8412490000317058220056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150539907251877609496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 1026920779055136822) (lf 2751766537) (lf 2751766537)) (node (lf 1728595) (lf 7453376395475658784780) (lf 1728595) (lf 1728595)) (lf 3326223)) (node (node (lf 2214731785) (lf 1080958476085461032) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 123159932829786) (lf 12550824083) (lf 12550824083)) (node (lf 123710025162911) (lf 108861718052886) (lf 123710025162911) (lf 123710025162911)) (lf 3391835)) (node (node (lf 1253401) (lf 1080987063388209192) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 981901275455766612) (lf 5033746499) (lf 5033746499)) (node (lf 7584129065) (lf 7010555472807673069606) (lf 7584129065) (lf 7584129065)) (lf 1116978478555529244)) (node (node (lf 6375596059) (lf 15704342580) (lf 6375596059) (lf 6375596059)) (node (lf 120410416439491) (lf 90169080578056) (lf 120410416439491) (lf 120410416439491)) (node (lf 1666396739890462770) (lf 1071978769453793374) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008923970718318603))) (node (node (node (lf 1368199) (lf 1080949679992406044) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 12483280954) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681647124) (lf 7674539170375017906196) (lf 186922681647124) (lf 186922681647124)) (lf 3162407)) (node (node (lf 7674638256168252833928) (lf 963872580610506792) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 136354743648356) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321377) (lf 8191120065332397817882) (lf 15101321377) (lf 15101321377)) (lf 3506533)) (node (node (lf 101715631349897) (lf 954857684640104492) (lf 101715631349897) (lf 101715631349897)) (node (lf 14295867593) (lf 1026938371241181270) (lf 14295867593) (lf 14295867593)) (node (lf 131407411962059) (lf 8781650069469870669862) (lf 131407411962059) (lf 131407411962059)) (lf 9060728884)) (node (node (lf 53328528777241) (lf 1053958868151468084) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027432077) (lf 936849886690279432) (lf 14027432077) (lf 14027432077)) (node (lf 7986798679) (lf 130855440597066) (lf 7986798679) (lf 7986798679)) (lf 123154363039840))) (node (node (node (lf 352267) (lf 9150422815860589019164) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 123158724870216) (lf 4228243495) (lf 4228243495)) (node (lf 135804653068439) (lf 7453376399873705295892) (lf 135804653068439) (lf 135804653068439)) (lf 3506485)) (node (node (lf 29139004497941) (lf 918844280247222312) (lf 29139004497941) (lf 29139004497941)) (node (lf 136351858475160) (lf 8855401035659521736776) (lf 136351858475160) (lf 136351858475160)) (node (lf 15369789605) (lf 7674638256163890004000) (lf 15369789605) (lf 15369789605)) (lf 3506547)) (node (node (lf 120407060603027) (lf 123156845821996) (lf 120407060603027) (lf 120407060603027)) (node (lf 127007083520195) (lf 1080987064327864416) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438291535) (lf 936849889374634032) (lf 69826438291535) (lf 69826438291535)) (lf 15033491552)) (node (node (lf 2886000675) (lf 1026943867054456884) (lf 2886000675) (lf 2886000675)) (node (lf 14966972619) (lf 81373255860236) (lf 14966972619) (lf 14966972619)) (lf 1720444884563640382) (lf 8855139800492854706200))) (node (node (node (lf 1187975) (lf 9150485866255372320796) (lf 1187975) (lf 1187975)) (node (lf 62125695672337) (lf 119860995244116) (lf 62125695672337) (lf 62125695672337)) (node (lf 120410684874907) (lf 87970996813846) (lf 120410684874907) (lf 120410684874907)) (lf 3375437)) (node (node (lf 84023517438318590189256710) (lf 981901273039798312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 483373) (lf 1053952272424058952) (lf 483373) (lf 483373)) (node (lf 1071983720075411622) (lf 130852622024736) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506559)) (node (node (lf 1946329101) (lf 1026920777309929524) (lf 1946329101) (lf 1946329101)) (node (lf 14027399367) (lf 81372987424776) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 130853695766576) (lf 1974385) (lf 1974385)) (lf 963880280480464968)) (node (node (lf 88859811084653856798556166) (lf 131949851967540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132505178595533) (lf 7010483400919983849484) (lf 132505178595533) (lf 132505178595533)) (lf 3383707) (lf 1035911484024455192)))) (node (node (node (node (lf 13020315782) (lf 963853891597418520) (lf 13020315782) (lf 13020315782)) (node (lf 90068884532267569981440010) (lf 1116992771602710582) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 111060070252556) (lf 14430150867) (lf 14430150867)) (lf 3277079)) (node (node (lf 5436088337) (lf 117653515960360) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 131956025983066) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8265145767599913156766) (lf 8191291199919214952470) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3318163)) (node (node (lf 18143619751945) (lf 1117018059967332392) (lf 18143619751945) (lf 18143619751945)) (node (lf 1859779) (lf 1026937271729553492) (lf 1859779) (lf 1859779)) (node (lf 8121098313) (lf 891813892429758502) (lf 8121098313) (lf 8121098313)) (lf 125353386082344)) (node (node (lf 10805829787) (lf 918844280247222324) (lf 10805829787) (lf 10805829787)) (node (lf 1053955576194228418) (lf 828753600028393480) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1859795) (lf 122058542137406) (lf 1859795) (lf 1859795)) (lf 117656804900950))) (node (node (node (lf 79790579942186610048679940) (lf 8486276978811053899804) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390243469) (lf 8265060181606887161914) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295908500) (lf 7305631310497920057364) (lf 14295908500) (lf 14295908500)) (lf 3309863)) (node (node (lf 1812127763) (lf 13422362664) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 136354877866086) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 936849887898239002) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 828746454143238280) (lf 1116987273641361452) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 116561924391106) (lf 1080981566769725526) (lf 116561924391106) (lf 116561924391106)) (node (lf 130857656139978) (lf 999900283755282474) (lf 130857656139978) (lf 130857656139978)) (lf 12483354682)) (node (node (lf 123705863954589) (lf 981902372551442484) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436465223) (lf 7453376393276635529224) (lf 5436465223) (lf 5436465223)) (lf 16712130775) (lf 125352782102539))) (node (node (node (lf 81000833945388945089052676) (lf 116558702215196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 131954818023496) (lf 11879702695) (lf 11879702695)) (node (lf 1108003719927611542) (lf 8781541973183208931348) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309887)) (node (node (lf 86321931657363) (lf 1026930672914726952) (lf 86321931657363) (lf 86321931657363)) (node (lf 1531963) (lf 981894678385999944) (lf 1531963) (lf 1531963)) (node (lf 7449927719) (lf 891813892027105312) (lf 7449927719) (lf 7449927719)) (lf 3424633)) (node (node (lf 120409073901723) (lf 131952938975276) (lf 120409073901723) (lf 120409073901723)) (node (lf 118211393151171) (lf 1053967665586847844) (lf 118211393151171) (lf 118211393151171)) (node (lf 132507192090831) (lf 7453340386469849055280) (lf 132507192090831) (lf 132507192090831)) (lf 15436144742)) (node (node (lf 29140078370853) (lf 123153758814260) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040845519) (lf 7453160222693544607756) (lf 16040845519) (lf 16040845519)) (lf 2040033) (lf 10200875032))) (node (node (node (lf 1302663) (lf 9150539909450900865052) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 128657088397396) (lf 132503030849709) (lf 132503030849709)) (node (lf 120410617757850) (lf 91269531746326) (lf 120410617757850) (lf 120410617757850)) (lf 3178833)) (node (node (lf 100615582834835) (lf 1117009263874179112) (lf 100615582834835) (lf 100615582834835)) (node (lf 368669) (lf 8412670172889455689804) (lf 368669) (lf 368669)) (node (lf 7584145509) (lf 8191102056431446442020) (lf 7584145509) (lf 7584145509)) (lf 702645113813434392)) (node (node (lf 720662262378037388) (lf 1026922976333217844) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 114362699792520) (lf 7674539163777948139528) (lf 114362699792520) (lf 114362699792520)) (node (lf 7583965233) (lf 1071961177267748926) (lf 7583965233) (lf 7583965233)) (lf 1053952271081603083)) (node (node (lf 126455515504774) (lf 109963377180726) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724066449) (lf 87970325725196) (lf 114912724066449) (lf 114912724066449)) (lf 3293449) (lf 8264979098121896673304)))) (node (node (node (node (lf 1409392645) (lf 8486529178191163850776) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 117660227125306) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698602707) (lf 8781587004781436207116) (lf 14698602707) (lf 14698602707)) (lf 3522841)) (node (node (lf 11879456909) (lf 126450682724392) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 126458870415456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1004422578034032798) (lf 828750302701420570) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440993)) (node (node (lf 84122774184073) (lf 1117019159478976552) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161633475) (lf 8412697199984778100822) (lf 14161633475) (lf 14161633475)) (node (lf 13282196226605658701896) (lf 7674737338654227218470) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 1105972)) (node (node (lf 10671579287) (lf 109959619084340) (lf 10671579287) (lf 10671579287)) (node (lf 1679437) (lf 8191102041038283653128) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 114362497499206) (lf 2023543) (lf 2023543)) (lf 1080983764853276683))) (node (node (node (lf 110511187435657) (lf 1035913683047710748) (lf 110511187435657) (lf 110511187435657)) (node (lf 96768634421388) (lf 8265123232001670463546) (lf 96768634421388) (lf 96768634421388)) (node (lf 12618104422856248672326) (lf 91269397528596) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309867)) (node (node (lf 14161191059) (lf 14630469672) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 15704506474) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772459235) (lf 8191210137324945391642) (lf 15772459235) (lf 15772459235)) (lf 3309935)) (node (node (lf 50031738724379) (lf 7379535393577343860780) (lf 50031738724379) (lf 50031738724379)) (node (lf 125358554317000) (lf 8855446081551400173658) (lf 125358554317000) (lf 125358554317000)) (node (lf 1957999) (lf 8191264189316566958122) (lf 1957999) (lf 1957999)) (lf 102263642112058)) (node (node (lf 123705863938193) (lf 1117010363385823284) (lf 123705863938193) (lf 123705863938193)) (node (lf 6375989323) (lf 111059801817096) (lf 6375989323) (lf 6375989323)) (lf 16577650871) (lf 131949851967499))) (node (node (node (lf 95118293082253) (lf 125354795368476) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 117661435084876) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 5903651740395191353366) (lf 52232909840411) (lf 52232909840411)) (lf 3211591)) (node (node (lf 85772108734610) (lf 1117002666804314152) (lf 85772108734610) (lf 85772108734610)) (node (lf 105015911211163) (lf 8855464086054305038408) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143526567) (lf 7674737335355692335136) (lf 131407143526567) (lf 131407143526567)) (lf 3187075)) (node (node (lf 981886983952629915) (lf 7896107278036934131756) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8486430125394151096454) (lf 9150666050922397696102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411994831) (lf 7674737344151785357360) (lf 131407411994831) (lf 131407411994831)) (lf 16107233392)) (node (node (lf 1409189) (lf 1053968763756265524) (lf 1409189) (lf 1409189)) (node (lf 62127843418185) (lf 7010456379322219577356) (lf 62127843418185) (lf 62127843418185)) (lf 3252619) (lf 1026904284635398168))) (node (node (node (lf 1695903) (lf 8855419025868775440412) (lf 1695903) (lf 1695903)) (node (lf 131953275027600) (lf 119861129461846) (lf 131953275027600) (lf 131953275027600)) (node (lf 69825498701915) (lf 8781442895090918227990) (lf 69825498701915) (lf 69825498701915)) (lf 3391829)) (node (node (lf 118209782161559) (lf 1117010363385823272) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911309487) (lf 9150666036628746534988) (lf 105015911309487) (lf 105015911309487)) (node (lf 8121098343) (lf 7674638258362913259556) (lf 8121098343) (lf 8121098343)) (lf 963853892201398296)) (node (node (lf 87971467526284) (lf 13422362676) (lf 87971467526284) (lf 87971467526284)) (node (lf 99739700883462732043010058) (lf 6493974564656153624584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507191877809) (lf 936859785516154954) (lf 132507191877809) (lf 132507191877809)) (lf 1053954470104891403)) (node (node (lf 26940786663461) (lf 126456051843126) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085524113) (lf 93467883945996) (lf 123709085524113) (lf 123709085524113)) (lf 3260685) (lf 125354526933016))))))
set_option maxRecDepth 524288 in
private def p28253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1441bf40578096015a02dc04b00b51af61f083a2842f013c10b46ab8db21b32344c6d90d11194636c86508c3b1b6430e46a38db21aaa338c6e30ce119a636f8e7c8cb71b7c334461f8cb6187a350c6a30d411a5635186948d171a8c34546858d461a1233ac6a30ce91ae636386b88ce71b1c33946ad8d8e1ab22f0c6e70bc11ace37386b28cb3196436046998cb21a6233dc6590cf51a5e34b86be8c5b1af4316458f8d9e163a2f0c6c90b1d003e2f0800e9ca302dc0128e509d43060c7504ea981363932091c02b024507d601781f483f300bc0fc41f7805e07da0fdc02f03f50d7e018835e820b00b4082410b805a042a086c02d021901260158048821300b40844107805a041a1b0c03106c10d76018835c8c77048431d4df9863237e20fec02f03f93a9e13386d09d4b18ac0d94ea3805a066409281048c6b0664016811d0c693a8602680b502ca050274fc4c7002d18c604886309ce70634013829b1ce50d8e01883628c7b126c24e841f08ed189631e86248caf1a5c32b49638902258a336c6590cd93a76059811101d93a6e00a833c9d3303dc0654e9781fa115a74ac35508ad39961b38e649d2709842b6404580560112748c3d309e9182e177884680db182c0364e8f815a3a061e480828cbb19742f846e1804601442f18e808cbf188432f466b8cbe1b843354e8d84aa020a302c02300da181436f85f1007600147224e8b84f2020a744c09f1d0f00bc12b80829d0b0a6c0014e8380ea09fa02cc01900b13a061da8023061e0da41a345df81220f0c26c85de8cef19dc1f3460f8c1e01b273fc4a31bbd177e108836b0046177a31fc1150c7d39f6302806c9c8b39140f746cb8dc61b2c2c74e498046080400e80368c6f04540478205048a000a005c4a307d1000e01180030d2e18dc0f6800b000a3922001c0230bee186400146558d7a195273dc6150c4539e6040840a8c7702e431d46678cb2199a73bc23503bd181e303806c9bbf01b41f48ddf0c0939d609582d48bfb008c0438055007217d62fa85fc9ce702dc0764a35933e0bb451a4e71882a11f42314e69805e39a2737c259060d39b6209842c94530bb4514463f8046023c0c281b301da1854315463d8d7a18f2301c67b0cb2180a300c63f0d2e1802735c09f046e09ea020c07100ee0102720c4131c8117ae2f586849cd3095c0fa4e678dd21a3e371868e881b129c20685c48daf1b6436b460d8c1a01b2730c68b0d461bba33fc6e30cfd395e2d584810ba10c2e0d0830a8dcb1b9c3728e3a8247028c09180408da30f2c041466187ae126a31dc02d034a0aa408246338da218ca2fac6d10be918c60138205003600da2fdc6e10bf518be0278027039e398410a86310bcb1b8431d45e38cce01b42f2860e8bbb18bc31b85dd0bc617c43328e568c13182403645df80da181430485dd0bbe17c43308e579cae00ea732c06d068e1824731c6d10cc139860e781ee9cbf0c3c21e83489cbb02dc72c4003806e000c07646438bf61b843214e5b878a020a72cce5900d9185636886149cb3182c6fe80ec8c8f178c3234e57800e0d1a308c6df0c213956131802f054e07d2729c6bd0c49391e723862e9ca3062c0764e4f84c60b0a726c02b0081188637086208cbb1b7c32e4e4b80e209ea31ac0b90209185e30b86bd0c69392607680370c22391e36f85f08d6b1ba437186b49c8b18dc03685e30c19390e017826303e9011e01580468d8b00bc13181f68bd317a4362430587a6127a181c30500fa0c0a329c07f060d17b62f686529c8310bc71fc6850b8a17ae2f586da8bdf17bc3724e3d81fe0b0a71dc5a10ba117be2f786d30b890d0e2d78343087d38e60d483071c6f020424e4e358b421712719c4a708221a7c718c681085d38be2d685d09c5b1294715c67f0dc61a72714c4171c4f037421b46498dca1b9c3244e25882610ba366c6cd0b1d1a0636c86809c470324063859c9c4319f4346c6e70d19387e34686e70da5179e2f38651053938762c786910db21b3270dc43f0cfa1a1e37386869c33385c2ce464b8db2192a70bc0150991385613082229c2716cc708c0eb0881383e252840d8dae1b6434f4403880601d42064e0d882210b2705c015066d382617282e91c0f097c1114e05805602940204ddb8632376a57bc3cd06320e72471c8e315f2144c57b4e0397820d9c5dc4e0180e201d424d4df59bea17226ffc03106be16ec1ae40438056028c09480428cc7198c6fec6bd0c2d37ee03d801688a716ec2298031079a0d7a6fcc031079a0d726fbc3cf073937d62db84949be70f5c0414df1817e10a26f7c5910b2e11526f6c5b50b9137ae00a80e48397028c015812f008107160e58071038937a61e4840a9bcf09fc6f2c07d038d378e01580a500893786054827e9bbf1b7c33b4ddd84b615aa6edc3cd0729116622c859308a537661e4840b00e2126a6ebc45508a616ec24c4dd18626374224cc3c700620dbc188835e892b126403f84949bab00ac05383750089374e0ce84ad0792126a6e8c3a9078a0e526e7c447026937361bd852a8d531b8c3544dcb8b36164c0cf81a1058137261bd84669b8f02fc064817887e30fc41ff80829b8b173c3698dc38dce1b926e0c5a50b8936fe064815c9b7b165c2c984f109d609940fa4dbb8b4e17126dcc41b083a005a0fec25d03f936de23e841508c1) (q (ReplayFast.packedGroup 6 0x2dc079465986421672320c06f0c5f0c4c00b411d823a041a0f8c24903e1181e1bb83388bcb06440794271870a3c02137c09b008909ae01484db042b014429281cf042a1b340f7862f0c7209bc32c8550842b09ac10a86410bca196430382710aa109ae136826b186a15423e4c17b02fe02ec0b0452f87a214bc19083968e571ae434947178e2e1cac3e480d310e51cae06780d510151c5e3f6883d01a226aa389c7130e2e075c395471383ba07643894fed882e3fae2df859c9fd316fc22a4fe783363e4a7f1c47f1fc616242c38fe58a4e1ad42e64fe388fe3e147ea4fe18b1210ba7efc58909993f7633a86ae9fb712fc10d85389fb316fc2284fd7870e0ec27eac47f08c13f4e032823a9fa30c9c00b4ee99dd200ea7e7c67d18531a1c220458f8b1e1a142164bc9986630a40b38bc89d2b16ec74a45538aa630d634b860c98570dec2934bef86f611825e5c37b0a591b7620c84768bdb17b45e58c3502d22fba2f3c5e70dd517b66158ca0853b0a742f686dc8beb11fc2314039803200e42fa805897cb05ac0b28be49f9b1aac3754c2b985605ac5ef4bcb82ca059c5e54fcb82d22fda7e4c25d03ed3f1e12b81f69f8b36dc7e1c47d1f831a3c34e84a69f7f013c121860c9f7b127403884089f7701441df86689f7316a42e74fb781523ed60cd80829f6702a47d8c19d01053ebe12a823104413eb60518e4c9f5714442858ae495bf13fc28284f915bd3ea637286d29f4f104c2314f9b805a3e6a7d2c41f1e653e8e25c84cc9f3f0b4c0cd8f9e9f43399c2314f9f8bae07227cec11318f93e6e01884589f3309641844f978bea01527cac12b02f93b3e04380191d9212b420281631d9d3e4e12f80829f23031c0b041418316050473d80ee9f1f13147c6c5bd0b39190e32182749f17067c060810c9ecb0f347b24f89894a1a7433f84329f0f0be410982e29f0b1a5437786930d72150c29385850b990a0618382dd1d8909f6140807304f93e0e032817e913b3e0c44e88a30a1e276a44ec5190a1622727c1c9ed1142144c4ec4f8180d208ea7bfcf7b09023df633e8dc30b993dee208842e9eeb10447ba4f798902395c7bbc4a70d421bba7bace57085e3dce34086ea9ee316847204f6f883e11ca7b6c5430b9d3dae12f83089ed30f5c2b54f67814210227b2c31906bd3d8e1d68f6186260cda7afc673074d3d7620c84369eb710447acc67f08593d5e0328f5582a205f27a9c53f0b993d46338869c9e9f03fc7a6c5bf08b53d2e2df82c08d671acc79e4f498d0210b27a3c6b90a593d1618a83369e87105c21b4f418b7e03fc1604f3f843a0ba279ec5430a553cee25f85368d671acc3374f398cfe120479bc69d09493cd62df80ff08a93cce0a884729e6311fc2324f2f8db61712718c4131c621a42796c25f060d3cae26080169e530f6c2524f27883211c2745c2771d153c960df81b701053c8e10e85389e4312fc2684f1f843a0b8a78ec6730d253c6e028804b07493c6636b86b6874b0f841d24f179ce23c5634886d70b893c4e25c852c9e23104c233430b84be0b7c1854f0f80a20f043344cbf813a020a646c3130739319e633818b1919319e6338c63032632fa633c191031a06546334ec981563b22646c18f031a323232ec3470cba00ea740c19d01563a02786c025087a1b1c33180f29e17007c01280891e161afc308c6110bf13c2e0b580549e13091c17e4f07898614da782c2470c1a195c17e4f039836136c6074f018922107c2384eff833e03040ad446b88d636fa77ec12102093bee0c8829b01d93be620f848708e13bde05d819702e2056a77ac15b02be03242384ef383320722778c19b03913bbe00a80bd017e0d8c271c4dd09c61672776c57f04fd1326264859c9dd73aa40bb431b863a0c6c2ce4ee99c8e07ba773c6e1066d3b961e3835e9dc71aac34884609dc318cc0f64edf85da0502725c07d1c9539260e68e491c8e07b276ec02d034a020a76dc25904f53b6625681c89daf02e409080de9dab069c0824ed3814a39f2768c58104fd3b3e1cf80569d9b176413f4ecb81021012764c4ad038d3b1e16c818d02813b16183830905160ba26f9c1a91be53b0e2b58569098614f2760c55701053a9e0d2802d1d4d3afe370833a9d7b07bc00683469d770f5c74e4eb985760ad42ce4df384ce37ca75bc4bf0a793ad626184f09d6712c420246018032021c3004eb18d1a1a6c2524dfd878e0d7230bc61703e1003e6fe800e9d5f0f1c2024ead85320b32755c311066d19de33486769d3b099c2b54e7d825a3932312c31106c5085e0a08625042d397e05c81049c8b099c1834de781420ebc03546e786220cea371c2990595180602a860104291b8618b83150b391b7e13383088db3028c0948e4c8d9f1a8425242c58156101215ec2bd0b2a0b12366c0271c89177e12285de8d930ef437045dd80521772229c45308a9002e1dc800a8d8f0efc72f45fd809617f2360c0a91bcd1afe0c28e9c8c6f061431b405980960162317c2490c5d00ee011803a806f008c01b4039804600e201ec02300790506026814083db009c0f6405d8096017210ac04f0429050e0268142828b01340a2434780520d1a02ac04b00a90e060288380868b00a41a2434980520d220f8c02703e107be01381ee81e7009407940ef804a03ba078c02501e103b601280ec86ff) (ReplayFast.packedGroup 6 0x512123c247013215dc6ef40038be6000c1b5802d00562dca242c17300d10f0e2f785cc81e31554277405d882613ca02cc16b02ca2f9a001c00306d617ca001c0030be603341b2802b00b20edc1de8bc118ea2efa02cc7a70056000c066802d00b204cc5c2802f173a17cc3d986f1030a00ac05983650042017472c809701122f043dc8b6a80bb00bc0158b9d048a09445d48bc71dda1eb202cc5f30f5a0d9403d806f000617cc3d383c3080a0e7c01580b300f201dc0e38163090a2dac00f8059087203c430985fb00ba015c113808b04f62ea2078c02b005e2e7403c80771df603c45da82990611016601585f300ee000c3d383c300f6401c02c85f2890b0d943dc43c3816601dc037802b002212842568f9b178a064c1e1843d0c621bfc30d81bd0d321c34242845d02ba2de40b4845f16d62efc1d580688f4f00ac001810f02222e143d384b120311ee603d806f075e3e2420246f79b1e360c2928d368c63064c21e80ee8be71bdc80780311802358437b8003201e17cc018836500f601bc3dc8eb303a517ce62880cd06ca00c40e98c1118ea044c048807b00ee01bc018802f004234846cd82450c6217c42f985fb1d9e303c6d24c7580260ea46e88f5d066d303e0c98fba980300c41b281d300f601bc258858108152f560c887128f730ebc0e946f78dee00c467046f78dee1ee23c1c4110d17169421f868b1e5d1bde37b8185005a00c40c48c91201e000c255802d006200bc63a8117011e006c1b2807b00de10141cf8209006e0ebc2f98bd50bf63ab237bd00f00060d9403d806f0dee1014205878320160e7c08b808f003600c401085810af6082401b85f10be617ec7568c01182609141d48f0f181d402e03d806f06ca0ebc20246f78dee0d9403d806f075e3e262ec84068def403c0018117019a00b4015817f1f1204cc37b4f8980063e240b5803118213e260b1806f1da30ebc0344ead82d6022402b4e858b7e0b1a724c031005e16ec27841ed853618da0e6c1cd03d9341e018802d0b2e164422d4ca38b36314e2ca845a89e717ac2164003800613cc3d347b385320a6c6518bb489e70dac01881d280071ecc1b5800280b310f43a44003806200bc6908031005a323c27980311ac2016427987b318a600c4001811509623382001c2450f66081404880590326000c742829900623644651c07900ee0c22629c36b06ca01ec0378405073e00c4017802d004200446298d61191e34840488193040a09141d483af1b3630447dd80190bf217c402b803702c6043c06f47b380b211ec018802d00562ee45b9843d201513ce018802b09e61ecc3d6c36b0f4d13ce03c806f1da10d2617a870c80b301641a484f28403080472443498bb21eb41b58031069235823d6c36b006235ec3c18c510bae00c43d68ead0c6d3146018802d191d1eb66d284af19c113ce27987a7806200ac70144f380b212ac806434980f201bc13f41e582a23fca02cc1e506d60d2402c86f90f5a314403d807709e61274806434980b200ac6518bc503ca0d940188013066e380c1cf802b07522efc017802b173a0d2426c87a699470dac0f2c0590df21eb40f28c518a0a1e9a3dcc03100561ece0e98bb88f0700c40178d2083a70db46cf41d183a607442f0405989420164018802b1772016480883650df201ec037802f00562f045e28b9d080a13641cf83a9177e0d243dc8f890f660cd43c14c3d897a13423d9c5050a221eca38cc5970b22115a389c24f1d0919ae17a870e89e716ec38a41e580f601dc0188da5093a16ec611405989e6328c808807700de00c41b580592036338202cc08f06ca01ec0378031005e00b46478d211b3e04541048405073e0ebc6088019006e17cc2fd805700b2058c00880e5044e00c419a81e50e26341a279c36b09e50d2618783bd00f601dc269849d093610e422e866b069113ce808836500f601bc018802f18a230f4205820909e615ec62b44f3806200bc61e853f09ae1c64277c4f30b2213ba651c03106d635ea5f8d01f194605a45f8501f82d605945f0501d8bd6383280dc12b0391406603b806f0391309e08a8c26a02f16ec7ff50158b421732809c38d0a6d40461b68367201f00ac0188bb8a00f12745e2466b8cd60dfa32ec6a1094d003600680050cb91cee0d681308e471c8c176873a9b5303ac64c4ccb8b6e1c5237ccda90df1308e03d8077006200b424e8c23093531ce6398b8f022a332a38ac031005a105c22b46f9805a3264806807700de1c540e48ced022a00bc69582090df11c560178d2b005a3264806900700f201dc16482090e2a0a6c1848d96a01b00ac5e2500b805a00c4804c4590e91401e6c58da980f601dc018802d093a126c2db8c23883e115a5b8cb71022a045c6114b719866044c6344b6d96e204445b64d2f822a336a691cda91a4613546974da989b2135c6d446cf8d9e1742802c5cd0d9f1b3c377500382a205e27fdcffb1c25309608a811718493bb603c806f1dd94006118827a8df70bb437d4cd785da1cda5c6ccf504122e32641c031005a00ac6418bad022a335a7ffc031005e3ff625e84f09ff71a1c34d4ff981a63dea784c5330a6a13aa2eec1871e1107be2ee81ee9fef031c05e81789feb08947f9c28b05c93fc66fd835e9fdf0f541af4f018abe130c2754c35875a21ce18983949017117c0a246cd8316))) (q (q (ReplayFast.packedGroup 6 0x17645a449ab8826266a4cfd089133e2a6c2d0821306f22a4425c8c750a59267e2ea8a98924b04741c18a9514ee42242ec841300ca0de44cf908f16ae144c492499f882617541bc8b4d16ca266e23f8fd50d221a3c340869d094e10bc0d680cd1f0514ae10c821313564224295899b130e260c1bc9043135e424479e83310a2e267a4d7c9ed1e7a27c24cdc9e7133627a24d3c3c507f241f2295d08920d22bdc1bc90590bae269c4ef8987208614ac2969039097627924d5c21306f226bc4c78f71209a276482189ab1362142c4d949d98a5a12e44ee8f3d13b141364e289cb0a1627227b8c3790bae269c7b890430a5a12e44e7906713b1410e209806506f21adc35d86810d2a422a7b8c9c5139227344e1850f20993d26170859c95d706d404149af842626bc4c185d90baa01941bc904308262bac7a48e21139e12e429686bb0d2a3c4409e817d019a3dc27a4c9dd09723d242964aeb93b627c457589d4a08717544e289cb1133144c44c49afa08626ba848c41300ca27bc847c5a1211b171436a867f0d1e422e2178f11019a04f40be499b8662145c4cd508980ca17641959083210f01ec1ce508586420e72841c32b073a005c03a807f029a05f40bd80d703914206820847f20ff1a5437785cca0870de42ec9042a0fb052404143838706406a83cc5bb08a11abe34286aea0ab098411249a98e56119a431c225010232321c1c11d04260de41c1905510c6215a4d3c9a7135226ba431d05120ee41e4431904f1e7a168463a507b8b423c5678a9040a0f3263c4ca8f3d0d6e1a047368986a0ef41ac4c950758846005a839c0ff08b141c62cb859108a1192632485cea0df067c060815ca0db02ac205506b85ea219a828d051132141a61e88568935326a44da5067938a3e244ee4aeb95d64102832d04f1329418e17c813d05c9416625e9058a0c304f417c86ab05060b924efc9d113ce27ac4d789c713be11fc8208e670b5215142e649a993623e244d45055823a0e0c82a505f8b6e114282ec0ad04fd41561bc9054a0b70c0416050558bae415c82a8989132a26447c48986a0b316d4275505790c6263a82ad023209e41447c4905385ea216a828c2f510c9413e17a8868a09b22847c48898999b353c66684a31aa5411e2a1854b15c92c0e23f8481160540e62a1854b13c10e0e08e8383207141062098fd4a077005c14787b3884616721c1c3d107060fbc03f807500f617642c182310baa086457b81c7002e411c81d8331008a13442c884bd1f92410417c83091e9a074c52d8853149e292c3d98a48a097412442f503b85ea40ec43390498a2620aa823c5d51f7a0cc44c99045912614744bf5043938e27444f58e2188263f54710842c9653120c5945041851e0b9480580c1058e0b343fd4f4d884604047a6503f81aa034c3e1503d83c608fa81dc2f510bd40e608e8c8c9c3f104c6dd8e1f1fa93f1617a885b1f8a216281bc0990ced3ef67de898aa0332af45598507118d1fee0988b710ff61f0c80c87fca06b1a3434d4f478d1a3c42575c4b91e8e1a4a08ec11d15d540b671f8432823b0e2408e903508e6109c8165035823a0e24808503384aa0892807c079044904760328389043205447ab8fa502f611cc05f811d0b26166c172819b002e00bc80780e2a063260c1768a1ca05f01f40e45011829e40b2807c30902560b0a7d4cfa90b892bae808900e95c72b8c575502d844a40ae03c8016a01f11cc213900e8bdf16842f78e56a0531ae437685cea04f262441c89851eea05b47bc5025832e020a811c2f510b940860ac8016a023404480d501f84aa09fa80dcfe31f6d312e0d787fe988f311c61984a318951db6001876c90af260c17a8856a0330354803501182b2403e1c480170e131c2438f497b84ba0892420c97b05e22102805c0bb01c93d267a486b6a00f30ec62c84a318b91c2617a87089fc70bd4176884690c70bd44314fcb84c215a27dec9931f77144c4494fb790720bc44b94fab832e071a135c24304d53dfe2d58f7e9f2f0f247de4f0d83263c32777c3d51ddd1b2604986c89f13150c7f1480b831e202a797c4f91f553c6612c8fb6828302dc0a0400b812e002a363c0290d8d17f600c85fc9beb175c6fa4631834618c2756c01f1d5904760cc811c9d9306a436f4e15833a3b2235fc0250d7d11ae0d1846a8a6314c470a4f0f84ba088277ec15108e93bee0a88eed88e6166c1744ecf87ae09840414ecd87c21292759c2ed0e711c6e179871a8f2701443c98db70f3939ee2ca82e28bd717ac6e04e0382a21bfa6efc28b057d363e7ec86349a43095c0fd4c91854607e263acf190b8931462de82c303df1664278400d812200340f74c1187ae303e0d4849a83e3073c0f84c0185da1fa202cc0591f96329a5b8cb71176116be2d785a50b562d825f3c0ad015212ca5dfc50d0a02145c5aa4ae995c62ba42a08aee95c715142a18ae296f316f425e84ea96d72dac27f851911b12dae46f850315cd074e0e98e0295bf0ba41188e0883a70dac0e947b381aa3dd23d6c4f70a1a142c57347a795c22b7c56e4037803200da182c44506091c3604d80688dff106423946f18dc2005a34cc3111bf900de0438f97006d18c61e7846d0935186e263838b0a6d17ee0548ecd039117ce05c82a51df915960d283088ac7158c0408564895b087411c41459cf6) (ReplayFast.packedGroup 6 0x298244dc5a11e2a2a4428988be913342d40b7837913b61fec44c89cb1356275244cc16f06f2226471089cf0a26226a44cc8991389276e1bc90b713b6269485889caa16f42dc4e789a12162270a85bc5a1216e3c5444c50b78b423c544e250b5958a42ce5588513119942c620990af885a1a0c35686730d723e8c1d38f1303aa014c109823ca15b1a3482050ab8b6e1672448c1db112134de24085cc907b0bdc41e416fa15605bc7038d37212142ae0b78e071a6e20e2703c1511df611cc2cd8e0705c942a614585bd0585429e4ac90a385e6264a850c2f312a142762dd835508a1426e85189949fbb0e9c7ee84cca1230bcc4194659863e1962813c4ef0b062de47344e7b8976152c293438f871e37ea70ec2f3129120d6179883492ab0bcc4aa4d3782de0bd44b7c2f7125505be2ea816f12de426a291c1db119505be291896f1c3a05bc2ec885c98a73f64629416f8bb205ba629cc5308a20c2473d452392de387482b909112de38742508d37213a413c0b7886910ce20e42d085c50da6370c8138845059a0a14291885918a60c24171828f144134de03982771f01148e6e185a1082212042f090150a4634da84ec59b08de0ba2813c8670b420a2c17482e308de0be472b85cf10b2152c84e886082df42444b7904f1c3a428417a8379132a2604449902712da36ec0b786d4a04f0a2c174846f204e4296283898ca147152c4c650a185ea264a84fc0a100d1409e14582e305f2409c84ec5bd08a1426e70e885694430c4c5105091a12225bc70e90970e1242667e88f60a12f109c0ac8472a12b3f7c2165093878a0e5a0b7c6710cfe05ba848d091042625bc70e837920ae0bd442f8f130d6e1a8c7d181db105542461bc896f1c3a084c42b8981131620e44c78f130d6e1aec340867502df10cc0b783a6a11b16ec275508b85163e3a841c5131051413e18c83cd072d40862cd82e49c3b05442398427063e28866fd839692df047477d87fb94421fec03f8c8c8ff7413c70e896f023a2884841908b0bb2420c1748dbf02ba4084805801501820e740408309075a08ec11e8331099e378c2ce82ab0ff5413e42b8e1d023a420c82782e921170a2c36f830904ee160a827ce1d05f217645108af706f204f40ae8015073a02041848f4d130e26144ca89891e22399c72b4e1d823a28844d782e3051e18ba4b7c5d912de215a629ce1d0342069462982e89c3b0b8c1738595033e116a4b7ca210baa0de470e896e9c3f065c0cd82e69c3b413c811496f9442423403f839d063e047457b896f05f206840d282e90b2a116c845496f8baa0de417182830516263c4c4896f0972264c4c389950b42104c70e904092df27144ed89dd1c3e25ba846c11d211a0b9c174828b061209dc847c1e3047142362ea811d14422bdc0ae8015051e0e74171808105f20c247a688572116408c1bc908b209f0bd4827886720f6216a845d0271329421e17482e303420572841c3ab0b0208ea60fc2cd0261288608e838914423bb2398c5850e61301660f85771809363e6c784589f8b1474282891296932d244d78fc5208736e421b831301b6005a7e2c3351692410c7e2504d890611827e2cb49135e36e47e25043935e36e421b904d06260e7400b807500fe03640e14fc5a08608645a482131f8a415a834c0d91d313f164d78af706f20cbc21b83a906260e7400b807501b241a40248fc51e261adc3518fa303a625fc83ec1db116d3f164c58a9d1f8a312e625885ea0d32bdc00a828f1e9a0e74172906780fe0c22821cb49135e36e4821504d875212ca821cb49135e40e621b80bb0c5d40860cb81c702ba01d4808c015073931d62408b1e969310641c484731692404463a4fb783a62d5e5ab897e98eb31d420c847316923f8a63ac41908e62d247db4b5785da28625a4c38902a2288638490208e83000c3a049e58b86176a4efc2ed1455276600a822501020e724d3c25f133706841834863814e01121c1c01501c5047608e838310c524961768a228daf0bb4516458585da28ba295c2ed14410e0e1c1811d124a2764295858514f2145c1988a488b0b29e42858a728a5727644cd852b043226bc1098379134e2d245ab86d72086277c79e852d0b0a279440349df80ca31d456146d7952e277c35b86d71c6a2a6a4efcf3d1535269e03289af06f240e48218f13134e3cf455849a786f23c4c56189df0b4227944d38820a0732a5c5a3c50b1521277e5a38e2116b527664cd837913b229e453d8a6f14fa175c7c48a7093b3266c109837913b2277c54c9043158a3cf456049d99336084c1bc90392086276479e8f13155940e654b8fd595223dc628788be9c830a1414b499b933629da63ac5a113d9266e295899b043226bc1bc8a9518ea2a8455f85a113ca2d5c4004c759c422afa1fbc3f701052d5e03289a7837a05ec4d384b29693176c4efc065135e175c84149af8026421a4cdca9514ee0de44cd8aa10bae2af24cdc41313362afa4cfc421002d249608e838304322bdc1098379211224944cf89af13be2d245398065042612e429686bb0d721a543768b570bb229c25abc47f1faa3cc46db90151c76103c09e8a6d0a960be40be817b14ea3fd42dd863508b52d262d0806506f227b6209908c93cb034c72049df94fa0de482189d98a5a12e455849af8baa2b1453d837920863c4c2ea83791356)) (q (ReplayFast.packedGroup 6 0xd3c27546838d1236da291c6830a46263a341c6830a46261a341c6830a462622341c68306622b2429190d70baa2642856c3cf07311a0e3418ac89e7310842ce49c7878a0e62341c52313121a0c29189870a46265423f87258df2271a341c6830a462602341c5230e4a1a0a709cf391c191a0e4c4898713061a0c4bf494d9c5a39b24a3c41508fa384a291c9c90e4a148c0a88e0708f61be44e390ac8a4727144e482f30a4625544a690e9128e0dec7c485d512ad43a62ea89570662251428d8888a1cf0b242e450c9854e0b8a7b5c2e91ed60b92856d0c92159253e4a7826d1181272656489c921cb05447038e090b3611dc871c31321c30f3c1cb50ad9ec23d1423b4ac99592261c4e48ac90e4a26244c78983132a39b44c0867d06f642b286bc995218626027c6cf8d0d214326704828f1fa11ca62dd8728a16f423483dc26503e941061aa83769e6f0d54846472986aa13c2341c41307ba1a0c736837b0cfe1ca479b50178826405a341c3dd0d0540d633f8e6ca02f0f741bd8683885a0e8c33986829c1f383c2e24f8d8d0239b2564cac9139d3d460bc817d013a01aa758c0ff1d0936ae2098dc89a0f12f47c64ac993922b2429182f3138a25544a3894d19970dec83d45f5882617d24f5c9eb0a0a141c46849b79b0236341e089b695931c9470e49eb9592147447949e99c3a260a4f3cfa5083e124c4f385950b7e3dac17449e78b3a308c86944f389e617124f1c3cf0939274e86982e2939b0d7427749c986621d044e3c32b21ad26ee6438d191762354466c81ed1ae926de6c58d8d190e35ec68c8d511a6a36040c9826a934316842d385a31421265e08382bc8e4b1c9419689971996435a4cbc33506661c942ea840321923d4424a89a1139227043968db08e4b4324392472d87c20f944cb47259ea20ccc19683350e4a26dc4c4872d12fd26de80b90d68e5b260439689e913e2272c4f1847f216d1cb6282898c8e5327ac23f89c68e4b0cb419a839b1ea212544c489b71382434c6d687290e5a0dec39249b79ea20ccc19a8989136e04f470449b7938226044bf83dd13a626dc4dd837b1399274e4c38e7108fa3ac24e6c4a5206a11924e4c9c11a0e27242da8af7208127264d189c913ce26741bd8daa9383274c4e6847d1381341e4de89a31392279c4f789e108fa42da4e9c48108fe26da4e8c0770936341a4d0c9c3137226844e889d713a641361bd904ca1bf0b5415e85c0a1bb432c17290db833605e286cd0d305c9435e8698017029a382286accdd1b2a128c6cb50d3851e005a868c1bb02fe026c09950cf8b8a43362d385a513f1432e0bc817d013a0722111c25504453d467a890c98832054423b8e03079e431e19a90c586260e5a861c37b1f113d467a885229cbb009472e50058b5640127a8c333066a27144aa889b08fe0bcc4a3894506f60f741d18f51094936ae1ee8daaa183120453f50b786f62afa7f8c4bd1fe141ae2419014a0bf13c4276905787aa0d72820c4bd2081413620a84831f0a1182824c4830b99410682c84f107a209942b44c75882a41325a4c4810949288620b905e8d131a2434849af935e415c42dc5d510b5259e23f8c7490b7216c4c98967135f288408e89af2085259e42d906a90bb120c23f8b2c90b728844ed811d10ba216c5a48967099642da4b3c3351315217608e8a21135e410c4b3885b8bb2288417a89af023a216c821904890b7288482082f5135e0474821839907a20f1457b837910ba217c434885b204e11fc55f8860a083410408e832f217f144c85ec511116d42ee1798944a16b0bcc4a950418bb2047417a8a21217641045a48065066a42d2820d0a106f2374482085231136271423f82f3157e254a85dc85f1ba241044308507105542e61458feca16f0eb485ac1e3047942c62cc82e2a15f07644524a21944204741978389212e1d0400b4a21a12e288284cc5bb0b39424614582ff05c5418e1e28fb987a2160a71dc5bd0de105be8318e3a823b04740b78a769cf7152c73d86b51f7105be2ea816ea1130a2c2dc859c9e2b1654278416f823a05bc1bc8f150bb229bc53e8a7108fe42446e890412111424657b837907320f141e8902721132afc53a504195ee409c1e8832b07393c5608e8f1514f6047428988ba9f7b0a2c1754f15823a29ca55fce7b0d6a26aa4f6c4111649222e445896693ab07740ed888892df0c7c228496792de20e2445c2f5212120d617a88348ccb1a5c33247fb83ea13d208ec5d50bb20472217c0d3085d04760b7811d06f22a545508abf20f62af208ec5d50bb205bc08e87fb15ee0c4c1ce83d107360fbc813889906f2222c54c89d51549222e1bc89ed1e2a0bcc4b3850711153c5683d889a93db261c4c4904108fe41ec34a89e30dde26aa3fdc7fb0239276e189839a93ab410423f86950dde2adc4d5c54b0b5217323fdc16f135e1fec1cd801521311fee3fd816f2111047608e816f1355273e1798958938b0bcc4a749ab86f222647de889b05e6253c83d895891370bcc4a64899932a148e179895a823b05bc85a88990a46226c552816f06f21fec08e8065047a07545578a9920821a443518fa29207144c481489b913605bc1bc87fb00ca26ac28988c0935716844f68b3a913705bc1bc889a8a470de44d58aa5155e2a6482086910d46148c7d149ab91362a3c2098a9d215e) (ReplayFast.packedGroup 6 0x7dc1838161227643c46338b050e2609ac2e585de84d735b46a28dad1b4a09ac69547139ade2f1c6cc8d2d1936084438947158b06074c29f8a35197a1c5268ec5a11b8926664e08998997b430452745df9b262ed46ac8d1d197a177c6c8515d892a11dc0a5849d07ae0f242c15159866e0c44705909b080a020403f83b307960f240fb84711e9e0584166913a8bbf01440c785dea27732e469a8d811aa235ec68c8d8b1b1a063c135421584a2085284dc3370622403e1378fb694730f5c31e807d0ad91c8e1378a350e2a11ec7ec830303f20b3468c8d35176235446bd8d75009e06542ef471587861c8c38a8ad88e4717342d48ab6878716841e147158e2a28e417689a48e2b1bbc350913a89b7019439184db1ec60c4c863839b079e10642398175086d136e8078581201e09dc84d832d22be4564137871506c245740ba82d5228607dc03b830709b51c5684d832d09a2164438a91428bf317e4865500f8e4608e4807909b065a450a492c9251311458651682fb14092c0e2408b2490332c0c40c46c99fb2041422c44db9b0a360468c8d751af62ec46c68cb904a2136c0c686c8a2bf426c06e915d89a2165c21b515b829e11da89dc4a507ba2d5a40dc81b2275426e032833709821342500ca010a9627fa821d09b131d1c8e8ac87231e751c4e04887128e473d8c82180030e45456679090550f5f15f411c47a38f5e1e8c23e8796a2af13646955155828e035c0da8176a2a716fc211828d0b3945461968741228736e48a18016a26f44dc449405b981235446c08d8501160e841da805aa29f05fc0be81b502c13a16608849b092a069c742514d81f604ca8a5c1b5035538f62df8e3c936b26d451d514980ca0ec201bcbb1006e30228a2c59b057d2c165628ab90a0a296a409c8131915206658284831615204e0898bb49023204440c84831025206e8608924902f206c23e8816a287036c21b46d78dae264a4dac2ed1369450654c847f154916162c289948ca31944375513f817a02fc2ce513981861672506c5a1141944d603a807f039144ce064859ca1bf02fc0be4cd7833a1272575c1bb15d52e960cd83068d7b44d46868209174917e60ce8178870335ec68c8d51181236046c28367040e0e84467405b870217e402d46719dda12fc29e83d1062619c42aa855903ee175435e83950afa08ec66b805f002e020c0a7842708e6124c6f981a7033a3fdc0bc859d01ae437a66bccd70e3d1af62be8fd28ce312fc29e831322660f441bc853f1dda44fc1c691390bb6450c2b5914100f201f400b814f08e611ec24e85b70b3a0a348a2914913be452c2d685cd0dd219c417686bd1435452e4ff8503114d452656188cd228f140c55c5145953e2a8c28188c0a28712fc2da85611ffe167400b80bd1fee031c0be8473033a32fa8a0c9911126140c4c6513f86260f441ca8c351fa6096c13f806f0152005c7c180bb02f51f26792808300be1f2289ec42708e544ee4c384831309265e16a89969667168c59951339dda17642eb913313be1b5c28c9136a26726448998992a2730f442c98427002e01e47ff856aa26f0bb44555135840e08445cb51338a32224a898c995225f25b417d89729ddb12fc10e8539225e054477682e704ce06a4762512fa25e12fc10e85390a7a0f4443949a393460f744ce512f897e087429e853900ca3f4c1c5825b0afa09fc03780a9002e05340bd512d85d20b8c0a486dea2573ccc77e8425072d442e8858f6ca253441428582f31321449e289888ea24b16ec2764ed588ae3b5422851239c9a0dda856d0ad10b544862d085a5166d1c76001871ca23f054423b4b318b522cc288ec2d50579446e03980710611446616a82c2a22f0c441b051158972149a889c4fb16bd44461bd8afa9c23120c7084b2388261044591510f81d6321a886c5d90a45442e7c390f4a213144c46451078826104453f4e11882a384287fc301010543ae2d58e610b9928362d585ad14193eee2eb85229f4316ac24184151f421732584c075093d0fe6209841516110fb61fc83ed01051cae3958dc88a4743ac29190ff1f7544162898888a207149c3958464a203131400b416f890605ba488c513122139867308440a1ff144c851c2f3111105be36a86d30d1e370c0b784629f5316ec3784e678b423ea2614cc290da5273e0a88fa509263daa49bc2850b5a1aaa32dc47f0bea399c71745238a46196c29190a28cb7273c49b45f98cb617e27c6c47d1f1943f62008582a15f16ac20a84831f4217424e2c9c513113dde14285b30d5524e67bb85d09123224417990ae9123224449c50fba1ea1ad42e945238a4642842ea86a521f343e42878888a1f3143c17988928d4b1a944c850f788fe1204591496388fe258a873c5b921cd204623f84811021430623f90c0a05340a487ac4b90a5143ce2418d0a8fab07643ea46a585e6255a30fc61f0d4943c6090812502f10fde1e8865907390fae1f583f6a1df3c44876c72b0a4d3e367c68fa6a1d7148c85046dd82a21b721d1c37b07454286850898aa1d342ec4bf489b9136261a4aac955131d439618d83629f9f115422b83d309353d7e7af86929c0f038c0bc49c988223f3a392c0750939148e29189c921ca381c23d8724a1cb43942914dc59b8a171278bc5a51e2d435e03f84049ff73fec2524ac98156072403f84088d13)))) (q (q (q (ReplayFast.packedGroup 6 0x4741e78df70c62308c8318f1921b1016e01b82d5045e09ac300915f0ee61764124823b00b61dc611286c980e640ba02dc22f04d600dc16a860122be1dcc2ec913504920b1411381630a423d8419b830d00b509261178047044e09ac0b182488c0300dc16a822f04d6058c2ec8eed0c021dc411d82190d921dce0bf817b0176038a364d135058a1b223b8c047044e09261188fc70afa3d8412446018bb208f411f82191c161344071859921ba05fc0a485fa849334d46c08d1918122ec46c68249039e1494300476f90ba2c0c5a04037806e3ee23b6d1490b0608ac2998e92806f27ac4cc810f045e089c13585d91dda2744582823b1f9200dc195876c806f058c0be817b21ae010c35e80368edb04f40a8814d002e1db4001876f0ee63e343b84b058bb2089c0b1858122ba452408e863121ad2746117826b0bb2274477684cf0656279c11d82191f923ce471e8b050e82406279cc2cd21ae0a2c8ac49e78bb208c42c09149023a37dc31889e705cd274611e84d11f92165c2cc859109823ce400b89d11fe200b44e79167058527ae4f58998a2cf0b348b2c5bf01fe115a8b1cfaf044a41540398081080a160a7fbc41f002e2bac0a780d701f23fdc065515f89a212fc89e515d9bc63f1c5d8803704123462582c30b0612066c0bd49eb845e3bb42ec8f451ec2447c5828e350daa1b4c33f8dc313d5456616f8eb0a033005c0a690d89e7316642cb814d01ae2eb607c80ca93d727ac736901915262eb44d54e3d851638f274cc5bf1e712cce06b8e988b5f16bc599513d847a08fc13b8224a2770ac42ce512d890e3dba117c5d9045d3ee652c8ab70a12232a7dbc5550a711ece2dd87b29a63066c14381c8845f08bc8534cfb89b6160a5ffc49b0c622fe60d482e4845f319c49f8523133108b603e807f1f6e1b22115c3ef1f7108a61148d31180608b46804229845608a41178bfe84572fe41158cfa92e70bbc4b951118e2a3faa878c3c90939435e0bd8e7502f9431e09682d4a1370bb450f48ab91560bbc4445063802e053c0bd4a3589de44946fc4999933228d2822c5810761403e0a7913c9fd7107c7f549cda24a2732613c081184d3ffe12a825b0a713fbe25f8c3d0aaa3ebc29c4fb780e2435a0cfc19f020d3b6e1438eda975b293428e8bac984f01d413d4b35833e03040824b25964a444459a4b738d1a3cc25b7cb731876309c5b74b85897e14e429e855710e52dce5c28b73022e31ba5c2c11102262e127b1c25f04493c5618f83949d0b0b0c15f81a5020d19c625f8670961301c45844b318b5e2cc26f3cc231f35371607f8e3d0d8a3d2a696c9e308ed314e133856c961b0f4c1af4a35944e141450c49d19bf6274400b49ed8b0a26de6ba8d8b0b963632470c01711ab109c0a788d511b7438423b48d588e211cc1cb814f1bf5234e1fc89ed1619124e24988cf829611ca15dc5951ffe434a135d15104d617647b182bb187a233c11a852311a3155479d48cf897a30f47b185d91d6e148c032805f046e0cdc7a28a350622422c2ae912d03ea3c5215dc26b0bb20aec49f8522857709ac0328337062a3d8c2ec805f0982134411b82351a5a0c4470588cf080a15ec1b0808100fe07dc46886e105c60c2415d89b691a30a2c629810d136d233e1358065066e176426084d1046e08d46968eed0b060ecc19b83151ec6447c188826f03a61af446888d511a6238446f88db1996233a696c2cd05161b8415582e2853b168414e8e34989b052418081b501f606aa5d6c8c108fe22fa135c5d904d5204e4098c4c84d72eb41358c6783be30f25d6c26b187a09bc032805f046e28d42ad8405175a0cb48a180311f6d2eb61358c3d046e017c0328a350ab6101484d4a3f8b7a28e638a859c946b160c2028081078e13bc5bc81f493330bb4822426b84d6089c4cc809f00d609ec1958081044e379c1af900e933309ac1138de70b0624fc11384db00d60cac7f78de7201d25862ef88a692bf0b0c4aec0c50b39251638a8531002d24b67368908850f01cc038830684d709ac6f38287013e01ac13d832b01020d7c13781d312891c761b3836d175914c62df87b2850f09ac6f38583050e0eb4297892c850f09ac38e8de70bb2160c137893f09b601ac19a832b050e0c0c16681df0b063fbc1cf85d90ade134400b853112ba35d46c08d35176235446c28d8b03a606541258051077e008c048867692bb28e41eb81a3029e126a49fc4bf12590a1e38e8287125b077c26847b989020f0a143cde704de165c25a85990b22130425f8fef002e0ecc3dc847108a2074c4af892d12ba258449f85af082a0a1a3dcca3907ae053c742458f8182005a143c2870b1d1c8e07b813289b701cc03a856c84d7136c11a8237099e09ac7b1867120c6431a338c6710a711c56146801686c30f24202426b89b608d475b823704d60cb41b0841d1b7237ec03c87b90d9315b42c143618bb21b241b0915d1c4e0b548a1802d005e01e403d856d136d1c4e1768a3e8d93450c21b807700f63e6c0ba863c8bbf0bec45543b384ca07da135c4db046e176411a805f00ca3d1419b83111c1609bc13580e305aa0ecc8ae8bb11af631246c58471160a0dac40c899901a620421d9c3b3080a01fc1e486c8876709bc2c181d30a7e1c8a135c3370622382c137810f22b245742388715080a0f2c040807f0766) (ReplayFast.packedGroup 6 0x17ae2f58e0c8c2716dc2e44611898a0d6427845fd8b2e11cc23b832121c1179e7e685d08b1f0f3c1ca44418b36165422a443b898613b2206c39308e10eae211845686930eac7b343458d3a1ba425285710b990806016858f21b10036122800c83db16b42f38e2e83a338ac21640ed843e0864291408f832e02ac72d407b84ba020a03cc3bd061e0d1203bcead0c221afa010c5331f95006e25f85388023346414d8d74801f130c7914003800601ec03b849d0e9e00c4017802d0ece003c2d08e350da6370c3a484811cae40346d28d2b193231747f7824f087613640598191022603b40e88616801f1d9c001807b00ee12743a4874f006200bc016802b004212042d586f9201a36946958c9918ba1bd400d843b022602cc3818133035a00443c38f5d0f42129c34e869b0d1e370c0e88db71ce2395c187800f1ce5004624084a71eb61a72001c07b00ee127400880030e5e01e4388870501be023c3e086f90f1a380c79c408f8f2e01ec03b849d0e9e00b41768dc10e7e1b6c70186a10f1a40346148c9880f3000c3cb872f019a1d3c016802b00221e2407280e31ef61a1433f86db0d3a01e409c81ad0de6129a03cc79700f601dc24e807905da1cfc6e087c10df20b243c683091e6601be0a890208007033403d8077093a1d3c017802d002201bc07280e302c6043c3a48481201a1be46958c991b1604ac0018ced011e0d247f7824f03da08046b68d0b03be089c11b85fd18410d262408e671eea1e1a037c07b00ee12741f183490f1a1be403787270f2a399c2068fef0e691036017802d1cce0be4163828b1f1901be1a4878d00f601dc24e871f081a01ec03b849d201a1be4037802d08821c0c64c8115039233b2220c6f90cd5103638f82f50b5600bc695802d193200c46d2843b0f461c7c03b8011081a037c0ae810f198a062c05b8e510c26188476f440d8b561d3c0178d2b005a32640188da508761e8c80680dd081a045404781850e0216ac733824f088110363a785ab08190d2603d8077093a1bf41a4871f201a1be420c847307c600b437d82f50e1e389c0b88c990e06045467646fba01a16ac018802f005a36946958c9908761e8c17a802f083211cc03b802d00221bec713815b0e0e0a2c39e82c68df700b464c801101be3ccc0b88ced022a1bea1a4c41906911bf620c807b00ee12743a7848106931c9c176834887c70f8c2a746f3806200b46bd843d190d195680e8d7a8a9f1d3c3b186f90b6e1d9c240874887c70f8c23d85930a9e1c7c38482ed1e661cda2a7c47b0e9e00c4016874b08fa40221f1c74f0b3e164401085c50daa1b4c36d868f1b861a8439986fd053216f438f86f30eae1d9c4d58e6707861d6c29f82530a9e14dc1bc8db70e960e343a184a5094e0f8c0c3806d0caa3fc2220c5c50db61a8436986870daa1a3c20a8f171b6e1294220804d076a397237ec7330dfa1d3c2cf85930f221d1c71387088f23170c2e286d50cfe00b40158f7b081a033460f47338b2a01ec03b8031005a1e443a487330ece1164733849b05f61cdc4e78708983f06b460f479180f601dc2df8ff7093a1e4237ec5c300ee00bc00887671cce0be437e85bf132d1bf669786fd00de01dc0e485c3005e0b3c64187490b761d5c80ec4d91a3134be37e806f00ee07242e1807b005a00ac21c849d203a0b3c6448d2f1765407621c876700ee170c01780111cce0be44cb4ff78b7e1e5a7f8c2ed05f91e46018802f1a56369426c87910b7a1cd47f78e668e2303743884fef805e00b4695829b19313ee629983968e7b0be4733434986921cf27c6c2ed0e791c4617a87109e730bb439f43499e660d22614c115094d1e8e733829b185237023c6c74f0f46120423f878c8cd703743354f0585163c7a72cd01d1c6938f62de822f0b320b1a6fccf23043a42c25d6c4e707652d060128e589663061c7824b0581561b42581c21905cd28e66248bb10226321a4f5c47f1c5d279e080871893a304044e6c457161a11524ccc10105852346155859c90bb3f3c0a380ca8ee30d6c2ad908c8edb164c2ca80ca8d9b188c30a86cc8c03434c00b80d7029a108c5d644e58b32164416043818b422cc2135c4e50b3909260d48306845f16f4278422b845608ea08ec5bd1b7228e2009d1510025016e20c841d02c100de4bd822b09d9004e117826b006e12f4009832b00b6047411d822b0b060fbc1d489cd11a225ea115c5550aba089208ec05b006e004c1958c3d045e09ac13b8fef208a04743b9860100fe17ea08ec277049200c46fc835b1fee2bda02dc03700260cac11784bd04d61764776805b0476086415d811d07620fbc1fd857b139a00bc0fa90ff20310476195811d04560ea41ce863108d2160c1728d071d91016e1178eed002600dc1958c3d097a160412489e71bf24522009c0371ec223441178c3d066e0c4413580130bb2458c124823a80270cdc1888013097a3d847a28e0b2116016c124823b043207d4277857b070109262c0857d204d016e16685bd1c760a8c2784037845e09ac01b805b0492457c3b985d9226a180411d877104761db42bd83a91e75180613b82310bf616043388077033a4524317832b201e0e72124c22f04d6176412487730c0208ec3b683fb039205240cd817d05ca02f4071460184ee08c470f85fa84933bb42ec823f09a2160419585912292)) (q (ReplayFast.packedGroup 6 0x5ec1838151182220cc4d6c5d91d7520ce13381a902f60c1c16f814d1066130c317853c9067099c0d4817b060e054460883d70bb21d0a406c28d1fa1182e30588328fdf0e0c19d47cb8f96203406880d50fdd203640680cf13593ba62a190f499f30bec52d499f817e267a67bc21d193e3bb48434c359d26314c1714bbf817605725d0c0bb032e05725cfc09d00d11bee37d81c519b12d6623f8fc108c52d4e29e823d07a230d25a8c76f16a11e9e3d38bbf16b214442828b5296b32efc5ac84cb177e444a5c9caf71dd21d3a32ec5ab1a6e43ac7bf86ef022219725c8c21d04792e36190839a96fb2e4c5d0820f19f12dee5be8b7b1722128c5c64b9199ee08245c84b7d96fa083c1018b9f09462e6a797c7c10e9e376c7844ec181f60a2c82d4b4b8aaa003a2acc5591d812d0e210835908ad2cfe262835909d514c615185310de12cf61aa8ffc838307042594b37802a037a590c3cf1f61291623e8b3694832c842408b3c947b2cfc87b8b42946f164c2cd82c094630ecc29c446586f63e14232473f805e1bc214ec73f19b105be7c68595053a2a9c71a816f0b2616542dd829d13c62a3a0b7c41502dd0a762dd829d0fef3cbc51e429d9f9a2d2c2dd85bd0b6a164c14e8fef0fee03ac5188a410a2622c2518c335066628dc5188013086e2914201810907be32527f7cfcd0b26389a3f5c3930a6d0a767e68593154e2d2c14e82ed1c4e1faa37acf210de93f367c68fb7954e39645384fb5829a0ba411a81769f1b16ec5404f2f85da26e26f3c37922910a7617d828901d60a725a5c5bd13f5278e799911f17f2278a488c91116952bc60d4849c8f5b087429e466d871a14f2313c5990b220afa1f1c3e31bcd17fe1338fb486ff31840b38bd282871fcc40382fb0fe9001e1dc808d0742117c0a186271ca619b42ff837f000e015a3d3c7a71e5e1eb45784f678ac615ac1e8853c9d7b0e1c783471180e607d2363c31106b90c3e18786c68c6709141db836709b21c4433c8e630c663af2368c0ad0da1181606380c901e5000600086048cc711cc1ce44e985ca0892079c4e109d2167203cc0f30cc601e273fc28d01820ae4172426b89be09aa0c4c1891cfd3ce614680c522751b4612d86d09dd3130c29984ec9dbf0f541b1410d834a043275ac02f056e167437080c51b7210a21a3c30f068d0f062ba9036842b0f0410a495d81862572723ce47007539fe1dc8e7e9d5b00ac05280829d3b013c12586089d1f06442f14e87834e041a388c0990aee0fa2234c3cf08d100261d48710800300040048ee89ce701441da86049793017c0bf4973998e25ca0b5c16b179139964fe82fb1449398649d893d05f6256a6e6d1611589283e6dd8a0e9a431c547a54cf3882a1182663c2f305da24f2600ca6f14ba21ac53648b398021fd2043c04f1b9900e604380388c07227c17688b287cf180c1f34b9785aa3d2a21dc55508752e2e5cb820904062e2a5cbccf3041e2e5a5f8cd2104ba1d3a43ac2e903420b8a3e5c7cb10ea034c41f45cd885a370c2c385cc9727080c1048b9297132e243eb4b9596fa2dee663820916f52df6107820316f92e2646081af1055056e063815a970f2e545f88b87172a2fc45c44e5d83ee0b1a728c0a7009138be44989d511852e56106820f04062e525c3c207170d38ae1cf80768c5b17fc31681b29c37105c84c478980b21e22701c2d5058111861bd90ed08c137361258b409b8307d42764d718b2a16642754cf1822631125f8c2090422083c678478797e21e1a0f7c59503dd202e014808d1cc91b1e73183468ccf199c307465f8d8e197c4054d2f883e11e2695c01505213436119825905d206840414cfd802e056486c4c9f897e005410e828f1e463adc17483d102b20e52641c21d095a31c611e809f00d1318e133853890ef0f4474e484386a2115a40ece8709d9205e43b80d3108520464088817103926a62de82c68b13318c1bd8dcd0b1226a2631c37b220530ee2618538986f017c11f4469863e11a41ce4c31a27e005a614c2bf058606944af8fed020d307e1c68efc97f3068c5fc4bed8e2a38ea5e6c18b0306063c63849cf88320a2c0ac9068924f105c8b2491588fe4052489c5ab1cc21742438c4110b56395c2408e6090db38342088e1a90d710545f7475b87ae1d0a3a7c4c31f6d05ae0b5874f0eb51f062aa8f0682d705ac3ad47a39ae2136468a47a18b2645123cbcab9144e0bec4ff47958572390a307c187012e183a3c8c791041a080c686479199fa081c67947878f0e2f323c6c5691d6a15aa3c4cbcf1862059c61d4787986e059c616475b97da05945ee474f82d2327a3a5c74f0e96245c49384f7123d1d3e3a7875b122a13fc489475b89f2142c48e474f8a0e144c28c8b528e971d2c5ac850316a91d2e27e850f16bd1d0e13385688e7f2ec408a8c868e7b2ea408a8c7c81df02dc0774735897e1cd239bc0b702851cd67ff8e8e8e67061c631469986de1a62397c30f077a0d1a393c07100fe101a38fc0c502191c461e290c48e1f005419c470990e221b423f886a84bb09740fa470783ea01cc7264705a19606640bc419f8182067a381c0a303911c06085807100911bf61e6831906c51bee5538807035e21a237cc25b1d06377237ac47721c611ca332c6650aa11bce1c68476821302e4084466b84ca07ea30bc1a50215) (ReplayFast.packedGroup 6 0x39a412e84d306ca133c1988fd122d613ac157830f068e15c412181cb0db21db424283e91aa2154664380991ae90fa602780511a7902660c88025013219dc60483a11b010d1e1878d991936351c6d38daf1ade0644012804f068e02642f1430f876e0eec1da8d9c8487090c6778ce519ba33446708c6f077601441a3809900523a3a121c5df0776090c6498c8b191e01441a380290ccd090e1dd8097004a06141218d611b3634ec7df85250aa1090e0c28025012e0fa46ac8d931a720c3c12143e9804a0fa48b68d3c87d306140128097009e3a740c4860f1cc619ec1a383e91b5a128424e45df812e366464d8d471b4e36bc0c38025009e0edc2f1834685d715dc2b88d6e855f07a401f828901ae077c14fc06922e90a26157876c83d30dc46ea81e9005603a43ca8c5f22e21884314825d1cd207d40fc82650b0635c417581e3099e0ccc00d908d09d6167c2ef862b145a28145608abd158a0a248b08f6d0ca20a7a315c519151229e472c8ac28bbf229c46488c7119a177c2a18d988c53078c07b8fd08c4337b487381f88367375464a40898c423b1a02ac0551baa45dc6734055855e02140878dd5003f06b40c68d95192a33040598165003e30748b78d69012a06cc31586290c2a188435f8ec7053209746a0401f82ca022400f862d22be0152042c2af1baa3eb43838e4d1d520a640429179023e32548be818d19ce1afc0888be50c2a3a9251bc5bd20121c642988a36a2fb37548bdce551b09047e38385bd00560adc37880c5023d45e66ea8c58855f00ac0f184cf064e3f4406482af0e0e39340398a3f03ed0abe01581e31fa2031c06484cf22e20dc46ea82af22ef072c6c2517584ba39a411d42af826a167415781f9206e33aa899c1e3026a133c4068fd1055e44ca8b9caad22122b028b8c02b018232828b7c23703bd45b60288667068d31ae8ac8c6b04ba07d404081e322d70c4c8b54c6b862631ac7e481f70102078c8b5c33100360e5a8acc313005618bc13281f50e2a456419881e2810f0644043516987a20e54406802ea2cf0c9c7e880c9147d457e11381de99e302fc08fcd0703c5010608f80b90082041a650cfd103c531ae0f1837116f1317e09382ad0e0d02b682e808101591cce3d683d11e4506360c6818b030a0644650418d8e66060c0c68c6a8e671ccc62f4bab99e22eaa8aec21d047500be017801703ee07d42138d06a2b30f441d98873084e09aa7dcc3d11f7139fe12e8fc90b7a1c54784897b073639fc8a8c159228b109c065415b83420b740ad4e7384120db473949d780e201fc20549b993ae120c4dc4ad188fe11f45684f27935e3c9a428c8511bdd1c463888044a27700ac618511381ae05da6d9c19b038d0f061dd83c096cb36cc2b98d6891a30c0c8698f6a8c131c544684243809e090c30440ad815a102a5aecb5d16c9440e10e801aa1ff16542cc84eca1db16a423f85d0a1c70c4487150eb824a071285ecf43124e0c4476c4e4f81460112690cdd10a6d33ae1668134947737ac09949b38b32165c4bec101019521a643485130a3a2942434d0bd118521465868718908f00c41bb8740908b20ac28c8864901f1c54407481792fa214406a8a3a8fe3211c3f88868901f16fc7278d208fe30bec422403b86ca00ea3e8c4171bad033e3e8881701a2033c4d947d1901e1f4406a87f099a7032c8804ccf99a6333c2b98cea99a715dc2b88cd288a7107c22950e3854a115a86bca750a9629da84cc98105ea2152229c45308e1422e07c87189edf0b547e04453883e3dbc77f8452a10f07f40fd82650035399624c8718909b3994558484190820bb417a884c821b030c08649758b3216544bd905509d900e66d68db118422f141d08038887f1054241843e9077421c4ba82f11075421e17a82ed109516ce50685b3142d41be2418aa6968b1dbc5a24ed981b2005a5f6c0f717d91a5e05586968c67081c3194d378b5634da1ffc19d1db107061ff81c0967f16ec59f4973844e25ca7e2c259174918462dd861086930f141a4402187a2008203dc02f00f516be2e185ae974305c45d04ed181423b42708c02b002d2ffe1e78bfe92bf0a344af496f863225ba598c09516612b5e2d58e10842b009c10a45af8b4216ba42dc52110b52b4e2888fc4959b2b3456b848115a53abe1b78eae890b02742424df784ae3eca077c18b01dd183601281910c19190e2368df68aa7022c3218054832b06542e58552a0d30fcc2ad8353204d2c4e06d910091eb23d42898b12a0c71204367505b88fe1b3a81bc5b520b241ec7fe502f807e017c057501d8c4a0dda5afc4bd1ffa13ac1328b5ea01b07cc5af4b63a0de0b925afc3d70ad11a5e1e585fe8aa31a5c2a845f38be607f41714b5d96ba2d7c2a58b6296bb150c2a28b5c96cb2d845b3854116c940262dd84569fef04bc0244f658986089271dc3310025098629e853704c215aa6c7c4191e86121c8968ef901763e6c189800908a612cc31a8eff1b1e0a2c71d8f649fe312f484c4fef81520722695cd2b06353f3622b80b91da93f061608fb18d8a0b0a395c3031ae917ce13181fa8a4f0dec3958526862f105c7a18339002a0c5c188845108ae069c09081050be63fb27c6c62709d93e160d3849c935b3a7c29e483384ce06a4183817b02a230441eb849f106626b401680310e323922419c2670352))) (q (q (ReplayFast.packedGroup 6 0x94e129828916aa145457342898a1213f4570425391be245c27d891e82d316642ca84f120f635c20b3c25302d2059c61c4253979e05945fa424790fa21e42418884845727044dc89c2823b0a8c079401f8056007c022871100e601d40fb811d09c20c4438a818d06b9047600f804500e607dc3888047023a0b246f641e9903229f208ec02b003e1c44022807303ee07a426f81e3023a16f411582471dce0a2c5ab42478056007c388804500e607dc0f484df1bc6029c0f185bd03be09bc195871501320ec41fb8533047508ae123802b003e1c44022807303ee07a426f8de303c6047402385bd03be393c137812d1caa0a8c378859d1dce03247c182e50f1208ac129882f0a3a221a129c51b0a2e20c208ec32d0239091e00f8247008a029c6c2424786ce35ea121c2b701fe026475a41e9803e011403981f7055e1c420f0c04b00a22f8a08fc537023d072e66d8c0b02ce32ea0d9c5bf08ae1c642cd818c80f310f403c418d9d32251208fc97b047502662ce8085884e0212043ce95084241d2042c425002d01566c685751aa100be1a78605002d00962cb8cd2803f00ac00f87071c9a01cc0fb85bd00aa1bc40d98025003e1c1c726807303ee16f4015805506e21bc405886e11d523eb4042811f010e078c2678b7922ce00bc8a99159161231a46308c8517a632241bf8183000d021e00f8e4d00e607dc08f8085004a1c1c2de802b00aa0dc4378807500e23aa47d68e55146e31ac04382af04d6109c24f40879caa02c4157826b019206343c48c6517b2324c0038c9880b30ccc0f14025803e393403981f70132007c726807303ee0dc4015870700aa16f40e58085004a03a437880b105323eb4275859d22a645640648427010e0b04584805901d206145e68193195101667268b091d52134c70283710f1201646b08d671e1a35b202ccded1d5205dc29f8dd5096601644418d1d0df501666ea85771d5205dc2698e4d00e20dc40f085551c8a38241138c4700b235ea0f0c87b10fe11f46c54087803e3eb470287071d523934039807100ea00ac02a81f70b7a0dc43788025039613ac8a9859d0192109c0bb80851baa39542f68d590aee021c2eb85d5092e435444040879c0a1c1c726807303ee39547d68ea90bda05dc0f08ff5010d07862aa8b0909664354441882d0a3222020e5c7071c9a01cc0fb85bd005606cc37840258056007c38380551c9a01cc0fb85bd0de200940d9d13f013312f40f1402580560dc400f8e4d00e601d40fb87070b7a015417c86e10132072c37880b101d228dc0c884d305323aa47028fad1baa0d9404281b303c2165c064842709d605dc7fa8555161212cc012878703d2090c3e788110aee358a121c11119c107a65e78c2d189e001c62a40258322009416b8f0f044e01645e7804b0485016602c81e9182e3c3461041e99e16329c672800719d900960bb80e9004a07a4025824300b2183c2bb8b3110f610f46764243832200948038247188507860128299147e09ac6838f6503c20b5c11381e90096090c7858b311885090e0c88025009633bc6688ce504a60e841e041e9979e2fdc35f86191806195c2ee41cb9e12089467e839c8367007c726807303ee021404c87070b7a00ac02a86e10de20a647548fad06e20eec1db81b322b239fc6718c131c56315a0d9c3b5076e366a04cc01f1c0a3aa4043c23b03bd01561468ca0803f0dc46ea83650056043c0f480551f8e07e47e481f70d8a0ecc2c1829921ce0204120874b22d60c9c1988fd10e2a02c400f81cb0db20b04144876d061e121404c85710aee30146998c7f1aba02340434099861e02c408783e9190e06cc0c880991682023460141b3861e15446ac401f805601540fc90e71baa0ecc7e385830e963f443628fc903d2043c0d98243068e339c00f8c58868f04b46c242439f7a37542c182eb0486035c42042439baa0bac7de858302f221020d9c0bb226501560f4802b0486078c19383311fa21c540ef8055046a1c3406b81b3090a44ca0d9c0d703e616f40d982c1039605e20d9ce55026a066c762405583d237541a381b3025a395402a8c588367178c1a3802b03c63f44058824306e20abc0f98327066245a438a84df0b7a0a6426981e9007e37541608df322ce44ec0d981350bfe157c2ef8d651abe3c346b545e3868e00ac6ea803f04860dc415781e3064e3f4438a81df03e60cc48b4833309be439c134823b22ce454c01781b3016207cc26985e30c4213a482a8e551be60b5c6bc8d7f1b0e197c65b46218b7a15547808cf701064554310886514f20bd44de86299cb227ba310c5190c420bb444a88a51cb2225a310c8b5115e396445645e383e616f42f18f010106455483b45e3a2f613a21a3c24321ce078c015803f03d216f41b882af064e3f4438a81df016207cc198916909be14fc26983470396459c16082f91be617fc834855f0bbe08ec82a82d70bc615dc5608d1d1585183e63e8cb51ac2359c32f8d6c8bc731ec6a58cb11a9a197c6a945df95be3f121a3c02b04860dc415781e309be459c015824303c60c9c38a8fd103d20d1c6788134868f00ac0f18fd12226090c873833303d20c9c38a812d1caa032c17284230f1241941a3884910963964427434785da20e20d9c1e903650abe5bc81e28487078c1b881e9005636f480481f504ca0904040807d1c86) (ReplayFast.packedGroup 6 0xee443484d303e2002c1458975056e0acc69a8c871aea013c125819113da2eb41bb8d7b1d521c54604830d1015002e50c84430b7a0a640058bad06ee3aa472686e1067a026475a8c09014644ec1cf8c8719b201dc624400b8b7a2864221859d081e36146c583650ade0a6427585830682085415c8677190e336400586790c2a1afc6248525a27e038a221c4e109be0ddc702858283e32f3c2e18bed05aa00046c28d8b143221a41b285bd09a615bc14c8d19088613b44af855d13820a2c4ba8d3503e218e433d800b19b22e9415e8199132d110e68c8d8b0b7a165c2cc84c50c4e0b0c0cf81a51972198c0838d8108f2078c05c845f045620446828c4901a6080c47743f79be22dbc408424d85fe315a000c869143216f400084c30aaa0dbc2754215985a16f416089b701d2110c480400194322fb46168bcf0b86171436a867f05aa362c434840107ea0d942de856f188e085400081f312f6020c69a824d175a35ec1fb82b7190e10f461143f78b860b546c5859d081e372c65c85e304560fdc4088d81085e117c1dfc819161d09366c684eb209e36042928a29131d000620083f506ca16f426984ed045e34642ae857f06e6413c0418d5117621af46c08181012209141df8000842b134c2cc84c5212636041df821512f6138426f8d351af6363412685250cca1cba10ac5bd09a60afc1618d19033e06947538cb91cde3cb46c6818f1aa2085469a4c478b7a311c0f9860f18af0c040414c4785160afc16182ff1db92fb643483550b7a311c5f68c4f8b360adc22d4bed988e2fb46274c559a3a1612627c86906aa3d3459f8016988f21a41aa9071045d310e7f18b2e9863199c704468b9862144c3458a8298631a2c45e4c2d8b4a308e45e851315052cbe44985131315240659785131201308631084370652220260ec495093a068c23b4c178b2e21ec21b4c138c421672602c597098a300e4408436861f0b5416081a7061d2fde04284708c1f0a2c3074bf58b7a43fc27682c701ee21225f6c4df03192f8e18086670a452f660d0802497a7199c4454bcf8bb228625b1c41709ce0b545b144e789ce137c8048103056e3fac3304b6396c606a460883071eba42a485c887b0202037a5e6cb3f0202005a5b1c5bd057e0af422681ee96ab168423f8e0e8893165c224822e968311c423989af13352cc62ad835309dd2c860d480829433286428585c322e52c4e08081b2961303fc74a83550b2e41cc117848f091a07cc04183f1007e4102582cb63058d2bae4cd830703522b9e042847295c30c944404add8b7a103c2cb859b045e0b1c1a080e9088528fe58481c08c1f183c1724a3785160b940cf82c6946b053c8a24a1994322ab21a2c4811ef619fc1a24a198a32230a4e9c53f1a39270e17a898a9383257c74249b981f6020a4d6c355124d015602a8d848bbb1774528499f80ca05ea075c0eb090607b24aec25d146925162af85610105245e4fb8cf9143123862af8f01079a3c1a46fcc8b176a045466e48d98516068c17248d18a0e2b7245ac621086d22be0398de4838701d403f81c2915b01948a748a7834a116a452c239047a225e04f827e8327067c38240b3966a1c1203cc193016601e2121c1a121b5000e0018242912b000c618488780063b3a0d9c003036502660018098805f000c017408580060212012c00300490636001818c810f000c0434885800642f2441c0031bed22060018ed88c13000c304480f8006203a43fc00317d921f600188d090f7000c589469780061a5a43cc00313592036001880c909f000c5904531800614c2425c003133d21260019100908f000c7d4455980061562420c0031cb517fe00185fe907b000c6864835800628fa418c00319f920be0018f2a905b000c81d473580061cd23e7c00313a51f260018b04811f000c0474795800623823c4c0032031180600186008f0f000c5754767800644423b1c00322850fb600183ec8e2b000c38a475f80061f221f5c00307d51d5e00190d28ea7000c86c4749800640e2317c0030c5d1bc600186f08e8f000c7e8474180063f9a388c0031d191c1e0018fb28da3000c7c9467780063c62333c0031d15197e0018cbe8ca3000c792462d80063a02315c0031be5020e001808287e3000c1f840178006005a310c0031b7118660018dbc8c1f067c160460587763c8a2f6c85305ea25fa2f1c475084a424a2efc0650479177652b850b14b1154628984f911b1153e00186f302b20e3416f89ac8a67087485887ac89f7106427d406f80de447a27dc00302a2447c1c990d8892f166c88f440d87ae18f21f1c003010a103400b43c18b3a0eee0018e9e876f019418a80032032005c16f90de876b0b7c0af43a18006457410e87ad0a76166443a86d086ff000c032802b04ee09e47c1817d204a0fbc8a48387079e26bc89e43478152407a187c95d020d00c67ce8c42801b0ef4006402d88fa3b32015c065047d00460088c8680071d9c015830f000600c40168f9b0e32308c1a3854e861f00ac1bf830f0e910dfe01585d70ec616842e286d50cfe1d042858753066638343a3430f806200b438c830f068f392427f8756861f175c3b1402b8ebe0c3c3a483e300561d02187c30f0ebd00ae1fe802b108d0c3e21c87410056000c1fe8846855f087479f82e70b320a2c0d486df1e450a2641a883d1261)) (q (ReplayFast.packedGroup 6 0x28644348b31000201dc10a4223898a235442441e5943221a4598802f08f6000403b81e50a7e08540d389a903de0d041e18c230f0618e210ac5d90939079659890ff0bb20852030c3f30802020a017c061005e310c50c80d58aaa130c791888a805f286443481e500c2310c4d788e3143200040f28061044600bc15385bd1d82419417c8d1d0a7e2f4c2c14061844600bc15981f3143221a400080770b7a018426188e10aaa13ac3c380f31b8e0f8c123406183ca00bc11181f3143221a4030807f11c626bc183406183ca2864434800100ee1764111802f054e0be40f985bd00c2266c313858315ce03520f2c001143221a42ec8223005e07cc03b85bd07ea0fcc200824d03ca2bac79741e58b0a0f6c575872e83233d6c37440619d8223d2017c869000201dc221806110d216f450c900f005e156c1a98954805f00040308191201e088c50c88690c0e07cc2de8787010600fc0178bad06ed00be2c18e89005d064607d880a805f05ec424802f09d501860f28a1910d2000403b8c2d0bb2171436a867f044616f403084c30aaa3cbc30d84eb0e2a20d4186840f085a20642c2406190d2000403b844303220794111897b0c0e2864030855b0b06309c0d5c1e30bbd01860c88a1903ca088c434800100ee30b430385d90b8a1b5433f81f30f0e018404180fb0356051c13d846f0a7e308c18786391ef619ec06688ac861f1c4c1e1427b83e60184041814700ee16f413d826b062a10a213dc583061e09ea030c06107620c8c1ce419183ca088c50c88690c0e17642de81910fee111c4bd908f04f2078c034913c8fef156c1a988e3171a13aa223ca1910d2000403b86070bb207940c8822303e616f43c3881b01f606ac0a3830f088e11be0178d70861f25ec84782470afa25520f2c223143221a400080770b7a0a2c18781e50fee130c2aa87c109d603cc23782e48fef30b42e286d50cfe26bc2388663881e10b442b430f8516181c1118a1910d2000403b85bd061e198c261855509d6091c07980c905c9198e61685d90b8a1b5433f87f70cc6308c72c88568cf319e458f430f90d20004303828b00ee30b42e286d50cfe0b9418786638cc62402187ca1910d216f4797828b000201dc2ec822303e624bc0a9830f0a7e091c4aac84909d524be4d788e30bb223d474d815c91eb206c29148e38ab60d4c1ec481b8f0e020c333902e8fef26bc8a485228c0f2864434800100ee0ff41fa83f3044607cc200808301f616f41ed86070fee110c405c14b22951fde79785850e5f30b42e185c50daa1a3c33f872f0e26383c70688f511c621ac58547138456120c24087128e5f1fdc5aa8e0f12ce19e628988fa8c0f286443483f3044607cc2008083000201dc6268443985a308c2e286d50cfe383442b430f985a17143698dc30daa19fc1dc8e0d1845091e1a7842901e5088e50c85bd0bb20c3c111844305f219e412386068cf30be450c8869000201dc06a86078c4e160a123c2f904b216144e9867881ab0be473785851cce08ac40c8607019a035412190c1048d110e00088690b7a110c34586bf857e049c1634443861e21a41bb8a1908861afc2be90fe8d7f21a40008077185a171436986870b7a0b1c07b824b09ba308c56e859c888728642de843b04460c3c2c1855d044a110a345c39f03dd19ee44c8973138a258c1e144478a7e161440d83c2844728642ec830f088e088a33cc43b09da165c5a046658cfe198e706863991f2144c58b44478c7221a450c85bd08760004598824d007e0c0417c8077088e14fc61681e3170e171468e86d512023d6c47c4639943216f421d886916620c042c184478cce2f8c4454223943216f41458869000201dc598830f185a377c163812701f617141bb82230da61a1c2718add1845093e1278e72844710ec2c182e30cce088a187ca1910d22cc4200830f05f2093422386278a7e3152223ca190b7a10ec4348b3108020c3c12682f907ea00042ec807709da13bc2cb8373209e11c422384430cee096413d8667229a03342c28607985a171436a867f1cce20647bd8c22888f097c7b2430f90d228642008b31000216f418784ef03de15744dc82c6861f21a450c85bd08760dcc187828b21fe25d42bf8443a11e079c5c388aa8773206480a430f90d228642de840100022cc416380f701f6020c2ae824b909213b20c8c899198e25cc4aa8981138a261c665892e80ef03fc043400190d216f450c8077000211ec5e788690b7a092c0c88599093a01c41879123073f0d3c38a430f86de13ac29f83c3216506465e785c304960644000886914320e7c2218af10b7a0c3a1cfcbcf0b86092c0c881f3000221a42de8a1908022bc404181a71c050c361a080f3081e1a2a125c19110d20d54125859b056e4022125c86906aa06440008bcf0b7a092c275830d0b7a170c16a82c11822107c135430d888e09aa125c1911432092c2218868849721a40c881f3000216f450c85c30802020c08181a91c0506460008bcf0b860644578849d034e447210ac5bd1f0a0b1a0c8c5bd10d2170c1aa822f03de064488c41f19d52018c303419182022122000c8690b7a2864000807787e6156c1a98b310017110c2754001800228645f68c2d0b8621a42de82d50b8a1b4c34380770aaa10ec005828b056627b203bcbed185a170c2e286d30d0e0b546c580011b0a) (ReplayFast.packedGroup 6 0x1c4c17c867b0d12395c8324783802a0e5c3c18155093a3bd23c1c5af10ae1c4e88384f28e0b1c140fb415f8002000c40683310892222c3a384e701ee00542688f210b220e5c33c82c718a6057c126840104f2160a0afc4d10b2e1d1c397815f019519e60fb8fc904ae08e2305c5c50daa19fc066871289cf03dc2df84231e6a115c1b79153097e133c273913d047e08f45fc82790e21139e034809f19f50ed6001800111161d1c07b8331089220346e2860b1f8216bc26885930cf21c9406680cb026a139c8a88153173e0af41da8667047519e633c872f819a1cba39dc1f707663f6a397c5af0e4919e609a84e7115e19e2392c5c50daa19fc389c43310ad1c2687e824c8e0b1c14039806882bf06840af8e3908e11c167e48fc704751a2e73684331c1a03348a88a7e8d132c4428388f08cf72c1c28388ec8cf304d45d282bc8cc7206447c460b89ca03dc41744498c16000400185bd187a184425e880d0b860b54683844913821cfc04c913f018a125451c88111b15182e0018001097a198c2de8c3d0c2241a430587870e8e199606b87228cc716f42ae81f309d9189e84d89848c230dc400f8ffc858703dc2de82c3003e33c409b460b8002000c25e8333064e20d48328e350daa19fc331460781ee0b0c00f913f026d180e8328e3507861b547ac88188aa316fc4e840e1a1c226ba001c0030b86038400045319da2160a273c1f7003e22bc09844e58b32139208bcbb11892045c66c44e58b223f0226fc2d508df07140738c4919b21f2c2838b8887ef0cac00b42d9826e393c09a42b789822142070c0130bda147428288c480f30fec1f780828007000425e82150b8600040098c3d05b2000c2de82991ec20cdc7a28e0b008e0c440708ffd16f2341c29f82a3056e1bec6bd8d811762312464383c306d601e2001c4bd042a12f42de83371e8a0c447fe801f1a0e37ac00182a3026d0b6623785c3000230f425e85bd00260cd4195905f0e2a007c04c8017092a44fc6838eb501920b640e283f719da31746628b8902ca147442942d98b7a11bc2e18001187a12f4195905f003e005c89f80130e460b6426ec07500fe071a16cc001187a0cac2de84bd08de417c00b87150b860cd400f8d07019244fc04c8eb5026e0a9c172849500260d745bc853f0aaa415426e81d309be351462e8cc51b2e0f0c16c881689bf08ac17a870889bb0004195846f06ba15ec5bc446f800212f426e846f065a105c41a4449897a16f468391530e7e112488c44dd86561c54262c4bd0319124e07f85bd1e8214c41634215865a0852237c5bd066e3d143088b3f06b2139c22844479c2e454a221c4110902244c7ba8939019a03a439d4429864a1d8a000c001061a00041cfc4f90a262312187c4f90a26180a186caa90a0e230a15cc60b05e20bdc49e42b3883e124a13dcad30aa22b4c46888d683cb218c09c419f80e21c9207dc9150cf100be20c859c801723f42898b26800300bc4348001001603ec0cf84df05720a9c0f2819b064a220409a419f833e28644348001001600bc07d855d0ab609ec1bb822f03de212401f80f701b22f64041427b90d20004005802f01f60d3c26e81e503360dc4440914c83cb2864434800b000200bc07d855d0b7a0c1c1458c12833f28644348001001600bc07d855d0ab6100434b8edd033e0a9c6ea8138833f00bc50c88690002002c07d855d00c206842ad84011dba067c11781ef10920364012419f86de21a207dc5bd180a067a017c8690002002c017827b01f6079471e832509be085213dca1910d2002c017857b0ab61574041803f06ee0d3c43f81e48447240c59d41e5869e2eb438a89a8833f13ac1a78214805f21a4005800117ea16f41118c0509d5002e000800b033e00bc159862104d500be0f28a1910d200042e1802f033e0b541178c510b2e069408380b9086d079650c85bd10d200042e1800b0ab615740cf82d5069e2eb426e81e5050e3b7438a82c283cb0a2c614419f8002188443480010016067c26f83251069067e2e1886905aa16f434582be8017170c16a8a1910d2000401785bd033e09ec0f281a90bb20c3400584ee861b0d4c24e427b8b7a0ff41f98af1093a069c27282c1073e13aa0cfc8691432170c16a8001005e16f413d808100fe0fcc1a988e111c635c44d783070582067c37f832f0fed09ee2e18a1910d2000401782d50b7a079413d830d0016170c50c8869000200bc16a822304f50c360f28a1910d200042de8401049a0dbc2758c17188509ee2de843b09de43fc161819f034a0dbc2c18c311cdd07962e18a1910d2000401782d50b7a17640f28d7109d60b040cf860f188621ec38241e58b860b540f288690002088e1a784e1042b188441a41e58b7a3e32017c9ad082e4274017855d0bb22d8a017c41706aa2f348044001805e2864434800100ee088c0d481e50ab608520f2ca1910d207940f9802f044600040d480770b7a092410a8353079e176427584950b2e11dc0ac8848844700bc23d8869000201dc111853f185a171461183c30cca1b52123cc2d07b60ff41e18e0f1221088e50c8869000201dc01785bd048e0fcc1a983cf0bb223842c184eb092a309c26282231062310a111d1490445091e2de8869000200bc50c8077042a06740d18247005e2364621424782f2035c4248689002d079601781e50352))))) (q (q (q (ReplayFast.packedGroup 6 0x3946e7473b8cce020c2ae873a8e5f0d5436d859b0e5d1cee277825d211d1cbe07e8bf908b11c966008a768e47392c75640038bb2000a27fca4108fe2ca2001c003221a1c8a186c41317dd000e2ec800282bf0e7c18640038006141c27f882705e620a2001c15f00051c8e0af88ab0a0e000a38ece290b760d5420b8fcd1e85178e030814b0bc6233a0afc5d902bd1c4e2108ed482bf057c384c5230dc91c160d481a508b103ee24080fa89cf139c4bb82ef12611b96663897312551b6e2dd83551d2d1afe277836f0b051a86859800112c2144c42646898b760d5438c84f082bf319c0af42898b762cf20afc15f220a0a2233dc6e10679057e179828905ee420a001c00302bd199604e823a8c8b0cb4416460ba02a43044604531846e14c22d7c71d175e0dac6bc418f8b5e063a303c295205916be43485c30026154c28e85ec8aa7224c17a882a89ff0bdc44444f392c2173a273c2ed05e62502262c0b91d0d1126196876287e3224c28c8990877f12f47fe82758622417a0c7c2750a2e063a1adc6bf20390c1600b882f1d310b0e27384fe8583108c2a84275831e1474464421581ae28d20afc93305de0bdc4bc8523107d000e17982ed05ea250c29188368003000c000815f042a0ccc224421582be00040e0c4bd042906e63108c02836739b470688fa82bf000c0af84e70006057c000851d0a3206cc4ce89b113de0d6c0dc41b38002000c0af81b30a3a14640e0835b14f207ce89081f301a640b20f9c3bf1cb220920e0cacb10122bcc06985a1205906e672c89bc8367057c28c8003036644840dc8001097a0c9c28c8835081e13cc53c41b982be146400181b30a3a2b2c5678e5915e506ce001800101fe12f42de81b31879057e00184ff0b8606e416a85bd04ea00042a983270e2a12f40dc80990e8e184400081c1064e1c5425e85bd02be000c41a84c5227e257c06281f30582066c1f88a3906ee1f843ec87dd077e0d042d0848310d9070600083270e2a000425e85bd000620d4262913f018a0b045b882f90fc21f643ee83bf1cda120c372867c8373154c000832704ea1c542de8611097a057c161874701320c140dc883503822de47fe837704ca1f22182c5bd0c2233c439141c1961228fc2de835306de0c1404181f309da070425981250bfe0b1a161c001064e1c5416187468aa7000c2a940bf817e038a2a9c18f0a2e232227fc8c909fe2312282c9211236239c482890b199623ca273c5190a0e2ad2249c07301021022224c4490b862dac46e850715c9112628e85170a0a24721dfc8150a321f6a1adc5bd06aa1d1c0038b5f1e9906ce0d9835906b6005c38a8493000e181c1538743224909d661e8000831f22dc28c8a5682bf2794001c5d9000503de05d82e481c3154406f408b9cca160a003c4bf22a500167e48a3080070efc07b815f02c611242e180010ade0a6400182d5127e089c77686710e763ebc73b8d191aa2302410382450116154c13a80051dc21912001c449077e03dc0af81630b8600040018331101a16bc16a84e70e8e005405888d5029a1e24070849505d232e412f83011b02362c73b818f00c230240038d8489cf1d1c00a88d509cd16be2e18001000611241df880d0b7e0b547e0855782021d1a1dfc0f702be11240008003077e155c776893e8aaf182c3a386711f5e39dc10d915500c2160c2ab881a877f0efc07b815f089200040018331101a1d1c00a88d501ae139c0a682e91cee05f2273c5850cca0bb427388b10a0e290a273c6650b5e139a332c22b20860f0a273c2ed0b8a1b4c6e18a29218226ac51343bf82be00040018331101a16fc07f84e7077d182e4558cc72149139e25f84dfa2a61d1a1dfc747002a235421180d710b903de0af84490b8600040018331101a13447908333064e16443a388d5171a137c24a80f71ede0b5405c80c1189232e46c58d81102208ac22f80d3077d03de2e18001000611240af84df0b5e3c843a384d10b22165c40680f701ae032c0a3814d0c16139c04081f7060e0b1a273c6650b06199c273466587663914163460b8b8a1b6c350814d07b60dd433281ad02e612a489e89c489bf0c9c1988f210e8e235426885910b2e040427282d51e6a210c06b849b034626ca0afc00300020ccc0af84490b86137a0afc00300020ccc0af44e79db60ed67e382c682bf00040018449101a057c1f983b509ce16bc30585c50daa1b4c33f8dc3064e133c445874701ee19ec34587330e4a03348a886890b0614fc1dc90648d1308c456f82e30192182233dc5af0b8a1b4c6e187f70cf61a244da8d370a7e160c118801b21ad182e22480010006057c27385af00fe01d40e3874701ee180e305813489cf03fc1a881b2876b057c03f80810002000c224880d09a2165c2c8882f03ee03dc1638307108616bc2e286d50cfe1a2c42b415f8002000c1988449101a222c3a380f7076a139c0af84cf0e0a1cbc3899151193e1e0c20785930192180c1638adf0a7e1c223c1c0f7002a032c30481530f060b8c3338e930b051c4e000815f099e1124001880d0662222c3a384e70b5e171436d86a10e261fdc33d8689136a1ee4240853f094a14e41ed8faf0b051fde2e286d50cfe383441d478388020dd47d587228e27000400183310892222c382880d0e8e139c2d785c50da6370c07b8725019a1e0c3b69145058e) (q (ReplayFast.packedGroup 6 0x2c0c78333047e0cbc03480930c42005414784e3005207c20b7c1f521fd051e0c7800b0852000c0c7800b0b020ccc0f1840107ea047e034823e81270c9400b402995c210da006c8110396360c3e287c706f61f32005c00d031e002c00183f506460cc48a48001005200042e182cd0e5500a63ab89af0c861b6a006c00b031e00042e182cd0052024c3a3801511aa0034040807f06121e24000808100fe0c2400089a10b8a1b5433f8d75087e1e5c53e8507125900360008003001600340148093031e1d1c08f81f90b860b340a3857d0e2d051e001818f0b8600044d0800b0e8e047c0fc82cd0b0614fc0ca80010606141c3cb8d15026b081c6a4411f802a17640a6828f0ea60ba4076856d1ed6446c2c1819b107a05ea049c15f0053170c0008003001a0b34005818f09a604d43a39069187a005446a8397023e09dc13c86671cd239ac014818122aa0c0c7268bb11b0234646c28d750126093a08fcc3d031e000c3a390690b860004166800b0bb2160c29f855d03ea0a24866849502de0c0c08f805f0106051c72686bd0329051e0a380f5229505be00a8789223605ba09ac1350afa08aa09ac22b0aba156c29f80030016063c128824702690946041805f2079091e000829f029243342e286d50cfe091c1728169069e1d5a123c2f90486347406686391ef62402115c0030b86000400682cd0016063c2c18277045607d4598422b8006160c000866703d243fc3958875029208cc3e4867702f507a62c1800304ee00040fa400d8af600320cac5c50da6370c2798584801b16040064029851e17ba006c00303d200040c7800b0e8e00541f983970b860b3400681f9080200a40b780010b860b3438b416f802a180c0a6828f10fa0ba40cd823502f500a600081f90016063c3a3801511aa0ff43c884990a0a35ec26a8d8c801b0ff41b2800109a612f41b78dd502d218642ce859f02de00a42bf826b0d7a35ec6c08bb11aa2003468c40299baa134c1ed856f000213bc2c0825d1c8607d41208d7b1b022ec46c68e0f1aa20fa46ba8029077a02440ca41e982be1604001818f07e6100400582510a7e157404181e90566178c23d824683d3078c2e18001059a000c11c825d0f22063c128872b138e063c20083f30aba020c29f83fd0b860004166800b02920a7c86682470b8a08ac36981e91b86340c655860b08be242214fc3550e5e116a128c1e3000208e412e84ef06aa1a620f4c001219a171436a868f0c0e07a4392418985da289a07dc373003e13ba005c0010006063c005840104f2176403a807300e2160c2b6853f06121afc3a381f50512419471a86d50da619fc6e180fb002a0aec41882010d160ee209ac6a11a3a42ca04bc377069e0cf2005c18f00160cc414f400b8bb2170c000818f00160b341e1829f00d2088c23780010006063c1f985c309ba0b343a38015010207ec03f83090ade0d9409a82310f9e41942e18001059a10fc68e8e6719aa301c68a8d73012e012c0138251031104d63a38015227a20c43a98201177e04d21e1c18f00060a7c3a38069002a00040058081044601fc1f983090bb2160c11d853f07ae0f541129097040211648328001134217143698dc30786182c28384fe853f063c005800102be088e1f9855b166239a42c1415782ae088c23a859b17f1088e0ab847680170a7c001818f0002170c111800b0e8e0b4c72680e70e86180c14782f90c2e45442ec86fb14722044733474380020a7c07d46bfa0960bd459745ef8cce08c443a422380020a7c8668003031e002c3a382230bb217bc30182f915e24194000818f0b8a1b4c6e185c3059a1d1c00a836303f234742e8909709fe135c26a8d168c0700543e787530432054c04145efa0ca0004866818f000617642e286d31b86170c16683030e8e00541b181f9087e34742e887a30a7e11ec27f80850bde160c1fa909308e117be3a38085002a199c1988155072e11e221fc0010f2e141c4b04223801630f40c780030e8e005419880690b860004166829f219a03ec15d82230476097410c86bf010603d40a982e50bfe180a111c66702a62b7a08fc4bd0446157408f86be8447089411d40fba19a1fdc42b400b82be17640c780031886002c33380830aba08642c1823b07ea01a2005c29f2166310c00090cd0b8a1b4c6e1843f0bde14fc2e7901505f211ec07d89af001641ac3ee82228bdf1d0c34c858281f7405423d87e101f510fe14f8c43000243342e185c50da61a1c166857d0e860d042f789110016202421f8af103421f6c11145ef8002170c166906510120be42f78c2290131f240d189b68fc326bc3eec157204211e23edc9af08e91f2673490ff05c91b6e5fc8f6a853f000c0c786db0bb21f2400085c305a20a7c23747c9831e000c36d874701f2000414f85c30f920a3c3ed81c71ed602ec67547db851e03e4211807d02a62fe42b68dd71bde160c56f84d08f9300040c780030db60a7c2e182cd060635d400087970f07141c39dc96111991c5e1818d191aea363426b8796853f0a24198829e8db7000c0c786db02be00041aa873b0bb21c5c22dc1690b762fe430c845b034a2cd417247439ae213bc12e88748e2f071400085c305a2039c350830319aa31145c485130e2d1b6e001818f0002170c16686db02bd1cae00086a10e551b6e1aa873b0db603f42118459033a) (ReplayFast.packedGroup 6 0x2e2c38389b7119909560f1802a81db250400185c3099603b41fa825309861f0a076c9410bb2000c4a080d504aa0e7c3a7855501da186c2c18e4b06121e2212ac003061e1d3c2aa858304aa0882446c89d05e622324a1c1e31265250600180d5225224cc26581e2927b0534174493b8776053c379426184c214da499c0650afe177c0158f8302f6086c82e80bb04fe19041d8440d9266165c20643e3a01e0f8a46dc4c311b524e60a6893581ae05e20b0d01102c121361a7884c91b7251446d4933871a447a46dc5390a6e03b446d440d871a404c60f815102ae1032498cb35020a0a3c17241478c4200a206ac1472036000c06a84f9039524be445853f0a8a003c0e5492d843a209c3ab8f1e92430874444454f871a1eb429985970a9d158610e800f0ac2222248ec48319e5246e2618834922b11746ed42c1802a0b021f8c43907e1209e2638826888716ac22140f7851e03da41ec5ab20c5027e04f883c88c312e4230491397f21272488c9eb122a0be429f8df8911b22342859126911b223428c8968921f076c49a490b872226ba484c28b1dcd2416714888a920718bc5fb49018b7e04042118fce83730cb40dc448d8386123425983cb1a41194e04086528aa3105c19685510e2f0cb438b48fda27e0392070c4171e862cdc07044e589ca134247dc3270f1123e6199801291ef26bc69740a5814a08fa1dcc21d077123d6001888b1906406a479c1a3010523c62dd882c91df376c79d48ed986a199c2c148e984b209fa473cfc921912396790800291c715543a787c104ba376c27748e18412344a46ec82f0131121638684850265236e1c3808291b31bf476f853a91af29a455e837b1531235647b8b150a1e2c6a433c25d187500962cc802485e3219c1788a2c91a301e42c148cf87da0ec2458cc2516d922b62ac85388493266c12484728fd70eec3f5801684c30f5c13048ab8aaa22a62618f3685ef0bdc4ac4845900a2114433427184e20e3413048a7869a1162444c2e310ea0c22177c2ef12b121fe0aa8472906f0c0c41b42ef85de28b2434c151084a0e4c23b486383361c0a42fc08120cd217621090aa8ad701cc03a856a90a7007c2d742fb951a27e417d8a1e90a32c6c2a18b1c909b0c641a58260908f31c411c4453890e114a228c34d08a10bde17b8866908b06bc552483f9b9a35d241dcd95176a0da46c84837828612544088d96905316542cd81a9114d206624a8818904f0e2c29e4825879e14ea40dcd2d08e520666c5876f8ede2d445a2847d16710c6e18d8456902f2eac640481587163ada405c4130bc11f76586835f0fba1152404c35902d11fde1888dfe8feb1ecc42347e190e609823eec07f1cbd1f6e00a833a8fb31f641ee83e511d11f6648783df11c91f0e2aa87c112ba1d3a392c7c30e491f367b385388f931f1c6ee8f67098e37ea3e3c3bb0a7100c63e3820500611f1e61f811318ed1f1665e8acd15a22b6a3e1cae90f851d0e1e986c68e571cac3a147c3a08e2bca3a1cb2b169e120c51e472ba1ee291451e4409815610222b3c25b0acd187e6be84d91a35046e254861f02351c965718aee8e2f20bc38a8fec848f3d0c77c912d090e363c00482468c171064305831308ed1c4e7c7884910691c260a780168e033f4c8a483130c5e1e2480789d88df705442fe46dba0a6261a350c06110351a2e06c832d002d198e4c082ed143514ae29589868c87199c61b80828c731d1c00943a786f60e9a314c4151499185e06b87468c17106446d86fe8c0f0bcc4c245e3930a0bcc4a54223844625b22eec4bd1c3516ce3f282f30fd1169603287728b3f09b44a545859f0615fe01583470bbd157611e9033047d141681f885689ff07ac4c644f38c5e4522237c9d51c5e0764495410b83122632084c1090e02443a084d10f021604240cc811688b7261417a8858887f312c54e442d8e12222a15bc4bd056d0ffe18088d887fb170c2ee427b8b2a313a129c27b04a50fc62d285b2817f10d405f43e981560ffa15ac01511a9078602681e0821b0ad408643b996a614e2161c28f1f6908ae2db896e84470bcc49d41f390721fa40d7898883e31f0c17887f483d316743708435066d06ce1ac84f4831f00541ac871280070ee4001818f0002170c0d9833304460b0c19881810e8e0c9c46a80d7045607cc53c81e903e108ae0de822a83e70cc428c88b9000223041f090cd0b8a383c36a86630cfe383445e41b38772000c0c7800104460b0c199833103020c9c3a388d5036629e454481f30c5106ce00090cd0a32171436a86d30cfe1a1c0d988a90fb223b447c8ad711dd0f0e851889283e338fc0f842eb85d62d921ded0b513190ee60018a188577277c4c8429f944a0bb44c5425194f23dec544424f8a8634da123c171096508ae6758f8b02f1088e111800307e1088e17a8003108907c6591842c83d316942d38a0a8397263417a8860832b0974171418186aa12f485b828882df04ec05c8138828f142c82840939386217a005c3cb0ad1000e005818f0666000c0af400d83421b7a001c18f001610a4001800b031e0ccc6214003830215f4005818f065e051c00180010016060413b816f04f217642e182cd031e088c0f4866709de0a7c43a8bf9209e08cc79380930c42180c0a980290cee3b740068e4d05390606005818f0666078c00181470b06))) (q (q (ReplayFast.packedGroup 6 0x1c246f04633879a0cac200c0d7002d08961958017079a0cac200806501ae05f406083310baa089416c4401865638ec1128dd5080108961e681bd00ca04ac0be8017029a0cc483680ad010208947e9440186560f34032801701ae05f40608136879b238c1e6801507a312c427943cd91c612c403283b111c610041e683cf07a20e140408331037e01240db84a10e12239c47484cf13323f4c38089d90bae0c2416d83b705aa20d449481d30e4a18ca474c7090afd239e03283b111c637ec200cc8d095e1002471c7090bb61c2489a88df0656238a46fd1490156237a471c017226a0e7489a8065029e109c807817d19ae067405e85b71fde1674267802a8e13175471d416182c20cac38448dfa2920cc420545fd9dda17f243fcfff1f0121de1578efa902b086411d43eb87d64522342c4cd0d0a3f82404c5ab0a8641223f5c0a31fed16c62d885a9142d1f766928d69040a2f023dcc4812009163e236858e8f430f24590473f8b2e16640654229860608a446f473588ba125237ec8090fe919b60d486d08bfb12fc2a7821d1e461eb440a87cf0eae21dc79f88750ac236fc48d45c1882a120c77143b9897e3bb410e83b90cda320a2b3c4170b6e10dc19687dd1f99099625e85b520be07d4040826506ba4162297c9990acd113e14588e7146d107617c8f04880b16f40e0890886b7446c474430f8f0e222a167c5d703890a8655688c304da2542053c41b0b26105c2cb833320be10742cd873e80f70a84167406b80f60c4c035839b072a3c84040807507a22e14800858280d70c4c03d80a70b060f4429783970aaa001403d80a70baa160c035833300260c4c7dc87cf203501ae03d80a70b0614bc26883d106263ee41cb83370baa1f3c035835b061e10140ef430f8ce20c3c31744058cca3e043a382cd007e05ba1adc2cf1aea34646a882070e7501ae202807b014e160c297831307a20e5c2aa85d51f7214fc2ec835b0ece1f3c1cb806b05aa1e821adc3130ece1bf438a839706b61bfc199819f008a113a1adc7cf066e01ac2c9835a80d711cc0cf8cd7203605ec338806a889f074c227800115e9113e5258a590f72293a202c07b014e160c18985d90c623ee43e78017201e406a053c0a70bb218c418985c10803403c00b43b58e8e3d820aac2cb0b720b52078c5910b320ed2053c0f1014e1342078c4bf0bf9029e2be83130ea63ebc053801b079e182c2398f61084e1d1a053c397097e14e43a98fae80f700241e28873014e101403d80f10c5e164c23984011e4205543f540f1897e203404c407b801201ec05383c510e612fc042822108e501ee202840100120f1443980a70b2601ec1b780f10b260f14439862f08e6030422c844e80f7421c317874f10fe01ea2e0c3131062406a227c5d50b81101600483c510e63d8420c80a70e921bfa110c59d018e18ba053c3c511c6176420280a7078a21cc18984bf04421764878876711c625dc7b08f5d112a16542ee81fb0bb20f1443984bf11c63d847ae8313112a17541108735058a43c43b3844f11020b3c4dd48e384423c8420087eb80c215647ed81de84430f14439846d033a15ec110426b84d608441048d0e84d72e9c1038b98844301f47908313097e14e43a98221046a05ec80d41ff84ca07dc13582a302d1073612281ff039911be2378e2f1316075c4a8471190ca06bc55140ed84fa2684388823c805f000c000851109861d3c3f5802f01da3cba017c02f08522d5c16d84fa8fd7000c2aa892101b61fac001800101da238a490c593086d19ce79785bd11c515c679f85990f590e8e25c8dc90a4e1a4c33985710745197624084110cb9209e881821d104e1f3c3ab8267124126ae17689f493530b747c847e593521f924d0c07d134126a61368802934301c413f499d98822e8c0898c788b3f22f42cf8a88933302047414229845239824cbc6592125261e7f7807d1bc100c6018897d973a081c5d440a59d5202940244979a26a41b24bbc0731d9525d661c8b83022631b24b7cadf1cdd25a60bf819782fa065c3814967851a3862319cd551a3635f43198d8892470f5c74841d18b0e074248fcf2d1cde08ea475c91f124612ec475480f864e203c3a34963879e126a1a3c23d068e08fa49dc167194a059c5f28c2e92533f2436282e2901f040447f880f03ed19963328f80920f11fc7168e2491ff16fc49d48eb91fe24a44758907123a248a30dc28d0c351f3625f87cc92c301e41d8495f86561c523e4cfff0f91257649484fd16c125667e18e70921f104c5ac48a1a2920de4710488f95123dd456141d983b2243c44741d983b2077445047e38b360a3421b842901bd1f560fb82bc8fa71f543e981db0fc524ee146899887030e042e84271927609c23b1c3290ec525560c88d369283106440d47d583ba1f5244ec94509d91c4e145871288df132c23747c3928a14e2383c7c70a7a0f442ff461b884625f21c5c421002d0e1e61d853d0abe3c521afc07d00fe15b2187c14f01ae3d42076c00301aa25040768065061e457413b857d12421664791430f81aa03b44a084cb061e160412a430f81aa000c4a080ed0996170c12a8bf104f245241c5838d070e0b341878b57008a16bc1af8dff17250c3e2e182cd01da250406a8003099609542be9149070e199c13b8bf104f20c0c032832f09e6078c8aa8e4d0b4a) (ReplayFast.packedGroup 6 0x14e43e6856b10fd0e4e0a883928e6f0cac0f1471985523e7a380d1530b7e063400b859b21c51bf615a87468acf29e428788ba88430ccc21085668deb1754464440d88321b747998151081a0c4c87082af1ea10d1e1a3817e881b3d5c20646838c2230f233cc28d166519de1e7890a8cc302f4072418b83161cda30fc1a1135115462af8ebc88430ccc2a843458b560d1218dc4210635180e263884c8b6312f447887f505161bf22d1c28b05a30b4467b458f897e1eb43178827193d15b625d8c2a8aaf093478242898e9e086c3e08b4b1ec21d1c14486728a9f09dc40a446b88d63d22274c26d119913963f287d689bf0b547d844d98a0a20e2264c5430f7110964e589bf084a269224bc683128d12162ea8012888b3ffc44b442590d6263a1fdc4191e890f367b18f8086470a2c58242bf8b7e055a031c5d900c6103444541d7912224644b581d713b907c63e981f082af0afc75882d480c70fec222815907ee018c1fd81570646199c847432387f60f34222842507a60204031806502ae1754191846d800241da191c15907ee0c24444883102d20c8c129406387f60f34212815700c60864119888711a11116042847687f70fec1c4801687f711141c6842508d20e241c2846d0baa0a3c4188bf905d21b44333806307f608fc2ec887d090a2bc43b385bf0202186c05784cf0992431c00f90a8890b17641478bf9106221f40e28cd7139e1d9c2df84cf099201dc75f4445884a0e142368161133e06743338254884b153c4d7909708e2109400b43cd82ae0ec4822881500f10e5e0a885431dd2445410983790727125c1744375928a003a1a6c9c91ff10b4625f87ad193e0e4c00b42b9817605d406f428980d6109c1244271942a28442a08a1284b709f4680425986461e220f8c7e70fda075c3ef4181911a429a091c12311fe1d1a091c123097a137c0c04123901e07e2045c4d1187a07c404584e5020220ba045c1f104b6048c2688c3d007e09645c383b3055a022a12cc123187a13447e381f101da239455b8271007e3c842ec825b0b22166441781011cca0b1c1448c530cee2df42a58b4d04b206a45bd425984b20c1c333910d05ed0a26268859703e21644080884283e300fc12d8c3d03f207c45c5427191ca03b4562425b91ca03b44654177906a07d2091c0ed11ca429c076803f09a212f433c88e51e42232c5ae83cc807f00fc47280ed09a20ccc1b88719024620bc4f380f9017203041688ea902ee033c624421580060b3410a403f807e1d1a10acab71b9a1e8a0d1c5a30b6100fe00f828901da0dc419884cf007e2c4c0d182151c9a0b4c2b580b2842b03b400f82890662133c01f81a306e22c4c07c8459042a09842b182cd016508561e78873090e176a0d1c37106ea005455b8003034603e422c82610b1e0f3c439912d0bb5068e7268e050ad60bac55a40b3816634620b5cd2909b2368a059c4d70c3d00fe1b884cf06660cc400a801f051203b401f8ea91c9a3eb403880750bb2454c169911b00d6085422c80b901820804059816b03461fc43d1421585a6126c31e814f02b202ec0d187a304e237320d1c7970f96311201fc3710662108c00a801f051203b407c803f22ca11641d58595042a068c3b6812d03be327c181806b1e760f5c12d82710f2e35d2138c3030f061e8a12dc271156d068e0d1858f0ab23cea10ac0f900062adc166801f1a32135c30f83d70ada0d7c749825b0bb219840ef82151f0109c600f88ff1a32135c6c68ec90c0620fa114cdcd19a907c616680ed8c2616dc07687470756040407c82ca81db03b4114855703e108a630982cb01da07c407c874683e316dc22a84230e8d03b61a683510bae11340f880ed0936303c0d18229002e1d4c06b901a845306741b8813281db0dc422285b703e203b4226834d06a20cc4267874703be1674416913f018e04cc23b8397045205f480d4229973e39dc33841f18c2616dc1a6844501da133c2ce8715059503b6222844d06aa0d341a885b7066617542eb8f2109a20cc41b8859904e20ae40e284851c02126c607806901da01f40d18bf909d215740fb82c7045207c2242c6f5002e056480d42b99e42175c38086f5002e402c24281590aba0ae2380ce010936303c034807d03462fe4274823d057109c61a683510f2a09c424d81a3033a24d400b42718c26112c226836f06e2410418883d30e0209c4198833311be134443b80170596166441b48df899e149243bcf210f2909c621487010c2617542258445089a0dbc1b8904106220f4c19e8017017a44fc1658e1704e220de4808c0f00fa3972380c44b088a113418885f9034618c43808fce903b01cc12d881c8e4b0f5c62943e785be3d8a1cec45d073902361ea858280af02341f380568e23054410e88768e0302148ad8016881b1034291463389da13c41ea8fca8a5f16e425e895f01310f365be852f170d0896388880282c305847c1899f01760fda0b0c1610ce208940b084bf07ee44fc38480d7079a44d446f88e902aa08c47d6832b06620ea46ff85db0b7216d484381d30d7a22da112c32b079a1c2411285da879b058403284b10ce23f5c10d8650844b01940be81611dda12fc2eb8331002e0304064814f018e393c2ce85b70b8e16e409b8a39106d058603283cd036a08941d8832b0c6605f400b814d029e05844ec80811fa6)) (q (ReplayFast.packedGroup 6 0x134028804f06721ea43d587b10f363cf42a186bb1f421a543c78f11015e29c219cc065009a01440258745051a16dc05783390f7e1e943c583a51e3a3c4219cc3390f3a040c3cf433980a2013c23f8d3f05c20b7c370878884430134028804b0f7e1e943cc83a51e3a39c2063c5d500ca18c406387510e8a08841cd822b051b1da43b0805100960e94081866f0d1a1e4a110c74502a20a32063c63107c6031c11a867100ca1d5411a83390eb216d4261838704410ce60ea874500a2012c25b8fdc818f175419c81fd018e1d420fec05f0292053410e84ad06ea0eec3e440c7867218c42ea834900ca0c4c063823907c626641ca40c782e608cc10d8535002e266c6e380c70b3a16e42da85c703fa1e4439d90d48673175403287510e8a0a340a889da85e31d14146c7610eba040c39842478eea1de43b587770206295a0e1c5751191050e06887e882070144025804f0d660e92006c21d0a6615c4006853a81ab42fc017c1430206091c01790cf0daa0a3406a85eb12910356347800301aa17ac1678a1d0e22070c53742cf85da260a146c1031f6e091a0e1cf17038636da123c14300060354017894b048e29fc3888626848f050c54089f9005e252c0018dbb130a1b4c1768dc3143e244454641c3827a0de42b8414381aa00bc0a180430e3a13e44a941438006050c27c850b157222ac56141438286159c0a18003115613e453a41438b42000c27c850b1c6a1b5481686a90cfe425414a899111562632017c13f05e6142c27c8143044e264401783bc831f1064434875713c5050e0a182f3044e26142f589e8828705d40a182270a2243a20bac50b2211050e00188ab073d04fe113888a813700a40218f4300920cd419685d9013612fc00b8c9f017a03643d98453091a1f8204dc049065a3d0c0218029006e105c09f8143096618d404d88810385050e09f803700920cd40148247000617641968f430086427c39387d1177e02e472f812102ea050c3a9883e82eb0cb401b841709321a147f8413f809200dc19a8029048e17641968f43008611ec24784ab177e04fc586844b097a225209fc003027e050c3a982f0827f000c386887d0ea6373441d8a33158e2b5452b886f15ea2bb409f84648287217c88d87050da23e6411d409b88b21fdc22a404981e2010e7a18037005238a40ba80af00860124169809b122e050c5d880350e75026e18182d31ae9012620b80db02ea38a401b801706223b542ca82e50e0a3daa021c0430092026c0bd40af9c523d0c01b84170b6e3f3418880ae82eb38a401b8417166a3d0c06d81750b6e115c188801682eb3d0c06d803702ea212470d818f052109ee00186d6831f16ec714818f0ead05d60ba802908921e9a0bacf4301b638a4014803702ea09e473480490baa004c2be827b00060eec317853684f70b2c46581e3171505d67a18175047e036c2ea80291c52037c0f14229810207d43c14225916225d20abc3030451040e21480d480530ccc014842901e31afc83b4029805200dc070c5b705961722014c4170051037e00980de806f221401b85bf0dc23d0c03380af81b6005a033c06701bd029655e8ac511ae2afa01bc28d015e005c18889270652021c2df8417006e3d0c510845705720a943058df4806f0a3400b871703c60c94188828b0b32021c2df80a504a600dc3d784ea814b02943d340af810e0a2c05781e30ab902be1468716814b07bc6b8900d04f5021e043828d0c5e021c2cc828d1e86038414585bf082e14dc29e821b002e1c5c188832522ca0c5c7ec845701be0f5c081888700be055c07880af014a190c2d781d994a2295c28788b6815f166429b853d110e08c40574157890e1d7a057c3d7051603c431e8ef7008e02ba078c57b080503861948016810f3d0c04385bf082e0f02043c0db00cf021c08080e10bae108c74a806702020a342df84df172d0386043806701c2016407340e181c2021c03380e7065e0ccc47a843f108a17541128b8881c3021c08085bf07560dc41b7842308aa019c05d80e7066604042df838b08463a5414681c522a6259c07081a90d8a137c5ca85d51d76232431e8ccf0a6a0ba473740e1838a454c2df810108463a541d5828d058e3d2c07882d5175a3f242ea8ccf047223243b382a109ca07646394087810e019c07380e1002a0b0414685dd0671038619a81e2810f019c00a80870676011c08085bf075603840ab8423051a03cc37982cf1ce91bce16a85d70baa1bcc46488b70a1a230a379cb95088f10fc112c50f0449055e211828d01e623fa043c06702020a342df80e7066a0adc0f44067802a22043ed8067010e133c8a9408783c6019e08085bf0756439c1b7842308aa021c00a88810176022c74d815703ee2eb47e4807304ae019c2c1823f0301055e045828d0b7e055c3a581010b7e0eac1e984230bb2303c37984468fb7108c14687db1a0e0b023f6c1612035033e0e280cf108a30ca3f3c4bd0fe90e2e1a883ab0716115a3efc5bb031d0fc650683f116711f4e3e984fd0a0620823e9c81f0a1e208a3e6cbc31a4e08146b547cb81ce3aa436c87728d5b01cc73c46858eae0a42327c41f1b7d019e11c80668c9b076c14b864d0c9e1ab434247a381861eca0e9d11703a51e5670b882c8f072124491476d99fe080c68847679992083c5bf456b91922e246674539897e) (ReplayFast.packedGroup 6 0x86411a817b02fa1b640cd80d700c244d480e407580ea028600185d520ed01d62cc8075059e0b9203ac0a1135e175403a83d50b2e11c442f84bd0bb2029455b876f1b1636941539156814b133c47240758b2e26bc23885d50142217c03f8599097a01d488b83c706621d1c2c180a512de053423640a5897a17644728ab70ede029203ac5d500ea0f642c083f307de004c267811e8143166425e85910b2e26bc2ec8c3521ca175423884650cce160c057824d0142133c11f4465986a0c04057c0030be602ba229c1f9059a000c68c8ab708a611944d543cd850e0f3221fc2cd000610fa232c1eb1195114e4b881eb11450e6e02281c70735112e0318bff135d10fe68c88cb156e07ac50243eb8e120ad431c43b5993e08741da8eb6859f05343a3848483c3006c0d5800114f506ae45d843f07d629e40f083310355078652e8a7d07d629e421f85d714e20f8445d82cf14ee13240f08a6c859f114c53a843f1bda006c4f484c3089629b439482a3054e0b3c78f8a1c889729f41f58a7908a629d42eb8a7107c227a422587b888a70fac53c85031175112e29f800f2061006e00d843f94920fac53c851b1175006e1f58a79089610fc53d8a7d08a614fc2a1854514ee29d425f801b04ba012a229c43f14f6112c0768a6d14fa175c538848107d622ec53c8d370dda17a42298a750b6a0cc452e83e10af2084481884bd0d060c9c3ab859d0c320d4c1b789131785114e1f5850314f110fe225800313060bb450e843f13d1112e539856707d7175453d83eb14ea141c45d443f9dda215a1f5c98307d629dc8188b4b1c390fae29085d5000629ea1f1c4ff12d90a96152897c877b17640c043ab8fda1b921d2c2d50729026614580988743170c0c0402180421832036c02100d90e7e010866887372dc40988804872b16f425e80011bda30f430883270e2a341c00b80c5227e28e409b8804871f2b0c274895a871307146764385a05607da14ec29d000220121abc73d19a10ce639689a28643076c326858b0b1a13343578430863b107c7f842f190be2bc2159c72906aa422c42442a584222382146c319064213d2123c3651c8d08ae15280c31d4508862dd8ffc83c3175453c80ed0357143c539418f879223ca0a5c3e10991041e7af8daa820705840d540eb85aa033e07380ce818f40d4450869d1e5102be3b78d23156d014610e85fd0a710086390871b0042000c0288755015e0bd438540af9dda3aca028c02100a2142c3b040518bb20084001802100a21d5400080d480a31c84028870b05da1ce4776871a80430084385805185ea1c82010c7650bae0082027c28501d501360a88869031e13ec159887c8043008438d8720809716d42764021829602bc06381030baa014402589630041012e2ea8051009a012c027807f02922f6c10e8c8c8043031c05781030baa0144026804b009e041c5ed8be9133e05f410e821900422bdc5f58be1076e07841848f6b0c6a2f7c6518bd10b9610f43cc41e1809a012c8448bdd210a04ac89a4107829a031c057810309e617541d4805182c20144025804f07622ff40f083a1043205241f3800b07d6303460d8dd91832172c3df87790a1a1eda081c0c700960144115804f17fa08740f08149015e040c23d85d509360e541e48745182a0f843b041038456014402580c71832013c5fe821d03c20f9c60682e10292040c05785d5051a041c300885d06ae41c2083c0af0e56088412387508207031c05781070206276a083c0c7020e0bc489a817e85e3031c025805103c2013c5fe82df181a052410e80af0baa0a32083c0af018e0144025804f04562ff40f082df043a052460685d5020e0a360258051009e2ff47e5849b183630642e582210f7d041e06381e10baa014402580af009e2ff416f814d0292086410e82e100ea1e240258051020e212418e87590ac63c0c0fb8bfa820f014402581e117422fcc42e8107092a2f5c60c8811022a39345b4422b815e031c17883cf02060e6c11580af0baa1d44146874485e30e64081cb911dda078a057c0c70296054438880af02a20784026804f00962f6c10c82f11eaa05440f0817b009a013c0258bdb04320ad419c838321c2040a19cc38f0f0d0bc60a8817b1eaa05841c283890f0e02bc081846919ae067404185b70c820cec3ca80b91d29040e7aa900f01c502be057817b0dfe06744a040c78baa019408187610442031c3a8805100960ce4337839e8443013402887b10f4a1e041108f1b015e19bc7a3878a818f031c081876100be01943a8804d009e091c79f8571043a166414783490f8e32b417387070c5632742518cae848f01441de877b1f121dfa081c7510ec20194081814b8e720bb439041038e221d143ae81030ed1031e2ea80c7048e1d440a5814f074a054403282f0874b017c1dd85370a7a221c1f142478baa0194028804b048e1d4419c866f0ec20e7e1d2874486731d34346804d00a23cc43984247818e17540328051029205341c3833908f6126c1eb8495015e0e543a2839f07560ef43dd879f0f0a405c55f82471e6e1d621dec04d00a2012c1d281030cde2dcc3ce43ab809a014402587bf0f4a1e2c1d28f1d1f4d0e7e026804f109220bc3ac839f0f7e1e943de85410b110e7e0288abf0f7613dc3da4395809a1df43d487ab0f6211943cd438787761eb219cc0c70baa)))) (q (q (q (ReplayFast.packedGroup 6 0x294c05e85d503b201340e0800e818f11fc063404d817a17540ec80c514a602f400790e7017a37b43fc80bd001e01342dc804701f20efc3e2849518ce0ab464c8bc501be04541c440f9801e12f438040df817a12f40b08eab1e8a41640ff822e809b02f4026800f020614bc2028b56809b294445b80df0a1e295a007c00f0bd9006e25e85b5065a1914132400f801e006c026844914a101365ab800f003627dc4bf828514b616b452780bd0baa295c0268a550a4612e42a18043149612041278fe50dd20de436586dd0c510136081800f003625fc4fb8a4f0986013452690bb008615843d68a4b0b360de471384970ff1003e4bf89f7149e296c0818b5701f2294485d82850b5a045c00786b7023e293420985e10d4e41f4266411f817a17543888a57072e295208bc5ad2176003c351893720fa3f7a007c4b509722954388800f0f5a293429f8379210103e65ab842b12fe296c85d80bd0baa295c0b08eed01f23d147b0911e8207031452941018d6e03fe209893681f329545268a4f2186291a062c0df018a295a075ceed00a1037e2ea80bc818b140c45b40bd94b200042f680c521d22d5c7768a59017a0ff2067c05f1e0a0a2c12680cb9e7e1ccc0a683ba81930ce44c440c580062962060c5430181030e10e810281831adc375910a8073163c01c40bd94a202be2ec80d4814b077c472409985da27ca045c5fd05a101d63ec88b6807f3aac1104039801209ea00fc009003e00e403e81a9007e175403a80031b9a0b340fa8d190fce0d7c55b84d71aed01d60c682bf097a07da022c009203500e62ec8045007101be0b584d709aa347a022c01f0bb2011425e8771063a126a022c5d90012007c2ea807509360fac037804512f63d8c15f40758102194c1e981f7057e0852037c01f008a01bc0fb8fc7076601cc2c183051f020fd4160406f8bb201142df801f00120afc32982871cde1c946078f810b06237419583f51dca2c4a022c00908a5007e00f803f8bb200e624a80090baa0fac80d401f8012175400f82cd101a004c80d401f807217542cc84d10012176401f8013008a0a441fb871701ca03fc8b1801f057a06a473783cc803f007c09884dd11061992022c0f9017a0b6201fc747007e03e405e8136807300242ea82d500721d1c091803f017a030c00183031b9a205c402403985aa00242ec8013038a00e4001884502ad00e601b800301d50026022806f0012166c2ca859905160a3c1fb87470c8a3aac76a400980722fe403780450bb216c4494807507920fa424d8667083e002423b85d502b20b543a380df008e1af408b87d680eb00e403785b117f223b42ea803907ae0f4c03785b112520114052406f808a176401c808b00ea0264037891307ae1754052c2d50166000c55b406f8072176424a804505160a3c00182f10c5e005c037832d0baa03aa045c0a50071011601c808b008a02bc052c0c10b320a3c3a380a4818317645fc891321e20f4c1eb9027125102be2d880ae811717540458dd307d63852045c08b0baa06742ec80c11c02126c0e383d3002600fc1bb40c1811606742ec849107d6199c0e385830b62136a045c19d0bb2067c24a81c70baa0faa022c0390bb2011424a808b0e8e0a3c213815917f2206a04cc1ef09de0f5c489408b80721764022849500c6067c1b083fb011619dc1eb911f0b0611dc6f18159013216642c888dc8133056400b832d1bd628ec09d8f8b05620262045c5d9092a0fec8628c1c80eb17641e989130b2a0a3c3a383bf222d011601c85d500ea00fc1378de30116011411d82cd07a611342d88e9303ca160a022c2210072175401f808b00060b340228ab709b602ca03ac0750baa00e404582cd0d7a05bc09c813b04ee030419686391bd501d62ea807481170a2c2df83ff1d6206342d8872505fe03fc2cb82b71086022c03085ef0b0501d600188ca807300e403a828b031a165c260801702023fa203ac03900ea16c40fc40c18aca080203ac0390b62175421f40398bb201d42688039014a03041df85950b6a16f4062831106ba415c6fe80810b0608c444440c5859a346400184ef0ab617bc46586bd040e393c6ea8d4f1a9633341b38ad8818301d401c80a5222e030400185d5059a195455b40c1807201d44d785d905160314060832d062a1b848448eb90556004c6f582d9019d0306180828b09a2176400b80cb05d2053406480c101764224304811f00060e6a08fc27909b614c411d40cb89a2005c17f83010516176411a83e70baa004c4b08e0b0c423ae430480cb1102033e02381c505390316145803900ea13444d785d91fe617541718013043208c411a80a1018a005c05d815312c222d470540c5802a1cdc116815c814b0294057c1f9051624a2052c0a51c86097417187cf062205a2052c4d1003e176414585bd0002341c0e084050de244fc06480c502c20b9472a85d5026e033a01cc327007202943a987cf0e8e1d5c0648fc91a0e0972052c6c51c8639541ca40398072028684b89028073029403a80a10baa1764199833106ca26bc113811f0d320dc405785bd00020e5447e83230ede03ac1548133021e2e7c01c411f845e02ba052c0a10baa26bc77e83270eae1d1c0a682e9043223ec2ec80a5060202be00182cd1031029683483090d420e92050c075064e13442ec80a10e8e23ec3ab814d05d2) (ReplayFast.packedGroup 6 0x1a5c00983070606194c48f874704c63f6c1558173002a0ad430d873f003e13b41b182bd1a460c7200cc01905f901e67228582803300641434057812e02f200cc01904be0bfc11c80398072078a00cc0790bb2066c04680b3039244d404e915d04760b6c88d8103008a028c00c8e01033e1bec7f5401983fe058c2b789af225602bc19f836500320af42df867a8033360c6c38bb318160df41bd801900ad02ce3c3885f0246176403c81bb02061e1c42f828b0146023417c81ff008a02cc07d8efd015e0cfc09482bd1b060dec15682350436110c09b412986a241ca07dc62b0b0502ce427885a811b01e42ec819b0e061e1c42f828b011a028e061844b229102360cd85d901461c0c3c3885f020604a403c88b5011a160c19e83150a7e18ac2ac855b03c607dc7a78f330f220c1203cc19b0bb202ac0e380b3020601e412f908e80f3066c2ec80ab038e02cc081869700c201e4420833f008a087429d40b38166066c18382630d7a01ca059c19b0bb202ac0e38697060e3cb432982631fa608e416280fb06e602cc18e40a9850e01163b180448133053c057404585fa010c04c833903fe01141a584b902de081c0c0801b050a02a405782cf0b8102a60a8860a81330bf402281ff069612e40548043051605d405782bd082a02640b78221059e16ac4358ee30d220a4c35184cc813302bc0ff8323013208b434986950b560dec35c86ef0ba23e1c29640a9808600ba022c8f90089000600080a88697000455743438002201219cc00107e10c8e0008424863b000455b4305800223aa17ec0010dad0bde000895c85df000417742d9800229ea169c00105ed0b3e00088d68583000446a42bf8002234a15ec0010edd0ac60008b5c855b0004592429d80020fe2148c00122810a2600090a6850f000483b427b80022cb2127c001154909260008ac0846b000457c422f80022822116c0011349089e0008afa84430004534421f80022bfa10dc00115f9081e000899283ff000455e41eb8002147a0c0c001140905be0008ac482bf00045b3413780022c0209ac001167103560008a16814b000458e4099800227c2039c001119501760008b1a80a32c0c041400785be269a002d00f015d000e20c80ae800300040018073097e001c00285c3059a3464103805103d6017404c83e280a3000c0528073097e001c02888e5000a170c1668d190ce208c402e8303040e1e5c09a40a58dca0176028800300ba01ce003815e80d711fc538405d9dda0292028c0010d7e406c001888b000e170c01c8050800f001c035816f00d6001c06a800100ba000c03988ab074101ce035800703ce001c06a806b00e6000400188f5026e1d3c2aa867304ba10ec87f859313c6139a09bc06b026d01ce06a800700e601ac2734073800601cc2a8806b000e0354000805d040e170c0f382cd03021d3c2aa83f504ba160c3918b8a80e7130c039807d043e1f0a035c00300d6130c5a5821d03fe001c0f141ff83fe000a09bc007074101ae06a8007053d00fe2de81371dce0a8c01f4007840e001c28e800e800f001c1038331064e01ac28c82ba80d7000c3ab82d1040e14643524007800630f40ef87c1062630f43a780170aaa086c1188583078a0ea46e8800700d508560b09064840f000c10383c3112644dc17a8eed1055081e06a88c284031e8c74a41ff8472111411e41ef87c20aea0f2cf8f123505d620c89e281ab000406a85d902e907667698ea9047d054e10e81528363034c0f041ab88e202ba0c8c6ff015d05be2e183bc82d73e9405740a996322be4054846082bb400c0574157829a0e1a0a9d091114904ee2ea84028213389c44540f1825a011a00dc02f0baa006c5418a890a1e22f200dc5e30036116c77686268037116c5438a8901e2297c0848a8100361bf405790c31519006e31380f1151200bc007801b0a022a1200dc40500363aac81b40f18bc603c4541816108b503c607888bc8213175c017c02f001e2614545851105e60424541402f951604ec0178a828277181c084c94b130a2a2c17682f5143e21647768002805f0004285802f0bb22a22078c5131516143c2ea8a8881430a8c0f740859e0a08742ab862b1049017602e86bf010a2a0c02190a0810b27f42d3800f010a2a742e286d30d0e1b5434786bf00ba000c05087ff01ba03c4057840d053d03c623e84151b6e0d0c28b837915521f0455640a18872170c08782d30211021600785d90a2e2ab202ec5c3000629cc07890a1053e1c44042805d015d021671a8a0e800f02142ec8249014205643ab8bf91ed6001c24e4139a0f6219a09bc00f007e100c7558852823f142400740af815e175454b811f001e146c45f41318a1a003a091c0cf22b9047e05785d5152e3f5405780ed015e048c1998a9b14fe06ac08f8a8f12aa02bc2ea8a97153614fc2a2854315262a5419888ef20b1048e54880af0baa3dc454b402185fa06c432b8020823f175c05741178322395a07cc501001d037e0678b90815f02bc54c800301be089c49f8a9081bf037c0578a99000603e436d8a9102c223e445f82890a0e2a4a06fc0af1532000c49f8964815f2a6406f80af01f1040e776800881f32a6400180f9152e2d1c54c40f98db6226c776852a81bf000454c40c587be003a05ec377203a0d2c19e40a990a22c62026c0a9038d003e05e85d7018a)) (q (ReplayFast.packedGroup 6 0x334029885f00a202a2029c0530012007c00285d906960a2c06782e903fe084c25c807f0d6e1aec34086751c4a0e9c11a407f8a522f2c119405182f20334038801905f23dac43e8595051e1144028407185f2002400f807100fe06dc18081a50486267c065801701b60cf2065c009133e007c065809b114e0cfa065c015019a00244cf85d900a210a4054c4070965014619c800500a2181429f816f0b9e1ba433f80839c4a0b62028c005053a0ce400485d9003e0d2c0ff84b900a20a0c36586e904923db40b74051803e0d2c0ff84b9000a0a7419c80090bb20ba4109820700a214a481486b7026a3ddc06a405180e607fa00cc3150032007c00b86211d3500662cd83b705d10016004805102f605f40de8019000a06440714019801201440bd8083037e0062041c2e705ca08642cd865101be02ba028c00900be08f406f808301960142041c23d00be00660048019055e037c336810102dd006611680098106007c1a580a903fe006405e816f0bb600241738ff305ca084c10c859b0b2a166408380af06f2413c23d8abf1e260c7435c81810ff61bb42d68f5282030be40ff80bd05d2166c2ca85990516041c0578379209e09347648e7b04c613d418e40a9803202f410e82e70012176a00cc0a90346006410e82e70012092200cc083015205bc00f834b03fe071c004801902020dec1104101840e0b9c1098ff309723c4c0c0810103c1071e12481a38ade176a07fc295040d02a62ed813d01520884004816f003e0d2c12781a303fe12e40e386910d261ae45e5821305c6081c00c828b05b203fc0c041a388fe00245a585331bf23c1418e83790a7e068c83f8f30838f0dec7988c751b5609ec0218a70820704dc0e380a4810702a42ed401f8106040c77681ff02c2007a039c2490a8605ba00fc221049205bc039904d003e006a13bc31d0562088425d816f123a00bc00d809b03c1093617482e703520a02041c1031dda07fc05e824d08f6176c06580df095e05ec02f80830432013417482e7002e166c2ca875b04c6041c1bc828d063a2afc0b7406b86f600bc0358abe84bf104c16c424d817a08f61178005015e0c7c00b422f817a045a054c5d5001224b405480650a9e08bc22589af051e18c4279862d133d08be032854f02c225841d8807f02920fd40be899f0f0e1fba054c5d5001224b4054422d80ca02f40be899f037a12bc05f80ae809f08b41178137009e089a11cc0a3035508ce10f8543026d029e0538cdf02ea2e0a053c00f02ee2e0203bc1c1014e12f42da832d066640dc03b821b912a3d0a03bc5b5097a0d741df808100ed080627b88c483d703340e9c003086d04566778c9b022a2f1a07cc0f9023e23220e4c0fb022d071e20983a2807b0d9401e41bb86ca07aa007c367001d066e1b4800e82ef0db4007417586d6003a01ac035001d056628a800e82a30f94007414f8a36003a09cc45d093d04a622e849a824711741cc40af88e602ba08bc475015d041e23b80ae81f70e3405740df891202ba065c48b015d030e0ac80ae817b054405740b3884e02ba051c41f015d02762118200811b01f440e4087827207e2042c5bb168501e6092871880ef05dc0fb4069889e183a031c92f203501261bf8584808b0f6c6f340399d9a1a7434d867f0b9900be25d85a90ada0dec20986b721de418473d401f8a0616c418e40198bb20112009cd571966117c6ad400d83a6003a004c009001a1764054400d8012003402480870b1d00362ec80190e9e0c7400683010026457413c86671f8e02144568559098e14ec46c8391057a348a009c013001a033c641828b05a2078a006c01310be446c00f80690e2221cc006401f80722e42009c0c3050d002600482870e220064004874f063a00bc1dc834b096e08e413b80130bb20be402680df10f222247cc8ddb1052007a004c019005e08e411e805304ee09e400981ff0012018c057807706023b1409e82d904420dec083407791123e6441483110ead018e03188891f320b740d488f680130064017823904ee09e42ec800900c62224178859b05ba26bc23c4063849a0a1c33b839280130a1c15f80af0bb20af400c82f90012004c0ff834b0972007c174813d08c61a54377802f047209dc4448495215a01342be86f7054e0aac125838105ed007e141828b003e05ba030c3dd001d00be00980190bb20be401783b502de1d3c18e834b096e07542d484cd050e1a9c3888dc305221742026c28f127900be00481e2803f02bc15e829d0672179a009c063003217640098287133e3f4c30f85810145006600c823305be004c017401980260b7c00f8019050e087400485d9008a0cfa017c17b050d007e4cf828680330a1c10e81ff00120d2c16f825f0426176417c81e3047e017c00c8301049a01842c1853f0c56156c87a8ae7063a1ae412780af0dda43b417b40199c860b343c880728027066c0098f990336004c13b827905fa020c2fd82f90bb20134081834b003201140b7824f00e6078408b851509fa00bc00780770639006614580ca80270bf400c82d50032004c11d82df1f2a0a1a009c01f05fe176400c82a905560a1c009819b00be197c0678065039201140978079067e0e2c02b407980c20cfa00fc2cd0031004e0cd85d90026040c0e3809d22ba0022009c5d90032066c03c80ab0392071c095812502c2) (ReplayFast.packedGroup 6 0x20f408c8113026e17e4057413781462612089c4a108fe010c0894119a26a3bac112411398b6325c088811319d2218c5e140ef800e058c17c80b7020a12846c2810f05920c0c42f82d701de11fc0218c97198620f40a040ef800e0b2418184a104863dac2cd80af000e217c17881a90c7a16dc0518457063221f205bc0070232361409b87e905920c0c16b812b0c760be40668105107a04ec64a8ce7030a02dc66080bb017a039205bc0ef016e051209bcd850232043c1658299020a0be441e80e702c618ec0668c9503c2241c0ab8cc10d9a062a08cc0cd020a04ec09b814d02ae043c073829902c6033408284a11b2a33040af81ad226a12a434f861d023202dc0c586230c2a179421c848119ae36c20afc10f19ce039c0b18e070f9602c405c8bc10c7e32520abc10f01ce041425082b901961dca0a6c137021e0b2c6c2413b920e078209bc007019a04146c287e90592048409b8d9503c23254483896d0536349412e813b0cc20b8a09dc0bd05cd04e632d80bc826f001c6c282c9026b44bc6ca41239b0a080c107820d17363b4c3b6410982223162082c0731311040e0578107079e2bc2080c007029e05642ea8b5a81ff04f473880bc81fb079c0eb838f04b5032620180c919cd018e00385d70002006c05480fd131226440a884c90f72018c4c740fd800e175419980fb9322224c287898a81c311ec23f8008806f0384007803681c32eec5db845f16e9037e07c89e1029e227a01bc03716ed036e05e82e481b308745c88df9095a0b9c2be81fc81ab0564556807780ee001a067c13b000d032e0b881c48153175400340a58ac6180c76f409b880636c4030c06102a2299a041c007066604ea03fc12d03b101ee078800c80e7175c00340718e3e44e2033c0030355017e03e8e3680bb16ac7be8f7a80a712940e886ce80a300a40028313020d013e07d81c9020e165c130404588f602ba003c007050d010e0d48128805302cc3a38f44803307142b54005800a041a004c0bd015d000600482870012010c177800100133d0c004801901c1007e0ce81288033175c48280d9082e389c00c85b70012007c0149079201203f40f18229008a18bc31e4045909216dc77f846b002e0ca44234029803e0d64440401f882e389c00f85b700520ca44e68ed70c2500de5de845f178500a600f80190b6e0c5c309401f882e00a4084800901c1006600f80190841007e00c85b7001212f43ef821a80331a2c7a14009806e00247a185bf082e221403380db0dca10b414583c08013175c01b82ef006e0004169400780020bf2002d0e1015d000614480090bb200040a4814d000a001c0ff801905fe033c8ae8de104fe18144198be680331b7c302400780020024002800705f202f40a4813d003e0d2c00c8f991fa6013c022809b067208841bd816f0a863db435a9114808b12e4022404f8012176412440198a42000400282dd0012001c05e81490bb20bfc00c809b0b7e014c028805d0826013a029c5d900ca3f4c37088cf13320e72028c0090032026c00f834b0972000405e813d008b040c2a1822106f643bc16c40198036001417c8001017a04f4857816e800b0024002809b000202f40298009000a026c00080bd027a176400f834b008a0b8c141828b06721d8c02881ff03c60062028c4b90d561a446e48220808b002404d8001017a04f42ec801f0696084c10e81ff09721d8c03f86bb0d721a543768dc9044e04dc404821e800b000405e80051e3e0b8c0ff8219008a013e00f834b0972000405e8149027a00242ec82d900e6149c877822106f20fb48a4404588260782002c001017a097c004800105c202f409e85d9000a1a4402281ff02ae0de478881e0808b1b0c3488dc904423f4c134824900e6119c0228578800b007c103828b0696013c0ff84b90009013e3258009003e081c1418001029217641a5801903aa0a5c06682d90492034c27b8343063a06f45e48374803307f45c8400582de24dc0c040018012176400f834b000a00041738ff305ca084c10e8283051e07fc25c801900fe1adc340805f01360144027817880bf0ce43558053882a006a028c1b7037a041414184af08820a7419c86aa809f0334041401987a2267a000c00900320004257899e8003002400c801f06960abc0ff84b90bb211ec002804f081e166c174821300fe188435d80010d2a0c34110404f8012006400f834b055e07fc25c85d9035211ec17c8005009e0054026805310fa081c109867900fe0d0c35b86b90d021bb40288587082617440524051885e0002027c0090bb2007c00c82af03521d6c23d82f9000a0d2c00b804f1ed6217c18485950b3204e413181b304ee07fa027c1ff05161c4c174831d0562084c87d84f702bd006600f807100a21d8c029804f003207fa027c21d0c0a099c7624019801200640288e27003e1d8c02984290686026c03882f9000a148402f828b00f6217c027812306f6360202fcf6b0e26094a029c4290e1d014600280090bb2007c1a5805100ca267c258817d037a0e0c1d880cd01c60de43ab804d1e7e084c0ff8f130d6e1a0471282c080a3002400f80050bb20d2c028828b05d23cfc10981ff097201fc35b86a30d023e8c07f8e2503c101460048051037e01c42ec801f1ed6217c18485950b3217fc131833d062213d43a54051801217640bd817900be))) (q (q (ReplayFast.packedGroup 6 0xec13f8d8d0022015456180231b16067c02f827f0076363400880550e6a2ad42a58abb0d4a0aec828821d017a0932008c19f00be1cd48788f970f42063c0d3804f0faa07ec0088a0104e1008e0118a85153e120455c4023804600f40528d8d09ae07e468c40a5804600f407c866b014a195201dc05f1ed1007e01d845708b2007c051409fa2363bc203bc9d721e2102c1e281aa808336c45e2819b1b49007623e906e803301cc00c8c591b0a02a4025801d0082015c0908077017202dc03d80790622027a05cc01d003202a40ac814f155902de05b884b08ad02de18886e7056e225204fc33b010a01ea03bcd85000201ec0a780d48083361405480f10082000403d814f02b201dc04a88208083361402580a901e2025407c814f02b2010441084bd0a49025601a8bc08083053c55a401d9b0a012c62c801901e20074165804107062f040ba8d9f01c602fc19d8715017244fc68382b7222d01066c2800100f602a402088c8803b02a446480191b0a316400e800100f6010609880771185007646681e118b23614090804b1182241c219867f0d3a12945a4847b012a006a00cc0191782010462c801d1b0901060208c59013e01cc6c28e7d00020dc40cf8d9f1b6210f400d404198b2027c0008041192902d60008624813f00645e040079f76001a048c0ed000d0216132800680f340dc00340638c26001a02ccded000d015e16480068097171c003403d8b72001a01dc5b7000d00ce2da800680471724003401d825a1f2a00cc00718b200cc00e8019004600ec02b803d03c6175419980ed133203941bb901d099e3bbc025403d846e00f408781e3000e17541998058807b08dc054803d0666185c02cc0070bae261c3b940578246082467a403d81520ddc188803d06aa10043e9403d8852001c1bb83110bae015c20089870b4900ee00c80a904f9008e00c801d18b2008c00385b90bae3614164803306ee175405f83111342266413e8987016e1c542ce803b01c602e405d82c702f6027c737403b800221ec87240239b0a0b2c0198c5906ee0c444408007003200cc1bb83110baa266462c803b03c2008c03986251b2a232413e88cd0e761d5c00d85ab082210c433e86810d1a0b8c3a98231043a402c07f8c3d11860304486403b800e3e642ea89a0804731646c28121003a1a2400385d5119203b410088c2803300646b4401d803235a400e810f1b0a0b2c00e810f006631646c282a31f8e02fc0798376803b006462c801d1f8e001c62c8019003a39a46c285d5000e0b2415382a3000e095c44b827d0b7202fc370801703ca341c0f180f70ab90076019801d03f2030c003401d800e361416487d7041e021467f40198032081402c8023119a009c1028091003a00ec2fb864705e601e2011c05918b2008c0038d85059216e468488df03c5008e0038059003208140488d85119a0b2c087803d0be21bd46c28c59004e0b2c0958121021e08141228091004632546738bd5030a18dc1cf85ad1c82151c324405980b234240488019040a316402c80b5007a17dc32387d701ba0ccc10288cd1186018c0ee8078816b36140878d090dc60814048801d048e073200cc0b50666078c07380b504d2006205bc0071b0a0b245c481c519cd00660038001006631646c28377064a10d405b85b9059217542eb88c90fc6167407484e310f60062074cedf05d502de62c83251b0a220416540b5816a02dc073c20b1a1102de692800718b2361407486c5192207e42dc82c90dc202dc07340e9800e316401980c38b6a0ddc18884e1112902de3c49136816b001c62c8211006602140f185d501da23242b98d290e8e3bbc1bb4085800e078c2678327010a16d489f8746810b001c0fc83850b7244fa03cc091048a09ca036c4471711009e0828027000e1754250801b132212043dc8db10a7e017c0cf827f05d5009e003802700da175407680fa80db001c6c282c90fd2224c01a80471781010e14582e5027a17d405e4027804e010c0368085000e44bc05a80ed112601e44c584fd131902d600385d51322053c449409581461152042c10503c2384c00d40798d120d540b4819480db009c6ca4043804e36140218125033224c409a40438086009c05b810503c201b46ca912f129a0572036c47b08fe057489790d4808702dc08288391b0a12848758ce702da3162013c0b7020a361402182a9034a15947cc8263004e2cd409387dd1125009e6c282a9223601e418182d70aca099c131824110be06943688f9901d20be4013808500da11ec7b5828303da25b2042c10d05d101b605180ae804f128423f8129198633a462d8d6b1a4e350c6da8183012a059475080b5004e073c10b8e530a9a01b2021c105016e021402181e1000e04f417c8d8501860b2418180bd0cb625b2061c4a10fd2030c89a8d31022602f2061c7e919ce042464a4043810a0be405b81050942260c41e80430fd2071409b88388087001c2508d850592446c6d989850266001c0d08d8505920c0c42f815b0b6e193c18d84550086030c708408585f202dc08280ef023220f400384a11b0a0b2488d8db3000e361416483031126006c41c893b026609bc2ea89910a062634397808510f9046607780b7020a12840e28118826f06bc0688c3882331fa411284a103e63aa461c8ca502ce1362077c2f9016e041425080ef0fd2) (ReplayFast.packedGroup 6 0x7e0258097003e025402380a900f6264417a842910c9025e03d80a900022a2204ac07b01522b0c04a809b000602a403d88c90906025a04ac07b053202a404a40038006019e0c8874900cd026e054807b1192020c025807300021cd40e981e3098a0d5c1068c72803f012c0399135003d01ee058807b00e602a405588b91182224c24083e105ea02cc4158429013502ae28780aa816701cc05480011f2e1cd40f58018816302ac28788cc8157020c0008a83156201cc54e8a6307c2052c41e90a1053e10745554083809601cc0008333008e020c0e0800c803f01cc05480010016335c20481c5016a007c012837700390286000832f06520d7204ec00106660cb4042408d843a02746fc406980d21514046406980d2047a04aca030096200a034c545012a02a44c8806906660282034c0731546134c0f080690122028627e8aac80d3012c40180d3007a223c17682f900d228aa04fc68d0085025604a85450152280a04ac0950a8a02a44c8409d86b6423a04ac0950a8a13f4046409585e6152c2a2853f09a602540548abb12ae03ac4ef409585322ab45558951053e37e4791821d012a217c2cc85ef211d02562568df91e4608747cc859910e9023605488c881130a64043c10f018501ee000801a802301ec008407f80fe0042040c1550021015e76b80108097015c0084041854e004201fc04b002100de1548010803b01cc00e8040804b3aa436c81968027150c5be400f806e02dc0ba8da0801702a4039800b001e004c36084dd115e02040438569004a00fa043d15d043a387c32f403f802201cc01f800f001602a401d80130d8204bc1528552804b00cc01240818026406a012c4bd1b81004e008800b006602a401f812b024a004c4cc8de1011a12f4012817303c60d1a009c011007e049409590d1001604bc0078073012a05cc0328089007609747218087037201e402882e7209e07d47578eab0102410466b8925013a004c5da8211226d027639d82fb08fa025e5e282111ad90226008803f0256002c01980a9024a02540b9802500ca06d4868812f001e01cc04484ed09e218cc82783d50bfe0b9c31e81170812027400089250cc6027c39d81ef012d027e1359136813b00cc054802509e218cc1738d2b209e045c0398017066e0274492809f01420a9439d40a1802609ac2bb88c8813f44dc04bc26b0f9a11f417d4095802200fc0da8033024a04ac868800b0152003c11d825d011218cc25e903d0015022601984c3113900fe008800f059500c60b081e30afd003e008800b00e602a402b8987038a01f4008803100e6015c0e2800f00aa44d436480a9130e06b45648097002200cc039805700aa0ddc1a7904102c602a426984cb187a12f44068747106a02c47118f39016644fc865817d21ba24541218e771d8622cc492881305d626740dd8a890d6202244ac40318022003c019807300ae44d40e280a9130e002c03e8031187a00fc36380a11dcd00c6008800b00ae01cc0548987038a01f419f800f802201cc02b9135038a02a44c3800b001e00c403ec16104a900c660b800101c5003e008803300e6015c0e28c1700f9002e01980730152002c02d81c5182e003c018807d8fc622d405f859c8063003c072800a803f074c0658190801f0044054800b00b60b2a005c9e900e600c4005800f00fa16cc111809f226a071444c86e5002206b404a82e50b3608ac070801f19ae36a400d4095827a243c05e407d80e62712005c073138a00440548073025e00c4005904106ee0d0404a835319ae01f204ac38f0b3e16ac240886d03c101f6054827d00fa02a463380fc80fb006c2408d6c801702a403980ab001601f44578493012a1b9200fc355003d025646d8522801700c4007800b06a60c3a005c0a9006607d40054031801e01cc054803120da1ab41e583c703ea13ba018c0a9002209f43f58095006201cc07388c902ee08340ef8b8e81cf05444a7403184fa02545e082110785003e00880730152015c13e81c500aa00c44bc809509ca003c1e14095975205dc6b44031802201cc02b81c500aa44d401883552082007c0558ef280630044019807300ae071402a803101420ddc05586e11de21e243724031802201cc02b81c5002201cc02b8055015209f463381e7006204745c383c28063004463381e7015209f402b80310fae1f940f88d008063004402b8073017e064c1b78055015209f41e18031175a0bac05486a4801f004402b80730152261c89a8979006a02541528ba90546056400782a1177212f40c686c681cb004402b8073038a1d8c008807300ae44d400081c5182e038e45a8011007a07a436380a081a3034426c40dd87c2198a060c0c1130103565c3835703860452061c2cb0021016e039805b138901de00081d3000601dc066801880b7222c06e805b18423d4202dc0110942030c0008e2700061cd406e80571f160354730830300b606d40998dd521a9035600884a11c4e106c2cb80570a4605243c483090616318a061c0010942389c00187350d4a09f400d847d1ada09b41e140c187c2264205cc01b1efe078205bc177006d029605e800480c71ff40a8880280b3085444c403b84ba00ea005c4ef0f1a157c00540559d521f2c4b4404f8a0a13640a181e08023018c008403b9cd2423a011c0a91585004603980590152008c6c5819f00be)) (q (ReplayFast.packedGroup 6 0x2aec5338ab50b2e1304034806b0149002e000800720a21a9415d80090006232453c800d0096004c0ed8a03157616b414284b909fa0c847d18ab5019a1a9c005880b02b9004e00389908013000c02584ad06b60362003c01f0a1e007c00380090026024c84c8331029d004e0038009003e0034001804b0032298c024802b1266177c01d807f13322aac7e58012803330f40b0850314c9001e85086e511163c840034009803e00240498c3d0a06072a004c01f00320a7c61e80088033007c00c850300e62a7c61e8a9c80330f84001800d003e0074025814f0a062aa4019800b007624e400c824b003614fc3dc401d80020784709801c803f00040068553078644dc00f88c31e42058403988c71172230486180bd00a1007e10080010006224c0f084cb226e154c1e1800d009600cc0058073118204c401d89390566092c424801b0a7e13c47bf8481069e0d4c14a87571226342a00cc2b3000500462d88017000a0212006cac3119a143c55888cd001a451c561400d8006012c019800b097a01e418880171c4644fc0bc9064800b12f4019913f0016012c0488683026603d40384003801a00440018005100622cc40387f30fae0a2c045880100e61ff400c801d8062006a00cc0010a8625540f04011800616ca002c003000a1f5c28787fe800b200c001c001000a06c40014005800a224c4c8814f0a1e0072004c5030215001600081e1001201cc4c48003000a006c01e8991132a120432e85ab0a7e01a42a1898d131e130c275834110d9001600082f9021e013c8988005132225b400d8989082226542408ffb02a20964060400993220004001810f001203444c140098012224c0088001000601cc00488991312078400c801b012200b200cc87102223de2004c9950002000c0398989019a043c004801f0032416c3678027014611ec05781ab069205fc364808e80330004039801f1312043c1ed815101220154820898b09ee006423d847f02d6042a00fc0011312043c00f80c10b4a261c03e401f907a006a004c5ab003616a400c85a900e62624087847b08fe028c11c8009003e002c4c386c91a6200940fb826b113d007e000800300e626240668f8302fe0d2406e80268033000400180731312033400c81ad1f0607840608052803b02444c540199312129c34d8dc30ba614fc2a1898f131a002c4548f830191004613e810f008e0072002c00103c1000e008800300e6262400289950002224c0f0850f068a01144c54011800600140088893006a01cc000810f1312054400c811b080625e42d281f280231a9400890f9214100460438005002201cc13e8003021e26240a880191ca20076495889304da007a008c001000601cc048898903c2006c49589951eea04fc17c804312e500164c8800380e6000401f802903c2007408780810186008482882bb0516008c02182f9006e01040028e251ee6000a002c0bd00223cfc002400380020784063890721da000c3448ab480870a2c06d8e310085008e00081e1111e094417c809f0cf9008600082ed0052078400e80890046006c05c85ab09023dd42a485471c660d340c38020804700fc014805b0046017480d83ab1285017608780c30bfa0172011c10f0186008c2d1805d83c6054a011c00105da0784011913680b7000417682f5021e030c040802903c2007402d805d00be0184031802394360c841f08023053d018e145800480c3000417a81e110aa0c841f080230125017e00081e1120e05441f080910a1e298a002c0a3017a041c32c800480bb231c41588b9226e430c1f0828b014602f400c8997020d016e00082f5007e00a40f0801d00b620ac008913680b70bb402d8001007e0784014801d0022015c018c091029d004606380650062004202dc3ab00b3143c51240578a1e024a022c091003500fe35283c3085a24fc016c50f214100a64e2800103c223040148321153900a6000801d154602244fd902303c20bb4511828b02c2022c5308aa10052006c048800308060062014c0010a860584826805d017a00a4022401f806a2ea200ec001003a01cc0f08ac3154e233400f8a6b06420f84558802380320244201401f919a01642878ab0803b000404481e1140e2b0c00d88cd00e62a9c1768f7b145e19f433f828b0d1a1a742878ab120ca016407f8a6b05ca00b40148102802302f40bd400f88f611fc117400d8532030a001c06114c2031455140018006030c0a38003007e02a400080c300b6003404e8c05001e00ec13a400d801a000400888b4801f02a400180c300b600fc04e8c05007613c2006c0a90006030c0398c210805000e03980a90002012c001832f008e003c00589790019003e000801b00060cbc19a800f02022332007c8b500060cd400781e708de0074879800306521c5401f819101761bc200ec04b00060cbc02380730152000439a819f098a01dc6398062801f012c001832f008e0cd403980a90002003c02f819f1bd21d0c13f825500da029a007c01f00ce02a40398003065e0ca400f8715066a078c02580470002120c0078999015a028400e400f819a011c03980a9005608fc02b83ad05720ebc007800d0032415c07980d500c5007e02580be800701cc0548001010601ec4648097003e26844cc849d0046000c2418991155a076c0f18d0a8007000403980a9003e26844cc849d0005) (ReplayFast.packedGroup 4 0x2a40008007001a078a000c00703c60004001804b000e01cc004800b0aa60014007856303f2058400b80150e8e01d40678eab00de2312005c009000a002c07583c28017001400380030096079c10e808d0df2423a004c00b001a0022007c1df000d0036008800480130004002807300320034004800f00360bcc28181e112a62a7c0758ab305ea2184009816114ca430c028401b8036000c02589fe801f000417c800500e60064006800905e6078400d8a9f12a603ac559854305ea21843c481610626299400780388037140c00440058032002400182ed226e331c7f18503031201640b080048033002400c901b0aa6140c0e580570023000c02580790622004200cc00703be002400c91370a06042c00c800300360eac002401b803244dc004850f053d00660038003002e001c001801503c60cac002874701bd005e02580170f12035c161804d2236217c3a04013827a04e2004c6a50012132c005c1e3000d00260049051155a00040018005001a0aec7768a67156a2aec03480f90e8e002c0178a788017000404c8050800b0004025807906220cdc00280168013004c8284007800e1a94828800b0012004e0b08aac80130004005800720a21a9415d8009001a2ab461e84d100e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28253 : (runProg 6 (evenMask 217) (s28253,get4 s28253 0) p28253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h52 h64 h66 h69 h81 h84 h90 h96 h98 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s28253 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4834 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R (R Z5439 u32 32) u96 96),Z973,Z973⟩,⟨Z2075,Z6985,Z2075,Z2075⟩,Z3378⟩,⟨⟨(R u71 Z332 71),Z5039,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5618 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2407,(R Z7248 u28 28),Z2407,Z2407⟩,Z3710⟩,⟨⟨Z535,(R (R Z5164 u84 84) u127 127),Z535,Z535⟩,⟨Z1591,(R Z5752 u127 127),Z1591,Z1591⟩,⟨(R u52 Z2672 52),(R (R Z7518 u44 44) u108 108),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z4018⟩,⟨⟨Z705,(R (R (R Z5341 u32 32) u90 90) u96 96),Z705,Z705⟩,⟨Z1894,Z6786,Z1894,Z1894⟩,⟨(R u128 Z2924 128),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨Z88,Z4891,Z88,Z88⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z5513 u32 32) u96 96),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u121 Z2123 121),(R (R Z7031 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3443⟩,⟨⟨(R u71 Z364 71),(R (R Z5085 u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,(R (R Z5634 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2454,Z7298,Z2454,Z2454⟩,Z3762⟩,⟨⟨Z575,(R (R Z5186 u84 84) u127 127),Z575,Z575⟩,⟨(R u65 Z1704 65),Z5791,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,(R (R Z7614 u44 44) u108 108),Z2719,Z2719⟩,(R (R (R Z4263 u32 32) u90 90) u96 96)⟩,⟨⟨(R u71 Z745 71),(R Z5366 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1928,Z6817,Z1928,Z1928⟩,⟨(R u57 Z3019 57),Z7824,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4642⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4949 u90 90),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1129,Z5566,Z1129,Z1129⟩,⟨(R Z2212 u44 44),(R (R Z7114 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3525⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R (R Z5650 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u121 Z2541 121),(R (R Z7388 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3825⟩,⟨⟨Z620,Z5229,Z620,Z620⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨Z2826,(R (R Z7678 u44 44) u108 108),Z2826,Z2826⟩,(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z802,(R (R Z5389 u90 90) u127 127),Z802,Z802⟩,⟨(R u7 Z1993 7),(R (R Z6874 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3069 u127 127),(R Z4730 u127 127)⟩⟩,⟨⟨⟨Z288,(R (R Z4986 u32 32) u96 96),Z288,Z288⟩,⟨(R u71 Z1171 71),(R (R Z5601 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7178 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3645⟩,⟨⟨(R Z488 u66 66),(R (R Z5137 u84 84) u127 127),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1490,Z5696,Z1490,Z1490⟩,⟨Z2655,(R (R Z7470 u44 44) u108 108),Z2655,Z2655⟩,Z3868⟩,⟨⟨(R Z651 u69 69),Z5250,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1815,(R Z5868 u127 127),Z1815,Z1815⟩,⟨Z2864,(R (R Z7714 u44 44) u108 108),Z2864,Z2864⟩,(R (R Z4459 u32 32) u96 96)⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R Z5409 u90 90),(R (R (R Z913 u66 66) u81 81) u84 84),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,⟨Z2044,Z6925,Z2044,Z2044⟩,Z3323,(R (R Z4767 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4846,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 Z980 52),Z5462,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2080,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2080,Z2080⟩,Z3385⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5622 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2429,(R Z7254 u28 28),Z2429,Z2429⟩,Z3719⟩,⟨⟨Z543,(R (R Z5171 u84 84) u127 127),Z543,Z543⟩,⟨(R (R Z1604 u96 96) u127 127),Z5759,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u52 Z2676 52),(R (R Z7557 u44 44) u108 108),(R u52 Z2676 52),(R u52 Z2676 52)⟩,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1902,Z6795,Z1902,Z1902⟩,⟨(R u57 Z2945 57),(R Z7762 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4905 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R (R Z5517 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2131,(R Z7058 u28 28),Z2131,Z2131⟩,Z3470⟩,⟨⟨(R u71 Z368 71),(R Z5092 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,(R (R Z5638 u32 32) u96 96),Z1373,Z1373⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7304,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3776⟩,⟨⟨Z583,(R (R Z5192 u84 84) u127 127),Z583,Z583⟩,⟨(R u98 Z1743 98),Z5797,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7626,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4282 u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z5375 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1951 98),(R (R Z6835 u44 44) u108 108),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z3029 57),Z7831,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4659⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4969,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5588 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2230,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2230,Z2230⟩,Z3563⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1430,Z5667,Z1430,Z1430⟩,⟨(R Z2556 u81 81),Z7400,(R Z2556 u81 81),(R Z2556 u81 81)⟩,Z3833⟩,⟨⟨Z628,(R (R Z5237 u32 32) u96 96),Z628,Z628⟩,⟨Z1791,Z5841,Z1791,Z1791⟩,⟨Z2834,(R Z7688 u28 28),Z2834,Z2834⟩,(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R Z809 u96 96),(R Z5394 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u71 Z2012 71),(R Z6891 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122),Z4745⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z4990 u32 32) u96 96) u127 127),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1182,(R (R Z5606 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2332,(R Z7192 u28 28),Z2332,Z2332⟩,Z3661⟩,⟨⟨Z493,(R Z5145 u84 84),Z493,Z493⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5701 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2659,Z7480,Z2659,Z2659⟩,Z3882⟩,⟨⟨Z657,Z5300,Z657,Z657⟩,⟨Z1825,Z6725,Z1825,Z1825⟩,⟨(R Z2875 u127 127),(R (R Z7723 u44 44) u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R (R Z4467 u32 32) u96 96) u127 127)⟩,⟨⟨Z917,(R Z5413 u90 90),Z917,Z917⟩,⟨Z2055,Z6929,Z2055,Z2055⟩,Z3335,(R (R (R Z4786 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z989 52),(R Z5502 u127 127),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u57 Z2086 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3422⟩,⟨⟨(R u7 Z340 7),(R (R Z5072 u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5626 u32 32) u96 96),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2438,Z7275,Z2438,Z2438⟩,Z3737⟩,⟨⟨Z547,(R (R Z5177 u84 84) u127 127),Z547,Z547⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5769,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u52 Z2680 52),Z7583,(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1911,Z6803,Z1911,Z1911⟩,⟨(R u121 Z2955 121),(R (R Z7778 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4602⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4919 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5525,Z1103,Z1103⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R Z7064 u44 44) u108 108),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3500⟩,⟨⟨Z387,(R Z5108 u84 84),Z387,Z387⟩,⟨Z1377,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1377,Z1377⟩,⟨(R u128 Z2500 128),(R Z7343 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3794⟩,⟨⟨Z593,(R Z5202 u90 90),Z593,Z593⟩,⟨(R u98 Z1750 98),Z5809,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2758,(R (R Z7639 u44 44) u108 108),Z2758,Z2758⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z776,(R Z5379 u90 90),Z776,Z776⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z6844 u28 28) u44 44) u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3033 57),(R (R Z7843 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4978 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5592 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2236 u108 108),Z7153,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3575⟩,⟨⟨Z453,(R Z5128 u84 84),Z453,Z453⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5679 u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7440 u44 44) u108 108),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3854⟩,⟨⟨Z635,(R (R Z5241 u32 32) u96 96),Z635,Z635⟩,⟨Z1796,(R Z5852 u127 127),Z1796,Z1796⟩,⟨Z2848,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2848,Z2848⟩,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R u1 Z825 1),(R Z5399 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2019 71),Z6901,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3234 u61 61) u64 64),Z4749⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5001 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1201,(R (R Z5610 u32 32) u96 96),Z1201,Z1201⟩,⟨(R (R Z2342 u110 110) u125 125),Z7199,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3672⟩,⟨⟨Z517,(R Z5150 u84 84),Z517,Z517⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5705,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2663 u116 116),Z7490,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3895⟩,⟨⟨Z679,(R Z5325 u90 90),Z679,Z679⟩,⟨(R u98 Z1848 98),Z6759,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u52 Z2884 52),(R Z7734 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4482⟩,⟨⟨Z943,(R (R Z5417 u90 90) u127 127),Z943,Z943⟩,⟨Z2061,Z6939,Z2061,Z2061⟩,Z3351,(R Z4797 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,(R (R Z5509 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u121 Z2115 121),Z7024,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3428⟩,⟨⟨(R u7 Z344 7),(R (R Z5080 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R (R Z5630 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2450 u127 127),(R (R Z7287 u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3757⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5182 u84 84) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),Z5784,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2684 52),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u52 Z2684 52),(R u52 Z2684 52)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z5356 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1921 u69 69),Z6809,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2962 121),(R (R Z7793 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4939 u32 32) u90 90) u96 96),Z163,Z163⟩,⟨(R (R Z1124 u94 94) u118 118),Z5540,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2189,Z7077,Z2189,Z2189⟩,Z3506⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1384,Z1384⟩,⟨(R u57 Z2512 57),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨(R Z597 u108 108),(R (R Z5207 u90 90) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R Z5816 u127 127),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7656 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z791,(R Z5383 u90 90),Z791,Z791⟩,⟨(R u7 Z1986 7),(R (R Z6865 u44 44) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121),Z4702⟩⟩,⟨⟨⟨Z270,(R (R Z4982 u32 32) u96 96),Z270,Z270⟩,⟨(R u71 Z1163 71),(R (R Z5596 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2240 u108 108),(R (R Z7163 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3613⟩,⟨⟨Z470,(R Z5133 u84 84),Z470,Z470⟩,⟨Z1461,Z5691,Z1461,Z1461⟩,⟨(R u52 Z2623 52),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3861⟩,⟨⟨Z644,(R (R Z5245 u32 32) u96 96),Z644,Z644⟩,⟨Z1805,Z5860,Z1805,Z1805⟩,⟨Z2855,(R (R Z7701 u44 44) u108 108),Z2855,Z2855⟩,(R (R Z4451 u32 32) u96 96)⟩,⟨⟨Z877,(R Z5405 u90 90),Z877,Z877⟩,⟨Z2024,(R (R Z6913 u44 44) u108 108),Z2024,Z2024⟩,(R u128 (R u126 Z3304 126) 128),(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5022,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,(R (R Z5614 u32 32) u96 96),Z1224,Z1224⟩,⟨(R Z2347 u125 125),(R (R Z7234 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3691⟩,⟨⟨Z523,(R (R Z5156 u84 84) u127 127),Z523,Z523⟩,⟨Z1553,Z5715,Z1553,Z1553⟩,⟨(R u52 Z2668 52),Z7500,(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R Z3978 u84 84)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5335 u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1871,(R (R Z6775 u44 44) u108 108),Z1871,Z1871⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7749 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4511 u127 127)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z5434 u32 32) u96 96),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2071,(R (R Z6955 u44 44) u108 108),Z2071,Z2071⟩,Z3372,(R (R Z4826 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4835 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z974 52),(R (R Z5440 u32 32) u96 96),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2077,(R (R Z6988 u44 44) u108 108),Z2077,Z2077⟩,Z3380⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5040,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1235,(R (R Z5619 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2413,(R Z7250 u28 28),Z2413,Z2413⟩,Z3712⟩,⟨⟨Z538,(R Z5165 u84 84),Z538,Z538⟩,⟨(R (R Z1601 u96 96) u127 127),Z5753,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u52 Z2673 52),(R Z7525 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z4042⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1898,Z6788,Z1898,Z1898⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7756 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z5514 u32 32) u96 96),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u121 Z2125 121),(R Z7043 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3445⟩,⟨⟨(R u71 Z365 71),(R (R Z5086 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1369,(R (R Z5635 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2463,Z7300,Z2463,Z2463⟩,Z3763⟩,⟨⟨Z577,(R Z5188 u84 84),Z577,Z577⟩,⟨(R u98 Z1739 98),Z5793,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2732,Z7615,Z2732,Z2732⟩,(R Z4266 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5370 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z6825 u44 44) u108 108),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z7826,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4950 u90 90),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u7 Z1132 7),Z5567,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2213 u44 44),(R (R Z7124 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3546⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1391,Z1391⟩,⟨(R u121 Z2544 121),Z7389,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3828⟩,⟨⟨Z621,Z5230,Z621,Z621⟩,⟨Z1773,(R Z5836 u127 127),Z1773,Z1773⟩,⟨Z2827,Z7679,Z2827,Z2827⟩,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R Z805 u96 96),(R Z5390 u90 90),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u7 Z1995 7),Z6875,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3071,(R (R Z4738 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,(R (R Z4987 u32 32) u96 96),Z289,Z289⟩,⟨(R u71 Z1172 71),(R (R Z5602 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7179,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3647⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z5138 u84 84),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5698,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2656,Z7473,Z2656,Z2656⟩,Z3875⟩,⟨⟨Z652,Z5277,Z652,Z652⟩,⟨Z1817,Z5869,Z1817,Z1817⟩,⟨(R Z2872 u127 127),Z7715,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),(R Z5410 u90 90),(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90)⟩,⟨Z2045,Z6926,Z2045,Z2045⟩,Z3326,(R Z4768 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z5478,Z982,Z982⟩,⟨Z2081,(R Z6998 u28 28),Z2081,Z2081⟩,Z3386⟩,⟨⟨(R u7 Z337 7),(R Z5066 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2431,(R (R Z7261 u44 44) u108 108),Z2431,Z2431⟩,Z3722⟩,⟨⟨Z544,(R Z5173 u84 84),Z544,Z544⟩,⟨(R Z1605 u127 127),Z5761,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u52 Z2677 52),(R (R Z7561 u44 44) u108 108),(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1903,(R Z6796 u28 28),Z1903,Z1903⟩,⟨(R u57 Z2946 57),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R Z5518 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2136,Z7059,Z2136,Z2136⟩,Z3471⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1374,(R (R Z5639 u32 32) u96 96),Z1374,Z1374⟩,⟨(R u128 Z2488 128),(R Z7310 u28 28),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3778⟩,⟨⟨Z584,(R (R (R Z5195 u32 32) u90 90) u96 96),Z584,Z584⟩,⟨(R u98 Z1744 98),Z5799,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7627 u44 44) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4290 u90 90)⟩,⟨⟨Z754,(R Z5376 u90 90),Z754,Z754⟩,⟨Z1954,(R Z6839 u28 28),Z1954,Z1954⟩,⟨(R u57 Z3030 57),Z7834,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4663⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4970,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5589 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2232,(R Z7134 u28 28),Z2232,Z2232⟩,Z3566⟩,⟨⟨Z436,(R (R (R Z5125 u32 32) u84 84) u96 96),Z436,Z436⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5669,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2560,(R (R Z7407 u44 44) u108 108),Z2560,Z2560⟩,Z3835⟩,⟨⟨Z629,(R (R Z5238 u32 32) u96 96),Z629,Z629⟩,⟨Z1792,(R Z5842 u127 127),Z1792,Z1792⟩,⟨Z2836,(R Z7690 u28 28),Z2836,Z2836⟩,(R (R Z4438 u32 32) u96 96)⟩,⟨⟨(R Z810 u96 96),(R Z5395 u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u71 Z2013 71),Z6892,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3231,Z4746⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4994,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1194,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1194,Z1194⟩,⟨Z2334,Z7193,Z2334,Z2334⟩,Z3663⟩,⟨⟨Z503,(R Z5146 u84 84),Z503,Z503⟩,⟨(R Z1499 u125 125),Z5702,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2660 u116 116),Z7482,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3883⟩,⟨⟨Z663,(R Z5302 u127 127),Z663,Z663⟩,⟨(R u52 Z1828 52),(R (R Z6727 u44 44) u108 108),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2876 u127 127),Z7724,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4471⟩,⟨⟨Z926,(R (R Z5414 u90 90) u127 127),Z926,Z926⟩,⟨Z2057,Z6931,Z2057,Z2057⟩,Z3337,(R Z4792 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4869,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5505 u127 127),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z7021,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3424⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1293 30),(R (R Z5627 u32 32) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2440,(R (R Z7279 u44 44) u108 108),Z2440,Z2440⟩,Z3738⟩,⟨⟨Z548,(R Z5178 u84 84),Z548,Z548⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5775,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u52 Z2681 52),(R (R Z7584 u44 44) u108 108),(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1914,Z6805,Z1914,Z1914⟩,⟨(R u121 Z2956 121),(R (R Z7783 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4607⟩⟩,⟨⟨⟨Z141,(R (R Z4924 u32 32) u96 96),Z141,Z141⟩,⟨Z1105,Z5530,Z1105,Z1105⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R Z7072 u28 28),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u1 Z389 1),(R Z5110 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R (R Z5643 u32 32) u96 96),Z1378,Z1378⟩,⟨(R (R Z2502 u108 108) u110 110),Z7344,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3801⟩,⟨⟨(R Z594 u108 108),(R Z5203 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u98 Z1752 98),(R Z5810 u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2761,Z7642,Z2761,Z2761⟩,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R Z779 u32 32),(R Z5380 u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1977,(R Z6845 u28 28),Z1977,Z1977⟩,⟨(R u57 Z3034 57),(R (R Z7845 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4674⟩⟩,⟨⟨⟨Z247,(R (R Z4979 u32 32) u96 96),Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5593 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2237 u108 108),(R (R Z7154 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3579⟩,⟨⟨Z456,(R Z5130 u84 84),Z456,Z456⟩,⟨(R (R Z1445 u84 84) u96 96),Z5680,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2613,Z7443,Z2613,Z2613⟩,Z3858⟩,⟨⟨Z637,(R (R Z5242 u32 32) u96 96),Z637,Z637⟩,⟨Z1797,Z5854,Z1797,Z1797⟩,⟨Z2850,(R Z7694 u28 28),Z2850,Z2850⟩,(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u1 Z827 1),(R Z5400 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2021 71),(R Z6907 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3235 u61 61) u64 64),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5015,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1203 u32 32),(R (R Z5611 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7211 u44 44) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3675⟩,⟨⟨Z519,(R Z5152 u84 84),Z519,Z519⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5706 u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2664 u116 116),(R Z7491 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z3923 u32 32) u96 96)⟩,⟨⟨Z680,(R (R (R Z5327 u32 32) u90 90) u96 96),Z680,Z680⟩,⟨Z1851,(R (R Z6760 u44 44) u108 108),Z1851,Z1851⟩,⟨(R u52 Z2885 52),(R Z7736 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4486⟩,⟨⟨Z961,(R (R Z5418 u32 32) u96 96),Z961,Z961⟩,⟨Z2062,Z6940,Z2062,Z2062⟩,Z3352,(R (R Z4800 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4882 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1053,(R (R Z5510 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u121 Z2117 121),Z7026,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3430⟩,⟨⟨(R u71 Z361 71),(R (R Z5081 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1358,Z1358⟩,⟨(R Z2451 u127 127),(R (R Z7289 u44 44) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3758⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5183 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),Z5786,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2685 52),(R Z7596 u28 28),(R u52 Z2685 52),(R u52 Z2685 52)⟩,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),(R Z5359 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1922 u69 69),Z6813,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2963 121),(R (R Z7819 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4623⟩⟩,⟨⟨⟨Z164,(R Z4943 u90 90),Z164,Z164⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5550 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2204,(R (R Z7078 u44 44) u108 108),Z2204,Z2204⟩,Z3519⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R (R Z5647 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u57 Z2518 57),(R Z7359 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3808⟩,⟨⟨(R Z598 u108 108),(R (R Z5209 u32 32) u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u98 (R Z1762 u66 66) 98),Z5817,(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7669 u44 44) u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4374⟩,⟨⟨Z795,(R Z5386 u90 90),Z795,Z795⟩,⟨(R u7 Z1987 7),Z6866,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3058 121),Z4711⟩⟩,⟨⟨⟨Z271,(R (R Z4983 u32 32) u96 96),Z271,Z271⟩,⟨(R u71 Z1165 71),(R (R (R Z5597 u32 32) u96 96) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2241,Z7164,Z2241,Z2241⟩,Z3620⟩,⟨⟨Z473,(R Z5134 u84 84),Z473,Z473⟩,⟨Z1484,(R Z5692 u127 127),Z1484,Z1484⟩,⟨Z2632,(R Z7450 u28 28),Z2632,Z2632⟩,Z3863⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5246 u32 32) u96 96) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1808,(R Z5861 u127 127),Z1808,Z1808⟩,⟨Z2857,Z7702,Z2857,Z2857⟩,(R (R Z4454 u32 32) u96 96)⟩,⟨⟨Z879,(R Z5406 u90 90),Z879,Z879⟩,⟨Z2030,Z6920,Z2030,Z2030⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R Z4759 u84 84)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5026,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5615 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2401,(R Z7238 u28 28),Z2401,Z2401⟩,Z3696⟩,⟨⟨Z525,(R Z5157 u84 84),Z525,Z525⟩,⟨Z1566,Z5723,Z1566,Z1566⟩,⟨(R u52 Z2669 52),(R (R Z7508 u44 44) u108 108),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3994⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5337 u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1879,Z6779,Z1879,Z1879⟩,⟨(R u128 Z2912 128),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u128 Z2912 128),(R u128 Z2912 128)⟩,Z4523⟩,⟨⟨(R Z968 u84 84),(R (R Z5436 u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2072,Z6965,Z2072,Z2072⟩,Z3373,(R (R Z4828 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4836 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,(R (R Z5441 u32 32) u96 96),Z976,Z976⟩,⟨Z2078,Z6991,Z2078,Z2078⟩,Z3382⟩,⟨⟨Z334,(R Z5041 u127 127),Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z5620 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2423,(R Z7251 u28 28),Z2423,Z2423⟩,Z3713⟩,⟨⟨Z540,(R Z5167 u84 84),Z540,Z540⟩,⟨(R (R Z1602 u96 96) u127 127),Z5754,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u52 Z2674 52),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z4046 u127 127)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1899,(R (R Z6789 u44 44) u108 108),Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4902 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z5515 u32 32) u96 96),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u121 Z2126 121),Z7048,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3446⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,(R (R Z5636 u32 32) u96 96),Z1370,Z1370⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7302,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3764⟩,⟨⟨Z578,(R (R Z5189 u84 84) u127 127),Z578,Z578⟩,⟨(R u98 Z1740 98),Z5794,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2735,(R (R Z7623 u44 44) u108 108),Z2735,Z2735⟩,(R Z4270 u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z5371 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6829 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),(R (R Z7827 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4953 u32 32) u96 96),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u7 Z1135 7),Z5569,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2226,(R Z7128 u28 28),Z2226,Z2226⟩,Z3547⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1392,Z1392⟩,⟨(R u121 Z2547 121),(R (R Z7392 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3829⟩,⟨⟨Z625,(R (R Z5235 u32 32) u96 96),Z625,Z625⟩,⟨Z1787,(R Z5837 u127 127),Z1787,Z1787⟩,⟨Z2830,(R (R Z7682 u44 44) u108 108),Z2830,Z2830⟩,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R Z807 u96 96),(R Z5391 u90 90),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u71 Z2007 71),(R (R Z6878 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4740⟩⟩,⟨⟨⟨Z293,(R (R Z4988 u32 32) u96 96),Z293,Z293⟩,⟨(R u71 Z1174 71),(R (R Z5603 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7184 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3649⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z5141 u84 84),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5699,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2657,(R (R Z7475 u44 44) u108 108),Z2657,Z2657⟩,Z3880⟩,⟨⟨Z653,Z5286,Z653,Z653⟩,⟨Z1818,(R Z5871 u127 127),Z1818,Z1818⟩,⟨(R Z2873 u127 127),Z7718,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4463 u32 32) u96 96)⟩,⟨⟨(R (R (R Z915 u66 66) u81 81) u90 90),(R (R Z5411 u90 90) u127 127),(R (R (R Z915 u66 66) u81 81) u90 90),(R (R (R Z915 u66 66) u81 81) u90 90)⟩,⟨Z2047,Z6927,Z2047,Z2047⟩,Z3328,(R (R Z4771 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 Z983 52),Z5479,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2082,Z7003,Z2082,Z2082⟩,Z3388⟩,⟨⟨(R u7 Z338 7),(R Z5067 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2432,Z7262,Z2432,Z2432⟩,Z3733⟩,⟨⟨Z545,(R Z5174 u84 84),Z545,Z545⟩,⟨Z1659,Z5766,Z1659,Z1659⟩,⟨(R u52 Z2678 52),(R Z7578 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z4086⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1905,Z6801,Z1905,Z1905⟩,⟨(R u57 Z2947 57),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4590⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5519 u32 32) u96 96),Z1082,Z1082⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z7061,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,Z3472⟩,⟨⟨(R u71 Z370 71),(R Z5105 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,(R (R Z5640 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2489,Z7338,Z2489,Z2489⟩,Z3780⟩,⟨⟨Z586,(R Z5196 u90 90),Z586,Z586⟩,⟨(R u98 Z1746 98),Z5800,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7629 u44 44) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4298 u90 90)⟩,⟨⟨Z758,(R Z5377 u90 90),Z758,Z758⟩,⟨(R u98 Z1957 98),(R Z6841 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3031 57),(R (R Z7837 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4976,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5590 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2233,(R (R Z7141 u44 44) u108 108),Z2233,Z2233⟩,Z3568⟩,⟨⟨Z440,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),Z440,Z440⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5672,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7434 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3837⟩,⟨⟨Z631,(R (R Z5239 u32 32) u96 96),Z631,Z631⟩,⟨Z1793,Z5848,Z1793,Z1793⟩,⟨Z2839,(R Z7691 u28 28),Z2839,Z2839⟩,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z5396 u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2016 71),Z6894,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3232 u61 61) u64 64),Z4747⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4995,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1195,(R (R Z5608 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2336,Z7197,Z2336,Z2336⟩,Z3670⟩,⟨⟨Z514,(R Z5148 u84 84),Z514,Z514⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5703,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2661 u116 116),(R (R Z7483 u44 44) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3884⟩,⟨⟨(R u30 Z664 30),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u52 Z1837 52),Z6743,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2877 u127 127),(R (R Z7727 u44 44) u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4474⟩,⟨⟨Z938,(R Z5415 u90 90),Z938,Z938⟩,⟨Z2058,(R Z6936 u28 28),Z2058,Z2058⟩,Z3339,(R Z4793 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5507 u127 127),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z7022,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3425⟩,⟨⟨(R u7 Z342 7),(R (R Z5078 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1305 30),(R (R Z5628 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2448 u127 127),(R (R Z7283 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3739⟩,⟨⟨Z551,(R Z5180 u84 84),Z551,Z551⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5777,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u52 Z2682 52),(R Z7588 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1919 u69 69),Z6807,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2957 121),(R (R Z7787 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4614⟩⟩,⟨⟨⟨Z161,Z4931,Z161,Z161⟩,⟨Z1108,(R Z5531 u127 127),Z1108,Z1108⟩,⟨(R u98 Z2171 98),Z7073,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3503⟩,⟨⟨(R u1 Z392 1),(R (R Z5114 u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R (R Z5644 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2507,(R (R Z7349 u44 44) u108 108),Z2507,Z2507⟩,Z3803⟩,⟨⟨(R Z595 u108 108),(R Z5205 u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u98 Z1755 98),Z5812,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2764,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2764,Z2764⟩,Z4334⟩,⟨⟨Z785,(R (R Z5381 u90 90) u127 127),Z785,Z785⟩,⟨(R u7 Z1981 7),(R (R Z6852 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z7847,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4679⟩⟩,⟨⟨⟨Z268,(R (R Z4980 u32 32) u96 96),Z268,Z268⟩,⟨(R u71 Z1158 71),(R (R Z5594 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2238 u108 108),Z7155,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3610⟩,⟨⟨Z459,(R Z5131 u84 84),Z459,Z459⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5685,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u52 Z2619 52),(R Z7444 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3859⟩,⟨⟨Z638,(R (R Z5243 u32 32) u96 96),Z638,Z638⟩,⟨Z1799,Z5855,Z1799,Z1799⟩,⟨Z2852,(R Z7696 u28 28),Z2852,Z2852⟩,(R (R Z4447 u32 32) u96 96)⟩,⟨⟨Z864,(R Z5401 u90 90),Z864,Z864⟩,⟨(R u71 Z2022 71),Z6910,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u128 (R u126 Z3301 126) 128),(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5016,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,(R (R Z5612 u32 32) u96 96),Z1205,Z1205⟩,⟨(R (R Z2345 u110 110) u125 125),Z7220,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3677⟩,⟨⟨Z520,(R Z5153 u84 84),Z520,Z520⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5707 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2665,Z7496,Z2665,Z2665⟩,Z3967⟩,⟨⟨Z683,(R Z5331 u90 90),Z683,Z683⟩,⟨(R u98 Z1857 98),Z6772,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2888,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2888,Z2888⟩,Z4487⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5429,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2068,Z6941,Z2068,Z2068⟩,Z3353,(R (R Z4813 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4888 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1058,(R (R Z5511 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u121 Z2119 121),(R (R Z7027 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3434⟩,⟨⟨(R u71 Z362 71),(R (R Z5082 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R (R Z5632 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2452 u127 127),Z7295,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3759⟩,⟨⟨Z573,(R Z5184 u84 84),Z573,Z573⟩,⟨(R u65 Z1701 65),(R Z5788 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2686 52),(R (R Z7601 u44 44) u108 108),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z4206⟩,⟨⟨(R u71 Z740 71),(R Z5360 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1923 u69 69),(R (R Z6814 u44 44) u108 108),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7822,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4635⟩⟩,⟨⟨⟨Z166,(R Z4946 u90 90),Z166,Z166⟩,⟨(R (R Z1127 u94 94) u118 118),Z5552,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2207,Z7100,Z2207,Z2207⟩,Z3522⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R (R Z5648 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u121 Z2535 121),(R (R Z7366 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3823⟩,⟨⟨Z599,(R (R Z5222 u32 32) u96 96),Z599,Z599⟩,⟨(R u98 (R Z1763 u66 66) 98),Z5818,(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7674 u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4386⟩,⟨⟨Z797,(R Z5387 u90 90),Z797,Z797⟩,⟨(R u7 Z1990 7),Z6869,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121),(R Z4719 u127 127)⟩⟩,⟨⟨⟨Z272,(R (R Z4984 u32 32) u96 96),Z272,Z272⟩,⟨(R u71 Z1167 71),(R (R Z5598 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R (R Z7167 u44 44) u108 108),Z2295,Z2295⟩,Z3642⟩,⟨⟨Z479,(R Z5135 u84 84),Z479,Z479⟩,⟨Z1485,Z5693,Z1485,Z1485⟩,⟨Z2651,(R (R Z7457 u44 44) u108 108),Z2651,Z2651⟩,Z3864⟩,⟨⟨(R Z647 u69 69),Z5248,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1813,Z5864,Z1813,Z1813⟩,⟨Z2858,Z7704,Z2858,Z2858⟩,(R (R Z4455 u32 32) u96 96)⟩,⟨⟨Z882,(R (R Z5407 u90 90) u127 127),Z882,Z882⟩,⟨Z2041,(R Z6922 u28 28),Z2041,Z2041⟩,Z3318,(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5029,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R (R Z5616 u32 32) u96 96) u127 127),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2402,(R (R Z7244 u44 44) u108 108),Z2402,Z2402⟩,Z3707⟩,⟨⟨Z526,(R Z5158 u84 84),Z526,Z526⟩,⟨(R Z1574 u32 32),Z5736,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u52 Z2670 52),(R Z7512 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5339 u90 90) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1885,Z6780,Z1885,Z1885⟩,⟨(R u128 Z2913 128),(R Z7753 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩,Z4527⟩,⟨⟨(R Z969 u81 81),(R (R Z5437 u32 32) u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2073,Z6976,Z2073,Z2073⟩,Z3375,(R (R Z4831 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4837 u32 32) u96 96) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 Z977 52),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2079,(R Z6992 u28 28),Z2079,Z2079⟩,Z3384⟩,⟨⟨(R u7 Z335 7),Z5054,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5621 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2428,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2428,Z2428⟩,Z3716⟩,⟨⟨Z541,(R Z5170 u84 84),Z541,Z541⟩,⟨(R (R Z1603 u96 96) u127 127),Z5756,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u52 Z2675 52),(R (R Z7548 u44 44) u108 108),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z4062⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1900,Z6793,Z1900,Z1900⟩,⟨(R u57 Z2940 57),(R Z7760 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R Z5516 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R (R Z7049 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3449⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7303 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3775⟩,⟨⟨Z580,(R Z5190 u84 84),Z580,Z580⟩,⟨(R u98 Z1741 98),Z5796,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7624,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4278 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5374 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z6830,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R (R Z7829 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4654⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z4966 u32 32) u96 96),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5587 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2228,(R Z7132 u28 28),Z2228,Z2228⟩,Z3550⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5661,Z1393,Z1393⟩,⟨(R u121 Z2550 121),Z7398,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3830⟩,⟨⟨Z626,(R (R Z5236 u32 32) u96 96),Z626,Z626⟩,⟨Z1788,Z5840,Z1788,Z1788⟩,⟨Z2833,(R (R Z7684 u44 44) u108 108),Z2833,Z2833⟩,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R Z808 u96 96),(R Z5393 u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u71 Z2010 71),(R (R Z6880 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u128 Z3104 128),Z4743⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4989 u32 32) u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u71 Z1175 71),(R (R Z5605 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7185,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3651⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z5143 u84 84),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5700,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2658,(R (R Z7479 u44 44) u108 108),Z2658,Z2658⟩,Z3881⟩,⟨⟨Z654,Z5293,Z654,Z654⟩,⟨(R u52 Z1824 52),(R Z5872 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2874,(R (R Z7719 u44 44) u108 108),Z2874,Z2874⟩,(R (R (R Z4466 u32 32) u96 96) u127 127)⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5412 u90 90),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z2053,(R (R Z6928 u44 44) u108 108),Z2053,Z2053⟩,Z3333,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 Z986 52),(R Z5498 u127 127),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2083,Z7016,Z2083,Z2083⟩,Z3390⟩,⟨⟨(R u7 Z339 7),(R Z5070 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R (R Z5625 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2434,(R (R Z7274 u44 44) u108 108),Z2434,Z2434⟩,Z3735⟩,⟨⟨Z546,(R Z5175 u84 84),Z546,Z546⟩,⟨(R u1 Z1672 1),(R Z5767 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2679 52),Z7579,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z4114⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1908,(R (R Z6802 u44 44) u108 108),Z1908,Z1908⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7767 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4595⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4918 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1088,Z1088⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7063,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3498⟩,⟨⟨Z386,(R Z5106 u84 84),Z386,Z386⟩,⟨Z1376,(R (R Z5641 u32 32) u96 96),Z1376,Z1376⟩,⟨(R u128 Z2490 128),Z7340,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3782⟩,⟨⟨Z589,(R Z5198 u90 90),Z589,Z589⟩,⟨(R u98 Z1749 98),(R Z5806 u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2757,Z7631,Z2757,Z2757⟩,(R (R Z4310 u90 90) u127 127)⟩,⟨⟨Z771,(R Z5378 u90 90),Z771,Z771⟩,⟨(R u98 Z1963 98),(R Z6843 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z3032 57),(R (R Z7839 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4977,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5591 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2234,Z7152,Z2234,Z2234⟩,Z3569⟩,⟨⟨Z452,(R Z5127 u84 84),Z452,Z452⟩,⟨(R (R Z1443 u90 90) u96 96),Z5677,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u98 Z2596 98),Z7439,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3840⟩,⟨⟨Z632,(R (R Z5240 u32 32) u96 96),Z632,Z632⟩,⟨Z1794,(R Z5851 u127 127),Z1794,Z1794⟩,⟨Z2842,(R Z7692 u28 28),Z2842,Z2842⟩,(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5397 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2018 71),(R (R Z6897 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3233 u61 61) u64 64),Z4748⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5000,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1198,(R (R Z5609 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2339,(R (R Z7198 u44 44) u108 108),Z2339,Z2339⟩,Z3671⟩,⟨⟨Z515,(R Z5149 u84 84),Z515,Z515⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5704 u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2662 u116 116),(R (R Z7485 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3885⟩,⟨⟨(R u30 Z669 30),(R Z5321 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u98 Z1845 98),(R (R Z6744 u44 44) u108 108),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2878,(R (R Z7729 u44 44) u108 108),Z2878,Z2878⟩,Z4478⟩,⟨⟨Z940,(R (R Z5416 u90 90) u127 127),Z940,Z940⟩,⟨Z2059,Z6937,Z2059,Z2059⟩,Z3341,(R Z4794 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R Z4875 u127 127),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1049,(R Z5508 u127 127),Z1049,Z1049⟩,⟨(R u121 Z2112 121),(R (R Z7023 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3427⟩,⟨⟨(R u7 Z343 7),(R (R Z5079 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5629 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2449,Z7284,Z2449,Z2449⟩,Z3756⟩,⟨⟨Z557,(R Z5181 u84 84),Z557,Z557⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5778 u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u52 Z2683 52),(R Z7590 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z5352 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1920 u69 69),(R Z6808 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u121 Z2961 121),(R (R Z7791 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨Z162,Z4932,Z162,Z162⟩,⟨Z1114,Z5535,Z1114,Z1114⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7075,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3505⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5115 u32 32) u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R (R Z5645 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u57 Z2509 57),(R Z7357 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨(R Z596 u108 108),(R Z5206 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R Z5815 u127 127),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7649 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z788,(R Z5382 u90 90),Z788,Z788⟩,⟨(R u7 Z1984 7),Z6863,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3047 121),(R Z4691 u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z4981 u32 32) u96 96),Z269,Z269⟩,⟨(R u71 Z1161 71),(R (R Z5595 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2239 u108 108),Z7157,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3611⟩,⟨⟨Z467,(R Z5132 u84 84),Z467,Z467⟩,⟨Z1447,(R Z5686 u127 127),Z1447,Z1447⟩,⟨(R u52 Z2620 52),(R Z7446 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3860⟩,⟨⟨Z641,(R (R Z5244 u32 32) u96 96),Z641,Z641⟩,⟨Z1802,(R Z5859 u127 127),Z1802,Z1802⟩,⟨Z2854,Z7699,Z2854,Z2854⟩,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨Z875,(R (R Z5402 u90 90) u127 127),Z875,Z875⟩,⟨(R u71 Z2023 71),Z6911,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u128 (R u126 Z3302 126) 128),(R (R (R Z4755 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5019,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,(R (R Z5613 u32 32) u96 96),Z1212,Z1212⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7223 u44 44) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3689⟩,⟨⟨Z522,(R Z5155 u84 84),Z522,Z522⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5711,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u52 Z2667 52),Z7498,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3974⟩,⟨⟨(R Z699 u94 94),(R Z5334 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6774,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u52 Z2897 52),(R Z7740 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4499⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z5431 u32 32) u96 96),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2069,(R (R Z6942 u44 44) u108 108),Z2069,Z2069⟩,Z3357,Z4819⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4889,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,(R (R Z5512 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u121 Z2121 121),Z7030,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3439⟩,⟨⟨(R u71 Z363 71),(R (R Z5083 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1367,(R (R Z5633 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2453 u127 127),(R Z7297 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3760⟩,⟨⟨Z574,(R Z5185 u84 84),Z574,Z574⟩,⟨(R u65 Z1703 65),Z5790,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2687 52),Z7613,(R u52 Z2687 52),(R u52 Z2687 52)⟩,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨(R u71 Z742 71),(R (R Z5362 u90 90) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1924,Z6815,Z1924,Z1924⟩,⟨Z3018,(R (R Z7823 u44 44) u108 108),Z3018,Z3018⟩,Z4639⟩⟩,⟨⟨⟨Z185,(R Z4947 u90 90),Z185,Z185⟩,⟨(R (R Z1128 u94 94) u118 118),Z5559,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2210 u44 44),(R (R Z7103 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3524⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5119 u32 32) u84 84) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R (R (R Z5649 u32 32) u96 96) u127 127),Z1389,Z1389⟩,⟨(R u121 Z2538 121),Z7367,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3824⟩,⟨⟨Z609,Z5223,Z609,Z609⟩,⟨(R u98 (R Z1764 u66 66) 98),Z5820,(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2825,Z7675,Z2825,Z2825⟩,(R Z4418 u127 127)⟩,⟨⟨Z799,(R Z5388 u90 90),Z799,Z799⟩,⟨(R u7 Z1992 7),(R (R Z6870 u44 44) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3060 121),(R Z4727 u127 127)⟩⟩,⟨⟨⟨Z287,(R (R Z4985 u32 32) u96 96),Z287,Z287⟩,⟨(R u71 Z1169 71),(R (R Z5599 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z7173,Z2310,Z2310⟩,Z3644⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z5136 u84 84),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1487,Z5695,Z1487,Z1487⟩,⟨Z2652,Z7469,Z2652,Z2652⟩,Z3866⟩,⟨⟨(R Z649 u69 69),Z5249,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1814,Z5866,Z1814,Z1814⟩,⟨Z2863,Z7713,Z2863,Z2863⟩,(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R Z5408 u90 90),(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90)⟩,⟨Z2042,Z6923,Z2042,Z2042⟩,Z3322,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5033,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5617 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2404,Z7247,Z2404,Z2404⟩,Z3708⟩,⟨⟨Z529,(R Z5163 u84 84),Z529,Z529⟩,⟨Z1590,Z5750,Z1590,Z1590⟩,⟨(R u52 Z2671 52),Z7517,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z4014⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5340 u32 32) u90 90) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1893,Z6782,Z1893,Z1893⟩,⟨Z2914,(R Z7754 u28 28),Z2914,Z2914⟩,Z4539⟩,⟨⟨Z971,(R (R Z5438 u32 32) u96 96),Z971,Z971⟩,⟨Z2074,(R (R Z6978 u44 44) u108 108),Z2074,Z2074⟩,Z3376,(R (R Z4832 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28253 ok28253)
