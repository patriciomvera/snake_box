import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s36628 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539321) (lf 7453250308979743342630) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1117010363385823256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 105565330604086) (lf 6375989319) (lf 6375989319)) (node (lf 131957436235982) (lf 5534653800828964536328) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 106507) (lf 954857688062918700) (lf 111063023091786) (lf 106507)) (node (lf 62125695672361) (lf 8855301932278463594524) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 12885639232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16711884985) (lf 7969786148149640167432) (lf 16711884985) (lf 16711884985))) (node (node (lf 14161191059) (lf 116557561544788) (lf 14161191059) (lf 14161191059)) (node (lf 12953575607) (lf 1116992771199516712) (lf 12953575607) (lf 12953575607)) (node (lf 6241869853) (lf 8412679180088710447180) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 7453232280287582666764) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 94560953106456) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687883331) (lf 864785693569187884) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789637) (lf 1026938369899003990) (lf 15369789637) (lf 15369789637)) (node (lf 3424597) (lf 855765297758978068) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 123154362793995) (lf 91264834388006) (lf 1204359)) (node (lf 11745468587) (lf 126450951569432) (lf 11745468587) (lf 11745468587)) (node (lf 62127843385361) (lf 116560447045686) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177905) (lf 7010429355525432049672) (lf 16175177905) (lf 16175177905))) (node (node (lf 112710479093893) (lf 1008906381149601846) (lf 7969903274725300846660) (lf 112710479093893)) (node (lf 1080961229026328720) (lf 112160655638556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348821) (lf 7896125307828606435400) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018081) (lf 882780299124572168) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108525670533) (lf 14362435670) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575601) (lf 13422362664) (lf 12953575601) (lf 12953575601)) (node (lf 53332690034767) (lf 9150611993433217990732) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424553) (lf 972878683977744396) (lf 3424553) (lf 3424553))) (node (node (lf 10671579287) (lf 1116987273641295896) (lf 10671579287) (lf 10671579287)) (node (lf 12101460473106039095364) (lf 8265060173910305767468) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1108016365720846502) (lf 15301640282) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490139) (lf 8191327227616722354196) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 126452897726488) (lf 882806693846089776) (lf 9463472261)) (node (lf 130303739125901) (lf 85769020833820) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 125356540198966) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 675614716265152520) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 918844280247222283) (lf 999917870841004112) (lf 1695889)) (node (lf 135802505339063) (lf 85769021243420) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 8412679177889687191624) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 8781623031379431981064) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 125353654567012) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161633475) (lf 14362001448) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517712) (lf 117661971955796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 6493929535256949604372) (lf 3277119) (lf 3277119))) (node (node (lf 1008911880251736208) (lf 918844280247222296) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1679437) (lf 8265105209906579554348) (lf 1679437) (lf 1679437)) (node (lf 136355549839560) (lf 136354475212896) (lf 136355549839560) (lf 136355549839560)) (node (lf 3457381) (lf 999900282413105174) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 100064618266664) (lf 882809992917844030) (lf 1237127)) (node (lf 11879702699) (lf 7527091322972686172188) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 9150503900445091135552) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 7453232278088559411208) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 13422362635) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 131951865233436) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930377) (lf 1080973869248757832) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 5682272791614206427148) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033136959498) (lf 16107233392) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747322053) (lf 16643981352) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181492323) (lf 1080980466318524500) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 8781397857995132813332) (lf 3293511) (lf 3293511))) (node (node (lf 1417349) (lf 1035940071326973976) (lf 1417349) (lf 1417349)) (node (lf 121509793800333) (lf 1026915280154820652) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177957) (lf 136355548954736) (lf 16175177957) (lf 16175177957)) (node (lf 3375473) (lf 8781623039076013375510) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 855785095410728998) (lf 155659)) (node (lf 1035927981061849222) (lf 7114276888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 8265042165009354391606) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317645164718) (lf 828739306377019400) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155211) (lf 1080958477629521964) (lf 122058139484240) (lf 1155211)) (node (lf 62125695639569) (lf 7896107269240841109532) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804653084887) (lf 123158187999296) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007725) (lf 101164197134344) (lf 1007725) (lf 1007725))) (node (node (lf 945840594210685075) (lf 14227767307) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 106115691372703) (lf 1008911876090232872) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 1026932871938129996) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 765688907164893196) (lf 3391773) (lf 3391773))) (node (node (lf 990878240020267148) (lf 131948911853592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 7527172396562072010796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 8855473100950141190230) (lf 15906676933) (lf 15906676933)) (node (lf 3359063) (lf 882786896194338836) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 100064618266648) (lf 7969903258232626429990) (lf 1335435)) (node (lf 1417261) (lf 868376) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298487312) (lf 8855401025763917086774) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958547) (lf 666607517010395144) (lf 958547) (lf 958547))) (node (node (lf 7526974222789667537028) (lf 1116992772206690358) (lf 8781623064364780814404) (lf 7526974222789667537028)) (node (lf 3691405331) (lf 8486457122796149047324) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348809) (lf 8486421118188385828936) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248821441) (lf 909801896486158344) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 737291) (lf 1237015) (lf 1237015)) (node (lf 17248559289) (lf 112157300195368) (lf 17248559289) (lf 17248559289)) (node (lf 12913153249393488019486) (lf 126457528238156) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195179) (lf 7969876222341210996748) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 1026920777309929496) (lf 14966579351) (lf 14966579351)) (node (lf 13490495625) (lf 8855355984270085161004) (lf 13490495625) (lf 13490495625)) (node (lf 16712081639) (lf 136347495776346) (lf 16712081639) (lf 16712081639)) (node (lf 3318163) (lf 7969741119849947774998) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 1105944) (lf 1071957878195994672) (lf 10000375941)) (node (lf 1062946280693907596) (lf 7527046286976412385308) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972254741) (lf 12214681654) (lf 48933972254741) (lf 48933972254741)) (node (lf 958549) (lf 6272586614173472079880) (lf 958549) (lf 958549))) (node (node (lf 1302663) (lf 963880280480464968) (lf 1302663) (lf 1302663)) (node (lf 105015642742935) (lf 8412724189696705167388) (lf 105015642742935) (lf 105015642742935)) (node (lf 103971162662587912732344344) (lf 117661166649416) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326217) (lf 6124985642184786214924) (lf 3326217) (lf 3326217))) (node (node (lf 7896026205551422750854) (lf 15301927012) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042021443) (lf 737320) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212121) (lf 1080980466318393428) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440961) (lf 7453160227091591118868) (lf 3440961) (lf 3440961))) (node (node (lf 2886000675) (lf 1008916274136809496) (lf 2886000675) (lf 2886000675)) (node (lf 59928820162629) (lf 117659287601196) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288167125515646877738) (lf 1080989262411546724) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408231) (lf 882787995034877974) (lf 3408231) (lf 3408231)))) (node (node (node (lf 40133852209157) (lf 123154362794024) (lf 999903583229689918) (lf 40133852209157)) (node (lf 11745452199) (lf 8264961085922410414108) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573217476) (lf 954868681233039424) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1693419988264583256) (lf 8781397851398063046664) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456909) (lf 1035940073541779532) (lf 11879456909) (lf 11879456909)) (node (lf 1556634) (lf 900814488306286632) (lf 1556634) (lf 1556634)) (node (lf 1117012018962530504) (lf 131954818023496) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326229) (lf 675616915288408076) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 16644104312) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 8412535047308448284716) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 131955623329876) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 8781415872393642328084) (lf 3162443) (lf 3162443))) (node (node (lf 1368103) (lf 963886874261880856) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 1035922479409578028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676909) (lf 747672313188892680) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 7231889373497756303386) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 101166210482214) (lf 548883)) (node (lf 162730472685576) (lf 123152416636952) (lf 162730472685576) (lf 162730472685576)) (node (lf 53331750412361) (lf 8412634131997808754742) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792662171728) (lf 630578719991365640) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1155085) (lf 11543830572) (lf 1071978769453793374) (lf 1155085)) (node (lf 132503030849709) (lf 8855337961075482624028) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068439) (lf 1035933474525855808) (lf 135804653068439) (lf 135804653068439)) (node (lf 892989) (lf 1071957875511640072) (lf 892989) (lf 892989))) (node (node (lf 46730922074117) (lf 1026938371845161046) (lf 46730922074117) (lf 46730922074117)) (node (lf 1581121) (lf 12885426216) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 13690945612) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 7231916387398939181068) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 918828887084204056) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 8412616112101741101100) (lf 40136939708425) (lf 40136939708425)) (node (lf 65427854647335) (lf 9150666042126304673878) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178841) (lf 972858889278636052) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597603) (lf 109960491499544) (lf 828759099868315690) (lf 1597603)) (node (lf 11068532859376786292748) (lf 774704900767809564) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107603027) (lf 12214550582) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 6124994647185017716744) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 900825483422728203) (lf 118753162035270) (lf 253969)) (node (lf 34638307680279) (lf 116558702215196) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106505241) (lf 112163608428616) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 1071931485487415304) (lf 3195139) (lf 3195139))) (node (node (lf 47830836387863) (lf 123154631311456) (lf 47830836387863) (lf 47830836387863)) (node (lf 4765294659) (lf 1008922871206674472) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340878) (lf 131955086458956) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391789) (lf 909804095912099852) (lf 3391789) (lf 3391789))) (node (node (lf 15101075615) (lf 12214255640) (lf 15101075615) (lf 15101075615)) (node (lf 58829979623499) (lf 954857685043019820) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175112393) (lf 16643981402) (lf 16175112393) (lf 16175112393)) (node (lf 3440993) (lf 792716002487304214) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 918820094950866972) (lf 7969876242132420296752) (lf 13221666949)) (node (lf 4228259887) (lf 8264916049926136627228) (lf 4228259887) (lf 4228259887)) (node (lf 102762974708232082422267924) (lf 7527172407557188288576) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147447) (lf 693629114774667272) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 1026930675263766600) (lf 1695903) (lf 1695903)) (node (lf 855785096552431766) (lf 8486529180390187106332) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441764553) (lf 8855446071655795523656) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260685) (lf 7010429357724455305228) (lf 3260685) (lf 3260685))) (node (node (lf 48929945329673) (lf 1117019160485757030) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042086981) (lf 15033172008) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821471) (lf 1008922871877861460) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 6272586620770541846548) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 1080973869248479256) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 1080958476085837868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 131956697071716) (lf 7315742797) (lf 7315742797)) (node (lf 3441003) (lf 82468741365782) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760533807327459983364) (lf 1105960) (lf 107764488208452) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 7379562406379015110684) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573102740) (lf 8265105220901695832128) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 17249018103) (lf 765686708812726280) (lf 17249018103) (lf 17249018103))) (node (node (lf 1204243) (lf 1117004866834595916) (lf 1204243) (lf 1204243)) (node (lf 4362575901) (lf 1035922479140667432) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608357357961290) (lf 8265096220299510841420) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277079) (lf 6493947545257412608012) (lf 3277079) (lf 3277079))) (node (node (lf 10478164998020038606868) (lf 864776894657298456) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377182341) (lf 100067101294636) (lf 125908377182341) (lf 125908377182341)) (node (lf 1035953273856082082) (lf 117654858448982) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457357) (lf 792714903646765076) (lf 3457357) (lf 3457357))) (node (node (lf 56628003282983) (lf 116555346771992) (lf 56628003282983) (lf 56628003282983)) (node (lf 1695823) (lf 1116987273641803820) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 792714906532446228) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473779) (lf 909828290133966874) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1138821) (lf 9060024331) (lf 882796791127900198) (lf 1138821)) (node (lf 10994466657705893576714) (lf 1035953265466703896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192781) (lf 954863182601158710) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 6124985639985762959368) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81000834017446539126980612) (lf 918834388602028086) (lf 104458973921342) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 8412634117704157593628) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108004270019068054) (lf 9150666030031676768320) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105565) (lf 7969849198544423469064) (lf 2105565) (lf 2105565))) (node (node (lf 10537312403) (lf 1080981567373705302) (lf 10537312403) (lf 10537312403)) (node (lf 175926223011888) (lf 1026930672914726952) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832738461) (lf 123158993305676) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 7969786150348663422988) (lf 3309863) (lf 3309863))) (node (node (lf 1302683) (lf 1008900880973791256) (lf 1302683) (lf 1302683)) (node (lf 48933703852101) (lf 109962706092076) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007335) (lf 1117015860944044122) (lf 15504007335) (lf 15504007335)) (node (lf 3359067) (lf 7969903248337021779988) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 117657073008664) (lf 93463857643562) (lf 4630585349)) (node (lf 11879686315) (lf 918820090991149084) (lf 11879686315) (lf 11879686315)) (node (lf 14430150867) (lf 9150593966940080570422) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 7010438362724686807048) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 12886007872) (lf 1071975465952673862) (lf 1187979)) (node (lf 65424633159703) (lf 9150548916650155622428) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 954873079279550536) (lf 53332287332377) (lf 53332287332377)) (node (lf 3449251) (lf 972852292208951304) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279848181766) (lf 15033171979) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6644359235) (lf 1117009263874179112) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926440472734) (lf 8412679184486756958292) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178801) (lf 8781623033578455236620) (lf 3178801) (lf 3178801))) (node (node (lf 15101075601) (lf 1008911876090232856) (lf 15101075601) (lf 15101075601)) (node (lf 927853687049044106) (lf 8855392013067104190508) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355549855972) (lf 126458870415456) (lf 136355549855972) (lf 136355549855972)) (node (lf 3539297) (lf 882806692101259286) (lf 3539297) (lf 3539297)))) (node (node (node (lf 188423) (lf 1035913685262712860) (lf 7969903263730184568880) (lf 188423)) (node (lf 7449468971) (lf 8855211860285916020764) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 9150485886046581620800) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 828753600028393480) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 109960491778120) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220062870) (lf 126454307012636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762043081) (lf 1026930673317609544) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211535) (lf 666609716033650700) (lf 3211535) (lf 3211535))) (node (node (lf 1261056275853246472) (lf 1106026) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 112713432342723) (lf 131948912394280) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 9150611997831264501844) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 747678906701889556) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 963882476215304216) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849541) (lf 8855446056262632734764) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194605) (lf 136354877866086) (lf 7584194605) (lf 7584194605)) (node (lf 3244399) (lf 8191264178321450680342) (lf 3244399) (lf 3244399)))) (node (node (node (lf 900799099506311300) (lf 819749699509993516) (lf 12348686406) (lf 900799099506311300)) (node (lf 26941189365801) (lf 8265006121918684200988) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106488855) (lf 117660629778496) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 7231916385199915925512) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3422740499) (lf 1008922873824018516) (lf 3422740499) (lf 3422740499)) (node (lf 35738356211759) (lf 954863182198259752) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810525) (lf 8855392030659290234956) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 7969687071156861091852) (lf 3490073) (lf 3490073))) (node (node (lf 10537361549) (lf 963856087935844376) (lf 10537361549) (lf 10537361549)) (node (lf 8412670170696942895236) (lf 7896071249239915102252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603345245797105732) (lf 8412724221582542372950) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3244369) (lf 101165002440724) (lf 3244369) (lf 3244369))) (node (node (lf 88858040197222780681601030) (lf 1008923970718318616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 136350985551916) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 101166881873968) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424633) (lf 84667764621338) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 7969759143044550311974) (lf 155653)) (node (lf 127005875298467) (lf 14362001432) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 7527172402059630149686) (lf 7449731143) (lf 7449731143)) (node (lf 131957436235950) (lf 5682227753418909384712) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 221195) (lf 963864887317676076) (lf 972888582535184458) (lf 221195)) (node (lf 62126769446957) (lf 9150449837458353291292) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511405016791359471638) (lf 8412724209487914467392) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058410315055288) (lf 8781442887394336833544) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10403111059) (lf 1080980467862077524) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 12214255656) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 963882477557563468) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 7969741114352389636108) (lf 3277083) (lf 3277083))) (node (node (lf 10537312397) (lf 105557411561496) (lf 10537312397) (lf 10537312397)) (node (lf 98530627489893313900199942) (lf 8855301941074556616748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 8855464093750886432854) (lf 15906676933) (lf 15906676933)) (node (lf 3473749) (lf 7969849205141493235732) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 9060024344) (lf 972868784883286054) (lf 1335431)) (node (lf 11611234467) (lf 1080990361923141656) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192721) (lf 963870381855916086) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248952497) (lf 7231790284410349322248) (lf 17248952497) (lf 17248952497))) (node (node (lf 112711552835717) (lf 1026920779659116598) (lf 972885277557784644) (lf 112711552835717)) (node (lf 8855301943827497320592) (lf 954848888949997596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106603593) (lf 918844281186779208) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018049) (lf 7969876220142187741192) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295474325) (lf 7114276875) (lf 14295474325) (lf 14295474325)) (node (lf 17248559295) (lf 954875276826345512) (lf 17248559295) (lf 17248559295)) (node (lf 53332690034719) (lf 125358016593996) (lf 53332690034719) (lf 53332690034719)) (node (lf 3457321) (lf 999900281742016524) (lf 3457321) (lf 3457321))) (node (node (lf 12819095707) (lf 11543085080) (lf 12819095707) (lf 12819095707)) (node (lf 12101460473106039078920) (lf 8412634126500250615852) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175128805) (lf 126450951569498) (lf 16175128805) (lf 16175128805)) (node (lf 3539291) (lf 8781623037976501747732) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 9060565016) (lf 101166881488944) (lf 10000343173)) (node (lf 11879686285) (lf 10469310492) (lf 11879686285) (lf 11879686285)) (node (lf 963886882651390098) (lf 8855473083357955145782) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16510632146) (lf 7969669054559328321544) (lf 16510632146) (lf 16510632146))) (node (node (lf 1302667) (lf 918844284475113544) (lf 1071975465952673872) (lf 1302667)) (node (lf 101717107859607) (lf 1080949679992815644) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 963880278534307912) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 8781650052977196253192) (lf 3227913) (lf 3227913))) (node (node (lf 963857191810515078) (lf 1080989263955099748) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235375299) (lf 123151745499176) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457348696) (lf 1008922871206723668) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309887) (lf 828744804740546580) (lf 3309887) (lf 3309887))) (node (node (lf 123158188507280) (lf 954873077803057176) (lf 123158188507280) (lf 123158188507280)) (node (lf 44535388921925) (lf 8412679162496524402732) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 1035953265735155812) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506533) (lf 1071957876451164182) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 109960223064104) (lf 104465953243198) (lf 1368199)) (node (lf 11879702695) (lf 7822239228152575868956) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 112163071557696) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577650871) (lf 747672310303211528) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436219409) (lf 13422911560) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 136349911810076) (lf 136352328261814) (lf 136352328261814)) (node (lf 9150593986187843240136) (lf 1117002666804592712) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3178773) (lf 828744804203675660) (lf 3178773) (lf 3178773))) (node (node (lf 10671595675) (lf 16107044875) (lf 10671595675) (lf 10671595675)) (node (lf 125907840344261) (lf 7379517379178834346028) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913024067) (lf 1117009263874359380) (lf 6913024067) (lf 6913024067)) (node (lf 3342663) (lf 6494019607249497178132) (lf 3342663) (lf 3342663))) (node (node (lf 1876141) (lf 112157300195352) (lf 1876141) (lf 1876141)) (node (lf 130305886822541) (lf 8855464070661142249516) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 666607519493423112) (lf 16175177933) (lf 16175177933)) (node (lf 3408241) (lf 8781650060673777647638) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 882806693175001126) (lf 286731)) (node (lf 1035927981531652230) (lf 136347495645208) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 9150485880549023481910) (lf 16040845519) (lf 16040845519)) (node (lf 131407076245678) (lf 7231754255613330292744) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1269899) (lf 1080958477897957420) (lf 130854232637520) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 900805693421453340) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881943) (lf 8486529200181396406336) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007709) (lf 101164197216264) (lf 1007709) (lf 1007709))) (node (node (lf 1220629) (lf 14228217940) (lf 1220629) (lf 1220629)) (node (lf 12819292335) (lf 1026926274868150312) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 112157300310092) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 7453250294686092181516) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 327704) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 7822320301741961707564) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 126458199326806) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 7969876226739257507860) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 100059182202891) (lf 972868784883367974) (lf 1597579)) (node (lf 33538393350187) (lf 1117024657037197336) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553901350691461298454544) (lf 9150548930943806783542) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007735) (lf 7969660047360073564168) (lf 1007735) (lf 1007735))) (node (node (lf 7527046280383705464964) (lf 12214919222) (lf 111056043720774) (lf 7527046280383705464964)) (node (lf 1515669) (lf 954848890023739420) (lf 1515669) (lf 1515669)) (node (lf 66526963769431) (lf 918844282260521032) (lf 66526963769431) (lf 66526963769431)) (node (lf 1157561459784024256) (lf 74772159971336) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 30238247673875) (lf 1138778) (lf 30238247673875) (lf 30238247673875)) (node (lf 17248559281) (lf 1117004865827602472) (lf 17248559281) (lf 17248559281)) (node (lf 12913148743045081579550) (lf 1080976068272013388) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244331) (lf 909804095509413900) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 1035927976698888216) (lf 14966841503) (lf 14966841503)) (node (lf 14564270217) (lf 9150503889449974857772) (lf 14564270217) (lf 14564270217)) (node (lf 16175128777) (lf 868442) (lf 16175128777) (lf 16175128777)) (node (lf 3342687) (lf 8191102048734865047574) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1155205) (lf 1138712) (lf 855780690921766960) (lf 1155205)) (node (lf 1433647) (lf 7822194192156302082076) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 9150666024534118629430) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 7231817306008113594376) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 963880280748900424) (lf 1433735) (lf 1433735)) (node (lf 135802505322663) (lf 1008892085552283676) (lf 135802505322663) (lf 135802505322663)) (node (lf 103972048137830297584074776) (lf 1008916274136957000) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178765) (lf 6272559594774731063308) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 15301640203) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 123152416636968) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321437) (lf 1117009263874228308) (lf 15101321437) (lf 15101321437)) (node (lf 3473729) (lf 675621313334919188) (lf 3473729) (lf 3473729))) (node (node (lf 3422871587) (lf 1026930672914726936) (lf 3422871587) (lf 3422871587)) (node (lf 44535388872717) (lf 1008900880974168108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1117018059967381604) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 7453367393773962166294) (lf 3457383) (lf 3457383)))) (node (node (node (lf 22541666230281) (lf 125353386082344) (lf 1071961177267748926) (lf 22541666230281)) (node (lf 12819226795) (lf 8412535038512355262492) (lf 12819226795) (lf 12819226795)) (node (lf 990910679573217428) (lf 8855392024062220468288) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 206716307161204) (lf 6494019600652427411464) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187977) (lf 112157300195335) (lf 1187977) (lf 1187977)) (node (lf 12752076954) (lf 954857684640038952) (lf 12752076954) (lf 12752076954)) (node (lf 1117015867454570696) (lf 136352864600136) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162391) (lf 7969669056758351577100) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 16643981323) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 8486322023603420708908) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 136353669906516) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 828759098391920660) (lf 3195211) (lf 3195211))) (node (node (lf 30239321546787) (lf 116554273030168) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472097464460) (lf 8855473077860397006892) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906480301) (lf 909801899371872264) (lf 15906480301) (lf 15906480301)) (node (lf 3539313) (lf 7969759136447480545306) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 972878685722574886) (lf 548899)) (node (lf 1333091880732508168) (lf 1080987063388209176) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 62128917192783) (lf 9150503894947532996662) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662171696) (lf 7969624018563054534664) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 42334217805837) (lf 11543085067) (lf 882809985267433534) (lf 42334217805837)) (node (lf 132504104607919) (lf 9150485866255372320796) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568621101266) (lf 126456722931776) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 761917) (lf 7231979435594699227144) (lf 761917) (lf 761917))) (node (node (lf 83418980732527781374738436) (lf 1035945571099918422) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1441187619047702576) (lf 918844280247222312) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 8412724216084984234060) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 792710504929165324) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 954857684640038936) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852103) (lf 900814490588217388) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400242012121219110) (lf 131955757547606) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227993) (lf 999880487445512212) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7158066364012550996100) (lf 112159246352408) (lf 7969786166841337839658) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 819740897712603164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5704933443) (lf 8412724203990356328502) (lf 5704933443) (lf 5704933443)) (node (lf 1007715) (lf 6272568599774962565128) (lf 1007715) (lf 1007715))) (node (node (lf 253963) (lf 963875882433953856) (lf 122052099571782) (lf 253963)) (node (lf 30239992635415) (lf 8265105201110486532124) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882073) (lf 7896161336625625464904) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227907) (lf 909801896888844296) (lf 3227907) (lf 3227907))) (node (node (lf 47832447000599) (lf 1080987064931844192) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033730115) (lf 1026937269984591912) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 136353133035596) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440941) (lf 7969903243938975268876) (lf 3440941) (lf 3440941))) (node (node (lf 12953297041) (lf 900825483422728216) (lf 12953297041) (lf 12953297041)) (node (lf 58829979639883) (lf 8265096202707324796972) (lf 58829979639883) (lf 58829979639883)) (node (lf 16711983305) (lf 1026943867457142880) (lf 16711983305) (lf 16711983305)) (node (lf 3473761) (lf 7969786155846221561878) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1613957) (lf 963856091224653852) (lf 96762392526896) (lf 1613957)) (node (lf 7449485359) (lf 8412490002516081475612) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 7896107289032050409536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 7969687068957837836296) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 1026930672914726923) (lf 1695919) (lf 1695919)) (node (lf 1107989974287311014) (lf 1026906484061798428) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 136903762043093) (lf 9150593976835685220424) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 1261056275853262868) (lf 15436144742) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 55531042021381) (lf 125351439925288) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101305049) (lf 9150593983432754987092) (lf 15101305049) (lf 15101305049)) (node (lf 3178821) (lf 7453178241490100633620) (lf 3178821) (lf 3178821))) (node (node (lf 1859747) (lf 1117002666804314136) (lf 1859747) (lf 1859747)) (node (lf 100344827939109294114947084) (lf 1116987273641672748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742765) (lf 136354743648356) (lf 7315742765) (lf 7315742765)) (node (lf 3457387) (lf 972859988790263830) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605864921497911300) (lf 327691) (lf 972885284000301124) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 7527136358968959959068) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 8412679173491640680512) (lf 1761367) (lf 1761367)) (node (lf 141303956299961) (lf 7969759126551875895304) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1543675923) (lf 13691314252) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 1080958476085461032) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 8412670172889455689804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293463) (lf 7231817308207136849932) (lf 3293463) (lf 3293463))) (node (node (lf 10478164998020038606860) (lf 900805692213133336) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412670172896167502018) (lf 7379562415175108132908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1080981565830021206) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7969786154746709934100) (lf 3490125) (lf 3490125))) (node (node (lf 56628540153895) (lf 1117009263874179096) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 11543593004) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929839) (lf 81371712847892) (lf 62129856929839) (lf 62129856929839)) (node (lf 3252619) (lf 972878684917268506) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 100064618266635) (lf 882796791798988838) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 125351439925272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418129) (lf 8412670160794827784246) (lf 62127843418129) (lf 62127843418129)) (node (lf 17248952559) (lf 6272559592575707807752) (lf 17248952559) (lf 17248952559))) (node (node (lf 95118293082253) (lf 954863185621057590) (lf 107757508804676) (lf 95118293082253)) (node (lf 132504104607889) (lf 8486421093999130017820) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568621101206) (lf 131954281152576) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1941725) (lf 8191210127429340741640) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670547) (lf 1117010364392734806) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691389105) (lf 109958276907048) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008927826794610844) (lf 8486529206778466173004) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326247) (lf 882806691430170636) (lf 3326247) (lf 3326247))) (node (node (lf 1302679) (lf 1026915279751708696) (lf 1302679) (lf 1302679)) (node (lf 44535120437257) (lf 7822338316140471222316) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 15033172058) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 972858889278717972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 123154362794008) (lf 972870983906541610) (lf 1409392645)) (node (lf 130304007577771) (lf 85767947091996) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 123157516910646) (lf 14295916739) (lf 14295916739)) (node (lf 111830139851395718072385586) (lf 7231799291609604079624) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187975) (lf 12885426187) (lf 1071978764487606342) (lf 1187975)) (node (lf 11437512780695877238806) (lf 117658213859356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865737) (lf 9150539933640156676168) (lf 66526426865737) (lf 66526426865737)) (node (lf 3482023) (lf 999873890375827464) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279781031942) (lf 1035953267681312868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 14227767336) (lf 13624713411) (lf 13624713411)) (node (lf 122609909481630) (lf 963886875604074580) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408183) (lf 8781650055176219508748) (lf 3408183) (lf 3408183))) (node (node (lf 105563720745104) (lf 1026926274868150296) (lf 105563720745104) (lf 105563720745104)) (node (lf 113263389532298) (lf 9150539918246993887276) (lf 113263389532298) (lf 113263389532298)) (node (lf 131956832239816) (lf 1080987063388291168) (lf 131956832239816) (lf 131956832239816)) (node (lf 3375461) (lf 101165136658454) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 1116978478555529244) (lf 972874282441506864) (lf 319495)) (node (lf 4228243495) (lf 9150359765465805717532) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 109964048269376) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130775) (lf 7010510420318724866056) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473613) (lf 1080973870792310856) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 1080949679992946716) (lf 12953526455) (lf 12953526455)) (node (lf 123709622493385) (lf 9150611991234194735176) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 868363) (lf 1269787) (lf 1269787)) (node (lf 117111478853827) (lf 868392) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 125358553464916) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 7453232284685629177876) (lf 3211591) (lf 3211591))) (node (node (lf 1417379) (lf 112156226453528) (lf 1417379) (lf 1417379)) (node (lf 130305886871749) (lf 9150593961442522431532) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 1117024657037197418) (lf 7315693645) (lf 7315693645)) (node (lf 3285391) (lf 972859988790345750) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900799099506311300) (lf 864785695783780396) (lf 118759604551750) (lf 900799099506311300)) (node (lf 35737416622121) (lf 8412580074508629049372) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 1008911876090445888) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018073) (lf 792708305905909768) (lf 17249018073) (lf 17249018073))) (node (node (lf 5570224147) (lf 1026937272333533268) (lf 5570224147) (lf 5570224147)) (node (lf 35738356211743) (lf 1008906378532012072) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321755) (lf 9150539935839179931724) (lf 6510321755) (lf 6510321755)) (node (lf 3522841) (lf 6272640659568023879692) (lf 3522841) (lf 3522841))) (node (node (lf 14832345243) (lf 85767946993688) (lf 14832345243) (lf 14832345243)) (node (lf 8412670172895966150788) (lf 8265006130714777223212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603345246266892356) (lf 1008923971389489238) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3342673) (lf 101165002522644) (lf 3342673) (lf 3342673))) (node (node (lf 88859811084653856798556166) (lf 1026938369496236056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 7379562420672666271798) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143666798638) (lf 101166881923120) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3449251) (lf 7969903251635556663322) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 828759099599880230) (lf 286725)) (node (lf 819750800901554310) (lf 123151745499160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 7822320307239519846454) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317645164718) (lf 6272523563778688778248) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 352267) (lf 94565113888775) (lf 999910180299456586) (lf 352267)) (node (lf 35737416572945) (lf 105563585773596) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610110882003) (lf 1008911876761583680) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007723) (lf 855785093397463048) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 12953575583) (lf 900825483422728232) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 117661435084876) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 8781397853597086302220) (lf 3293467) (lf 3293467))) (node (node (lf 14832345237) (lf 109955994943512) (lf 14832345237) (lf 14832345237)) (node (lf 98531217785703672605851654) (lf 9150449846254446313516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 125358687682646) (lf 1941733) (lf 1941733)) (node (lf 3490133) (lf 882786895523250196) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 2684551179) (lf 999890383050162214) (lf 1597575)) (node (lf 11745452195) (lf 15435874328) (lf 11745452195) (lf 11745452195)) (node (lf 101553310987325458780586000) (lf 8265105215404137693238) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153054011731837104) (lf 666607516339306504) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 112711552966797) (lf 1035927978913873974) (lf 999906875724660804) (lf 112711552966797)) (node (lf 1080969475564880016) (lf 8265096193911231774748) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426882133) (lf 8265060189303468556360) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248952545) (lf 8191237149027105013768) (lf 17248952545) (lf 17248952545))) (node (node (lf 14295408773) (lf 136348502523994) (lf 14295408773) (lf 14295408773)) (node (lf 12953526449) (lf 112156226453544) (lf 12953526449) (lf 12953526449)) (node (lf 53332690001951) (lf 1035940071595622476) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522857) (lf 1071957875780075532) (lf 3522857) (lf 3522857))) (node (node (lf 14966579355) (lf 954863182198259736) (lf 14966579355) (lf 14966579355)) (node (lf 14564270277) (lf 8486421102795223040044) (lf 14564270277) (lf 14564270277)) (node (lf 16711999717) (lf 15435874394) (lf 16711999717) (lf 16711999717)) (node (lf 3162463) (lf 8781650059574266019860) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1122437) (lf 131950455947288) (lf 101166881570864) (lf 1122437)) (node (lf 15906250925) (lf 6715389547731715719196) (lf 15906250925) (lf 15906250925)) (node (lf 1744981) (lf 126456051843126) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 8191029983444245594120) (lf 991349) (lf 991349))) (node (node (lf 1433739) (lf 954873081225707592) (lf 1071978764487606352) (lf 1433739)) (node (lf 135802102669479) (lf 1116978477548650524) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 8855401035659521736776) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 5534689831825006821388) (lf 3260681) (lf 3260681))) (node (node (lf 963870385950048390) (lf 1117018060974129252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1017928978064244931) (lf 7114276904) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1585320401457315920) (lf 1026937269984641108) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 7010438369321756573716) (lf 3350935) (lf 3350935))) (node (node (lf 123158188490896) (lf 963880277192015896) (lf 123158188490896) (lf 123158188490896)) (node (lf 44535388921869) (lf 963864885371519020) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609034) (lf 8855473108646722584676) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539301) (lf 855766397270605846) (lf 3539301) (lf 3539301)))) (node (node (node (lf 22541129293829) (lf 116557292929064) (lf 104465953325118) (lf 22541129293829)) (node (lf 12819243183) (lf 7896026204447548293148) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 8265096213702441074752) (lf 119311307415701) (lf 119311307415701)) (node (lf 1117028512710705334) (lf 7969741112153366380552) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 9731940489) (lf 954875280248963148) (lf 9731940489) (lf 9731940489)) (node (lf 12819194011) (lf 819749693805658152) (lf 12819194011) (lf 12819194011)) (node (lf 1008925627905638600) (lf 13422641224) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195157) (lf 7231799293808627335180) (lf 3195157) (lf 3195157))) (node (node (lf 10537361555) (lf 16107266160) (lf 10537361555) (lf 10537361555)) (node (lf 112713432342661) (lf 7527091331768779194412) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913024035) (lf 14227947604) (lf 6913024035) (lf 6913024035)) (node (lf 3408201) (lf 765693305211404308) (lf 3408201) (lf 3408201))) (node (node (lf 1876101) (lf 1080976068271767576) (lf 1876101) (lf 1876101)) (node (lf 1062970472097464516) (lf 9150611975841031946284) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177901) (lf 666607519896076296) (lf 16175177901) (lf 16175177901)) (node (lf 3441009) (lf 828753601236353050) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 101166210400294) (lf 548875)) (node (lf 26940786663433) (lf 737304) (lf 26940786663433) (lf 26940786663433)) (node (lf 130856783569098) (lf 109963377180726) (lf 130856783569098) (lf 130856783569098)) (node (lf 1974385) (lf 630578719320277000) (lf 1974385) (lf 1974385))) (node (node (lf 1400971) (lf 1116987274648551468) (lf 999917876880851032) (lf 1400971)) (node (lf 91882494649641645491191824) (lf 8265042150715703230492) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804250415255) (lf 8855464081656258527296) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007677) (lf 972878683709308936) (lf 1007677) (lf 1007677))) (node (node (lf 46730922074131) (lf 117656804606038) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819292319) (lf 1080969471201902632) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 1080976068271882316) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 765688907835981836) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 864785690750451736) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 7896107278036934131756) (lf 44535120453701) (lf 44535120453701)) (node (lf 56631493189671) (lf 1080981565830152278) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424599) (lf 909808493555925012) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 105557411430411) (lf 8191327237512327004198) (lf 1335443)) (node (lf 26941055131661) (lf 16107044888) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 117659958689846) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 8191020976244990836744) (lf 974947) (lf 974947))) (node (node (lf 7527046286980775231620) (lf 12214255627) (lf 999910174259494982) (lf 7527046286980775231620)) (node (lf 1507476) (lf 8855392004271011168284) (lf 1507476) (lf 1507476)) (node (lf 53332287348761) (lf 8855355999663247949896) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 972852292208869384) (lf 3162371) (lf 3162371))) (node (node (lf 47830433718291) (lf 1026943869403299936) (lf 47830433718291) (lf 47830433718291)) (node (lf 1153027620231119024) (lf 13690830888) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025162959) (lf 1117004865827848268) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 972854491232124940) (lf 3309867) (lf 3309867))) (node (node (lf 12953313437) (lf 1080963973643681816) (lf 12953313437) (lf 12953313437)) (node (lf 118760746287240) (lf 112161729380396) (lf 118760746287240) (lf 118760746287240)) (node (lf 16711999689) (lf 1117024657037197402) (lf 16711999689) (lf 16711999689)) (node (lf 3375457) (lf 7969759134248457289750) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 85764591550475) (lf 882802288686039088) (lf 13221601413)) (node (lf 3288719403) (lf 7895981168451274506268) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632900) (lf 131953610063926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147495) (lf 693629114103578632) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 109960223211592) (lf 1695879) (lf 1695879)) (node (lf 135802505322647) (lf 9150593952646429409308) (lf 135802505322647) (lf 135802505322647)) (node (lf 103972048137830297449857048) (lf 13422510152) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195149) (lf 6493920523659648335884) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 15301959780) (lf 48929945346069) (lf 48929945346069)) (node (lf 55530505183301) (lf 1080987063388209192) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490649) (lf 14227816532) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506497) (lf 7969669061156398088212) (lf 3506497) (lf 3506497))) (node (node (lf 6644097059) (lf 1035937872303685656) (lf 6644097059) (lf 6644097059)) (node (lf 59928820162573) (lf 1026915279752085548) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194667) (lf 15301689444) (lf 7584194667) (lf 7584194667)) (node (lf 3359083) (lf 882787995705966614) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40134926082057) (lf 126452897726504) (lf 107764488126532) (lf 40134926082057)) (node (lf 16040452267) (lf 9150404801462079504412) (lf 16040452267) (lf 16040452267)) (node (lf 972894631594852500) (lf 116561118134336) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1693419988264583256) (lf 765686708141637640) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456905) (lf 112157300195339) (lf 11879456905) (lf 11879456905)) (node (lf 1392794) (lf 963864884028997672) (lf 1392794) (lf 1392794)) (node (lf 1117015867454554312) (lf 7896161338824648720460) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211543) (lf 6125012663782550487052) (lf 3211543) (lf 3211543))) (node (node (lf 33537051025421) (lf 16644137080) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747289221) (lf 819749697295401004) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 1008923970718351446) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 792714902975676436) (lf 3375437) (lf 3375437))) (node (node (lf 56627600613411) (lf 1008922871206674456) (lf 56627600613411) (lf 56627600613411)) (node (lf 8707854107422429315212) (lf 126455380754476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994217999302828) (lf 666609718516678668) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3359091) (lf 7969786158045244817434) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 999900283486847014) (lf 77978150488493595035746308)) (node (lf 162730942472200) (lf 1117015860944044056) (lf 162730942472200) (lf 162730942472200)) (node (lf 53331750395977) (lf 112162400469046) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792527724592) (lf 8781280757807751200776) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 80999653353768227677749252) (lf 11543863340) (lf 882809985938522174) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 109961632350236) (lf 106114751766673) (lf 106114751766673)) (node (lf 999917878962176150) (lf 1116998268758081600) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 14020074998952721350716) (lf 855758700689211400) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10182981044251920580612) (lf 117656804737110) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 175926223028284) (lf 954873077803057192) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832804045) (lf 1008918473831350348) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 7453277316283856453644) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 963864884028997656) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 8855337969871575646252) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400238163494748198) (lf 136353804124246) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277145) (lf 1071938082557181972) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 116557292929048) (lf 101166478835754) (lf 872488965)) (node (lf 11068532865973856059404) (lf 864776894657396764) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5704933395) (lf 8486511180285328752694) (lf 5704933395) (lf 5704933395)) (node (lf 1007699) (lf 6493929528659879837704) (lf 1007699) (lf 1007699))) (node (node (lf 647179) (lf 1008911878707740736) (lf 130849266335814) (lf 647179)) (node (lf 34638307581975) (lf 8412679153700431380508) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 8265096218100487585864) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 7969903241739952013320) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 1117015861950873696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 116555346772008) (lf 5033746499) (lf 5033746499)) (node (lf 123160269340830) (lf 963886874530332756) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457325) (lf 8781559983183671934988) (lf 3457325) (lf 3457325))) (node (node (lf 15100780689) (lf 954868679756480536) (lf 15100780689) (lf 15100780689)) (node (lf 58829979607107) (lf 8412670155297269645356) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712081609) (lf 125359358771296) (lf 16712081609) (lf 16712081609)) (node (lf 3490145) (lf 8191147084731138834454) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 963856091493089308) (lf 972874282441424944) (lf 1105927)) (node (lf 3154468903) (lf 8486276978811053899804) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400518164) (lf 8265042170506912530496) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798647) (lf 6272640657369000624136) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842271574581133446) (lf 1035937874518523976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989974287310998) (lf 125354795368476) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 123709622509769) (lf 123158724870216) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326221) (lf 666609715362562060) (lf 3326221) (lf 3326221))) (node (node (lf 10330573011789929414664) (lf 15435874315) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926090784102505085681668) (lf 15301640232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821465) (lf 123159530176596) (lf 17248821465) (lf 17248821465)) (node (lf 3195205) (lf 6494001592850987663380) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 13422362648) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939107644646129676) (lf 11543461932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194661) (lf 15435907174) (lf 7584194661) (lf 7584194661)) (node (lf 3506539) (lf 909809593470238742) (lf 3506539) (lf 3506539)))) (node (node (node (lf 79791760605869320014209030) (lf 1138728) (lf 999906881764573252) (lf 79791760605869320014209030)) (node (lf 8781505959783715651750) (lf 7896071240443822080028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 8486466149786613104704) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130777) (lf 8781415865796572561416) (lf 16712130777) (lf 16712130777))) (node (node (lf 1812111379) (lf 13690830859) (lf 1812111379) (lf 1812111379)) (node (lf 1423172670715166748) (lf 1116987273641295912) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 104576584825608357357895706) (lf 8486457149184428113996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326231) (lf 693631313126834188) (lf 3326231) (lf 3326231))) (node (node (lf 85837127663780156267462668) (lf 918820090991050776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7822338331541218279556) (lf 7527136367765052981292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604257418382426180) (lf 1117010363385856086) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178833) (lf 8781442893991406600212) (lf 3178833) (lf 3178833))) (node (node (lf 56628540137507) (lf 14227767320) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465223) (lf 9150666019036560490540) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 81372115501076) (lf 61030076833839) (lf 61030076833839)) (node (lf 3375481) (lf 882790194058133530) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 109960223064075) (lf 7969876236634862157862) (lf 1335429)) (node (lf 10994736874783114616842) (lf 1080989262411497496) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 62128917192777) (lf 954863183674900534) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194289) (lf 6493920521460625080328) (lf 16175194289) (lf 16175194289))) (node (node (lf 112710479126669) (lf 963870384875814966) (lf 972885277557702724) (lf 112710479126669)) (node (lf 864788446912544912) (lf 918820093004709916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553951382) (lf 136352327729216) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17181802716) (lf 882780298453483528) (lf 17181802716) (lf 17181802716))) (node (node (lf 14295408787) (lf 14362402902) (lf 14295408787) (lf 14295408787)) (node (lf 12953575609) (lf 1080973869248479272) (lf 12953575609) (lf 12953575609)) (node (lf 1826911) (lf 1026932872340865100) (lf 1826911) (lf 1826911)) (node (lf 3375401) (lf 909828289194442764) (lf 3375401) (lf 3375401))) (node (node (lf 1564831) (lf 94565113888792) (lf 1564831) (lf 1564831)) (node (lf 48933166948361) (lf 7896125292435443646508) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 125351439925338) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 999880487445594132) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 123154631229464) (lf 8781623050071129653290) (lf 4630618117)) (node (lf 11611234445) (lf 1008892084880736284) (lf 11611234445) (lf 11611234445)) (node (lf 14295916691) (lf 8486529194683838267446) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 675614715594063880) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 12886040640) (lf 999910174259544138) (lf 1302673)) (node (lf 105015777091751) (lf 1008892084881145884) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 116561655005256) (lf 48933972287513) (lf 48933972287513)) (node (lf 3514795) (lf 1071931485487497224) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145171) (lf 125351439925255) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 1080981565829988392) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 8855401042256591503444) (lf 1843297) (lf 1843297)) (node (lf 3195197) (lf 6124994653782087483412) (lf 3195197) (lf 3195197))) (node (node (lf 123155906789520) (lf 1080969471201902616) (lf 123155906789520) (lf 123155906789520)) (node (lf 112163810721930) (lf 116559775957036) (lf 112163810721930) (lf 112163810721930)) (node (lf 136354878750920) (lf 15033253984) (lf 136354878750920) (lf 136354878750920)) (node (lf 3391845) (lf 101165136740374) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 10470088732) (lf 8191327243009885143088) (lf 581639)) (node (lf 7449468967) (lf 94568469331996) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785989) (lf 8265060184905422045248) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130743) (lf 7231871349203642138632) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 1117002667811340360) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 10469851164) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930389) (lf 125357748158536) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687))) (node (node (lf 10404098780955983101962) (lf 1138794) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 117111747289283) (lf 1117024657037197352) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 1035944469642133588) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 747678907372978196) (lf 3227975) (lf 3227975))) (node (node (lf 15369347235) (lf 1008918473160097816) (lf 15369347235) (lf 15369347235)) (node (lf 112713566560397) (lf 123156845821996) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 16107044970) (lf 7315693613) (lf 7315693613)) (node (lf 3309935) (lf 999881586957221910) (lf 3309935) (lf 3309935)))) (node (node (node (lf 109960357789828) (lf 900814492534374444) (lf 122058139484230) (lf 109960357789828)) (node (lf 62125695688745) (lf 8486367050803601473564) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426780905495) (lf 1026926274868363328) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018041) (lf 7453277314084833198088) (lf 17249018041) (lf 17249018041))) (node (node (lf 10134659219) (lf 1035944471588290644) (lf 10134659219) (lf 10134659219)) (node (lf 11732417495893667069982) (lf 1026920777309929512) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241869909) (lf 116561923440716) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 828753600296828940) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 1026906483658555416) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167501956) (lf 8412580083304722071596) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789637) (lf 9150593984532266614870) (lf 15369789637) (lf 15369789637)) (node (lf 3375445) (lf 972878684514615316) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120682653817520134) (lf 1035945568885194776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989323) (lf 7896071254737473241142) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143398363182) (lf 1071953476190060592) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3473785) (lf 828755801064947750) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 7969786164642314584102) (lf 548869)) (node (lf 1035923583015338118) (lf 125351037190168) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 7896107283534492270646) (lf 14966972619) (lf 14966972619)) (node (lf 131957436039342) (lf 6493884492663606050824) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 614411) (lf 94565113888779) (lf 118759604551760) (lf 614411)) (node (lf 62126769446953) (lf 7527172387765978988572) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748119) (lf 8855446067257749012544) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 882806691161735176) (lf 1007707) (lf 1007707))) (node (node (lf 14161240211) (lf 14228185172) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372719) (lf 105559156588584) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321693) (lf 1008918473160212556) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 7231889365801174908940) (lf 3375389) (lf 3375389))) (node (node (lf 14832345229) (lf 126450682626072) (lf 14832345229) (lf 14832345229)) (node (lf 98531217821735768226848774) (lf 105564659515436) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876165) (lf 1035945569153761366) (lf 1876165) (lf 1876165)) (node (lf 3539285) (lf 7453367392674450538516) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 94560952975371) (lf 1071947978161831974) (lf 1204363)) (node (lf 783720904639398026) (lf 131948912394264) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901283135817486237712) (lf 8412679167994082541622) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 7453151213295266594824) (lf 958563) (lf 958563))) (node (node (lf 6346382602072256233604) (lf 1080963975187660854) (lf 8191327254005001420868) (lf 6346382602072256233604)) (node (lf 1080969475564863632) (lf 8412670146501176623132) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48934106603545) (lf 8412634141893413404744) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248952513) (lf 8781532959386884407304) (lf 17248952513) (lf 17248952513))) (node (node (lf 954848892909928580) (lf 1106010) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197695665) (lf 1026932871938015272) (lf 141300197695665) (lf 141300197695665)) (node (lf 105784551419033653416149022) (lf 8855473095452583051340) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 7453367388276404027404) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 963870381587218456) (lf 12819095703) (lf 12819095703)) (node (lf 119310502109321) (lf 918828889097732140) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504023753) (lf 131948912394330) (lf 15504023753) (lf 15504023753)) (node (lf 3244383) (lf 828753600967917590) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221568645) (lf 136348502523928) (lf 972878686393663536) (lf 13221568645)) (node (lf 15906218125) (lf 7379472334386467536924) (lf 15906218125) (lf 15906218125)) (node (lf 51133264076869) (lf 1080963973644107830) (lf 51133264076869) (lf 51133264076869)) (node (lf 958565) (lf 8781325793804024987656) (lf 958565) (lf 958565))) (node (node (lf 1695883) (lf 954873077803057163) (lf 8781650096957661364312) (lf 1695883)) (node (lf 135802102669463) (lf 10469720092) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426767385) (lf 9150548940839411433544) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293449) (lf 5682263784414951669772) (lf 3293449) (lf 3293449))) (node (node (lf 963870386419851398) (lf 15301640199) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1613893) (lf 131948912263208) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 116555346821204) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408193) (lf 675621312663830548) (lf 3408193) (lf 3408193))) (node (node (lf 1335331) (lf 109957203165208) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 8855401020266358947884) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609002) (lf 126459138850916) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359079) (lf 7969849206241004863510) (lf 3359079) (lf 3359079)))) (node (node (node (lf 22541666164741) (lf 117656804573224) (lf 972881985465417790) (lf 22541666164741)) (node (lf 16040468655) (lf 819740900128636956) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 8412670166292385923136) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 8191102041038283653128) (lf 2039929) (lf 2039929))) (node (node (lf 1187981) (lf 963882479503720524) (lf 1187981) (lf 1187981)) (node (lf 1556650) (lf 864785690750451752) (lf 1556650) (lf 1556650)) (node (lf 1117015867454570708) (lf 9150666034429723279432) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227925) (lf 7453160222693544607756) (lf 3227925) (lf 3227925))) (node (node (lf 711654513434574986) (lf 16643981319) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377215173) (lf 8264961094718503436332) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 9150666041026793046100) (lf 15504023779) (lf 15504023779)) (node (lf 3490121) (lf 7969759133148945661972) (lf 3490121) (lf 3490121))) (node (node (lf 125355869618308) (lf 13690830872) (lf 125355869618308) (lf 125355869618308)) (node (lf 990904631520952460) (lf 125355869110316) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906676941) (lf 675614719150833672) (lf 15906676941) (lf 15906676941)) (node (lf 3457393) (lf 7969741122048971030554) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 909828290939273254) (lf 286739)) (node (lf 162730942472230) (lf 1026943867054456856) (lf 162730942472230) (lf 162730942472230)) (node (lf 62127843434573) (lf 8265060179407863906358) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 7453115184498247565320) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1663115) (lf 11543085063) (lf 1071975470918910040) (lf 1663115)) (node (lf 106114751783085) (lf 8486403079600620503068) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631447) (lf 125357211287616) (lf 122609976631447) (lf 122609976631447)) (node (lf 893021) (lf 999900281473581064) (lf 893021) (lf 893021))) (node (node (lf 46731190542357) (lf 1008923973335646294) (lf 46731190542357) (lf 46731190542357)) (node (lf 864796144030826654) (lf 1116998268757737512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 1117004865827717196) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 7969759128750899150860) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 900814488306286616) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 8265042159511796252716) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 14362165334) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 81369229738004) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 109960223064088) (lf 8781623047872106397734) (lf 1597587)) (node (lf 11068532865974057410602) (lf 16643981336) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5839167571) (lf 1026920777310224438) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 8781316786604770230280) (lf 974931) (lf 974931))) (node (node (lf 139275) (lf 12214951990) (lf 1071967769371164742) (lf 139275)) (node (lf 1499191) (lf 9150539909450900865052) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 9150503904843137646664) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 999873890375745544) (lf 3187075) (lf 3187075))) (node (node (lf 30238650343447) (lf 1035951068658057312) (lf 30238650343447) (lf 30238650343447)) (node (lf 1597507) (lf 963886874261880872) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 13691076684) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326251) (lf 1071933684510670860) (lf 3326251) (lf 3326251))) (node (node (lf 15100797085) (lf 1116992771199516696) (lf 15100797085) (lf 15100797085)) (node (lf 1663051) (lf 7896161321232462676012) (lf 1663051) (lf 1663051)) (node (lf 16712081637) (lf 16107044954) (lf 16712081637) (lf 16712081637)) (node (lf 3408225) (lf 828759098526138390) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1220741) (lf 819740903148535836) (lf 882802289357127728) (lf 1220741)) (node (lf 3288719399) (lf 774704903854850076) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632852) (lf 136351656640566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 7453178234893030866952) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 1008916276754251848) (lf 1433759) (lf 1433759)) (node (lf 135801968320663) (lf 123155772080156) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1008916274808094792) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244301) (lf 828743704692031500) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 1080990363466727526) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042054213) (lf 1117015860944044072) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321433) (lf 8412724220483030745172) (lf 15101321433) (lf 15101321433)) (node (lf 3522881) (lf 8781325800401094754324) (lf 3522881) (lf 3522881))) (node (node (lf 1368227) (lf 109958276907032) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 94565114265644) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742821) (lf 9150666049822886068324) (lf 7315742821) (lf 7315742821)) (node (lf 3391851) (lf 7969876227838769135638) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79790579942186610048679940) (lf 131950455947304) (lf 909834889216999492) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 100066027552796) (lf 12819226791) (lf 12819226791)) (node (lf 990909030104334484) (lf 963875879414054976) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 206716307144792) (lf 7453250292487068925960) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1450129) (lf 1080976069815566412) (lf 1450129) (lf 1450129)) (node (lf 4362575917) (lf 1008900880973791272) (lf 4362575917) (lf 4362575917)) (node (lf 52232909840411) (lf 954875277229064268) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 6272586616372495335436) (lf 3227927) (lf 3227927))) (node (node (lf 33537050976269) (lf 774704900767711256) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840311429) (lf 8855256905078282829868) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 1026938369496268886) (lf 15504007331) (lf 15504007331)) (node (lf 3440973) (lf 7453277320681902964756) (lf 3440973) (lf 3440973))) (node (node (lf 30239724216359) (lf 1026937269984591896) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970472097415308) (lf 1080958476085968940) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 666609718919331852) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 882806692369694746) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 9059893259) (lf 1071957877524906022) (lf 1106053)) (node (lf 1400875) (lf 15033171992) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 7896161326730020814902) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194349) (lf 5534689829625983565832) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000833945388945089052676) (lf 900819990092513334) (lf 7969876249829001691198) (lf 81000833945388945089052676)) (node (lf 132504104607917) (lf 7822338307344378200092) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571222) (lf 12885770304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105581) (lf 855758701360300040) (lf 2105581) (lf 2105581))) (node (node (lf 10182981046451145187332) (lf 117654858416139) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 175926223028272) (lf 109957203165224) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832803997) (lf 9150593979034708475980) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 792710505600253964) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 94564040146968) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 9150485875051465343020) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911075) (lf 1080987063388209242) (lf 16040911075) (lf 16040911075)) (node (lf 3342681) (lf 909808493958610964) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1409359877) (lf 117656804573208) (lf 1071957877793341482) (lf 1409359877)) (node (lf 11068532865974057410572) (lf 900805692213231644) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6107619411) (lf 1008906379203444790) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 828744803935240200) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 1035933476740448320) (lf 999917870841004102) (lf 81605370723245044590002182)) (node (lf 65425170161687) (lf 8855401011470265925660) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769429) (lf 8486457146985404858440) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 8781559980984648679432) (lf 3350935) (lf 3350935))) (node (node (lf 84023517438318590189256710) (lf 15033491552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5570617411) (lf 1080980466318344232) (lf 5570617411) (lf 5570617411)) (node (lf 123160269275294) (lf 8265105231896812109908) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522861) (lf 972854491232206860) (lf 3522861) (lf 3522861))) (node (node (lf 15101075613) (lf 105559156588568) (lf 15101075613) (lf 15101075613)) (node (lf 99739700883462732043010058) (lf 954857686116761644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664420122824) (lf 1035951066711900256) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3514795) (lf 855785094336987158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 85770967400476) (lf 999895880608301104) (lf 73735)) (node (lf 4228243499) (lf 774704904928591900) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237843) (lf 8855337980866691924032) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986667575) (lf 6494001586253917896712) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 109960223342664) (lf 1187857) (lf 1187857)) (node (lf 1107986675685179542) (lf 8855473069064303984668) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 136904298930391) (lf 8486529204579442917448) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383))) (node (node (lf 1261056275853262856) (lf 131950455947370) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 97926681079912863791333380) (lf 15435874344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942040) (lf 1026937270387376212) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227973) (lf 828753600833699860) (lf 3227973) (lf 3227973))) (node (node (lf 15235080355) (lf 954875276826345496) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114897932) (lf 1008900881645305900) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194637) (lf 131956831289446) (lf 7584194637) (lf 7584194637)) (node (lf 3162479) (lf 7969903249436533407766) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79174032212100) (lf 819749699241558060) (lf 1071964475802632260) (lf 79174032212100)) (node (lf 1450033) (lf 864776896402423836) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 8855401031261475225664) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130745) (lf 828759097586614280) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812127763) (lf 963886877550231636) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 11543085096) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 954875278302806092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3424537) (lf 7453178237092054122508) (lf 3424537) (lf 3424537))) (node (node (lf 10537361557) (lf 954848888546885656) (lf 10537361557) (lf 10537361557)) (node (lf 8412634141899923931268) (lf 7822284272944942678060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603345246266892386) (lf 14362034262) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3211601) (lf 855785094202769428) (lf 3211601) (lf 3211601))) (node (node (lf 56628540203047) (lf 117653784674328) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 131952938975276) (lf 6376005711) (lf 6376005711)) (node (lf 13503521126143666995246) (lf 792716006044074006) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3408249) (lf 7453367395972985421850) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 117656804573195) (lf 909818389160575014) (lf 1597573)) (node (lf 10994736874783047434250) (lf 15301640216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750363153) (lf 9150539923744552026166) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363505) (lf 828743704423596040) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 112711552868493) (lf 100064618561590) (lf 999906875724578884) (lf 112711552868493)) (node (lf 1080969475564880044) (lf 8855355975473992138780) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1777753) (lf 7822338331533634011208) (lf 1777753) (lf 1777753)) (node (lf 17249018097) (lf 7453367386077380771848) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537312389) (lf 14362001419) (lf 10537312389) (lf 10537312389)) (node (lf 141300197744825) (lf 1117002666804314152) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690034775) (lf 8855464088253328293964) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 101164465651724) (lf 3408169) (lf 3408169))) (node (node (lf 1826975) (lf 1080958476085461016) (lf 1826975) (lf 1826975)) (node (lf 48933703852041) (lf 918828888023990316) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1117018059967332442) (lf 16577781927) (lf 16577781927)) (node (lf 3473755) (lf 1071938082557263892) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 125353386082328) (lf 855785096081817648) (lf 4630683653)) (node (lf 15906218155) (lf 1026906483658653724) (lf 15906218155) (lf 15906218155)) (node (lf 14430134467) (lf 1026920777712959542) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 7453160220494521352200) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 918844284206678088) (lf 8781650089261079969866) (lf 1433745)) (node (lf 105015777091735) (lf 1026906483659063324) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 8265105225299742343240) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 8191327221019652587528) (lf 3178761) (lf 3178761))) (node (node (lf 118209782210711) (lf 125351439925259) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235326147) (lf 1117010363385823272) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 9150548947436481200212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309885) (lf 6272568606372032331796) (lf 3309885) (lf 3309885))) (node (node (lf 123158188507292) (lf 12885426200) (lf 123158188507292) (lf 123158188507292)) (node (lf 113263322349706) (lf 963864884297777196) (lf 113263322349706) (lf 113263322349706)) (node (lf 136355549855944) (lf 131956428636256) (lf 136355549855944) (lf 136355549855944)) (node (lf 3424613) (lf 972878684648833046) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 10469212171) (lf 8781623053369664536624) (lf 1122439)) (node (lf 7449600047) (lf 7379517370382741323804) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 8412634137495366893632) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 747672309632122888) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473609) (lf 13422878792) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184567) (lf 9150666010240467468316) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762026697) (lf 126457259802696) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293455) (lf 8781316788803793485836) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 1117024658043895920) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 16107044904) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806339) (lf 126458065109076) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 7969741118750436147220) (lf 3260743) (lf 3260743))) (node (node (lf 1876131) (lf 1026932871938015256) (lf 1876131) (lf 1876131)) (node (lf 130305886871693) (lf 8486529189186280128556) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 16643981418) (lf 7315497005) (lf 7315497005)) (node (lf 3342703) (lf 8191327228716233981974) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1138699) (lf 900814488306286603) (lf 130854232637510) (lf 1138699)) (node (lf 35737416605737) (lf 864776897476165660) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 1116998268757950528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956054201) (lf 792708306576998408) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10403094675) (lf 116555346771979) (lf 10403094675) (lf 10403094675)) (node (lf 1432179319744348190) (lf 100062672109608) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6241869901) (lf 8265105227498765598796) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 7231871351402665394188) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230805) (lf 10469212184) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687899719) (lf 8486367059599694495788) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 123159664394326) (lf 1876195) (lf 1876195)) (node (lf 3391829) (lf 999900282278887444) (lf 3391829) (lf 3391829))) (node (node (lf 88859811120685952419553286) (lf 117654858416152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 8265006136212335362102) (lf 7449731147) (lf 7449731147)) (node (lf 13503516619794991923246) (lf 5460866824533992112136) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506553) (lf 765703200816054310) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p36628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5404a86b30d9d48868cf8098a3cf099c8f3521f8c1e109a90ec59d040d486e2f88b5ea433153c24c5217810a471290ac7590d7d1ade02b80870d6e47ca3f5c7eb0ea21d3c18c521388e614ea908c5ab1999483e19281c283ff07fc05b518784aa461a906c75b0ed720143b5520b811a098406a43bb811e0eea904c06d14190a6614c80d4a40f03bc0de5205841a183c5af51a5816e469409b43bf811e0efa901c06304c60352900c39b084947f60c7808323f947fe07780d48d8f0ad436351fd81ee0ad48e251fb81820a928fcc57303cd47de01a8098a3e70fcc02b833523e547d602b91f3872a0e1236dc6db016d46b63ba8426a347039c06a46db8db61b0c03946e18dc202da359c7f30d6543c623284ec856f1b0c3bc42b1856e0ac4878519385020a0c58846d78dae02da8c5d18b03f51fbe091846e8e33202c3f7863a8de70344067859d0c151b1e02b86c70f521c640fc800f000a464a363c0570d8e1bcc8d641ffa34607fa3a0c7db0e8147c6114829ca32f005405b91970d6147be07e82ac8e5b1ea439651ed80c206a424581428eaf1fcc3ab51eb8c3a440a3b1c7450ec547a618d91e78c3a0a928cfd19f016d1b6636c80b6a33302dc8cc815ca3cb475418c51e380ae036404a807123c31b0c36751df89f610dc28f84f2a3bb147c6da517f80c645fa10cc0850431476e10787230ff94766177827f06311ae618c86b90e4145f602f804322f9475e16d82d4a37f1dec3a286d48da71cb43d486d281d302240748243237d44560229114a3ab1fe43a446b58d6a1dea8e9c2db0559474633591cf8d2a1fdc40588088e471fa439151cd817a03248d4466d8c8a10c425f84fd0cd91af635e8784a2ff098c8bf479b90161e6a3fcc7fb0ff11b7e36f80b6a397042c156477f90161dfa8c1c0e723051b9637288050d811c4607287108e4f200c39351c9808a01f28e3c1c90b1e080238ac7f30e291b0e3f986c2a383016c10691c080ef039403b51c580b202dc8d2813aa387010c03c51c1806e01ba366c8050d9943c631d869521e21fb28dfc04b014d46f63898729900a1ca28d1d1a30e2946c602d91b0a37702dc04b919f8dae200c36547118112010405346b78ec61ad605b86b70dc11abe38887190d5e1ad435f8761233d46e636d80b6a33f467c03951b7816e0e1436d875d8fe61d728dac7190f521d828d9c4070a7546c60e481faa35f060c0dd51ad80de000c09a51ab82ee0ab28d4c04300ed469e1378063057a45fa8d0d1a1016d1bbe3f986eea34b1bbc8d1c7f30db5468636e912b0269467e0038384a30702240c191828dd7200c375518580de02dc8c286be8e071f6c3815191a3221c428cec26f05ad466e40187108dff201437f475990061d628ccc6ff232f201436c5195817a0a7238bc0fd02811bc637887db0e2d464e09a806f0dd6464640186bea31f20143725121811e44828c6c6b50e311f3e40587cea3171c6405b86b50dbd462600d802d03cd461e0e481f885170a2c05b8739230b200c36b51838092029a8c0c06304de45fe0e782048fcf018c13781cf040d1aee35d87e6a2fb03ac03b517b86c245e628a8468a2ef134c34141d783ae190a336c44f0f0a19b435ec6bd0ffd45d62838542813b02741f751738c9a19a28b8c65d05ba1a0a8b7c65d0d460b7c341516da24600ca8b5c1d10096079a8b4c43909a645928b3c4390a2e4596091846aa2c7034c29c516183560c3a8afc5410efe202c3d746b98d721d22385c70b0f031fec3c047998f32205438346f98d7a1be28aec06d0962390a8adc04f03cd45663be9157902a1e628aac799102a1fd28a9c77d0f1320543c4515185360a4c06a514f805a00bc2b8514d8cae12b48a5c1330901452634a880d0d721efc2bb514784d2089a8a2c5150bce0dac1f251438cd215048a0c7f90ff61ec289fc649094610bc226513d803600bc1ba513b83a20bb289cc2e905da02340e8826b044d03b602f80ed00ed44d634c850f226901f602f83ab00f944de34c8511226b06fc0de819d065944ce35086a50b8144c605e80c10a6d44be06080d1037901e602f80eb00f144b63af912b8fb61bc2894c19f0a6d031e06380cd0065449e323857b224b1a543df87fb1019448e0e98642a243101c1df511f8d0213b288ec5e30bd62f8a88dc40b01a9446631e8641092d445e0cf8532a22b03ac889c05f00ed4446075805f074e01e23d2c8030f49443e07e8126a21b14441f741c5817603240e041bf838a02f40df510b8bd61a72884c5c10b761964321510780be03b403d510580be0ea403d510381de0c94152449b84ce182224ac49b0c7e125229ac19f037606f4354854b0d3914c629a80d10a61440621f844121f943fe34a83131012202c3a350fd83ca077c01950fb8ca2131433650f98bd643de28c869ca1eb13fc34383b10ba213c4879c6950f3243c640a8806a1df1914335857721db1fdc3dec80b0f7908be11790eb8d2a1cd43f4880ea1d317ac873c5110d39439631f81a103460b52871c68709fe0ec427b50e189f613ca86fc6450c9e12cc33650dd820e059a86dc645098219ba86cc6450ca219b286bc2f105e62e0a86aca8105de2962869c43b087a00ca868c5d316b1433e2ec82830c29433627d86870a3e10dc27850cb8506176411750c983e6083a334c6450cd1345e20b841d1a2d) (ReplayFast.packedGroup 6 0x4c2627d8542a5a3173c96853078efe1ef42ba863708994c1633182d4a60710e4236530186ce11c297fc78108994bf63f687cd0b914bee21c846aa5f34bc422752f78d4a1a7297ac70d10114bce3d78540a5e31e143ff8668a5df1e0422752ed8eaa1dda975c6a70d394ba620c85d707a54b9e1a38574a5cb048423752e38ad615a401952cb8a0e4b2a970c4b7089a0d1c1f7429985220a6295fc4fd257d4b7e8ea8314a5bb06d40d780d4a5b71fe486c52d9850608ca96bd1cf0cd14b563b8879ea5a7074411352cd810e020496652d1810e021496152cf8ff21f42966c41907a54b2e041808125930bc40b952c7a3be1e74962c7f90cd14b0e2ae85c8a5831aa434e52bf886213da95ec05b0ec21d748c691b9001607ea8d1c08923454aee02680a8a5730eec1df833b22194ade366875a9e2f038406c80df1e2d4ad61c2921500e54ace01c8391070a3cd690a80709e573cd42c78f2aa563010405452af8bd60fb2956c0c1017e181a955c1a102814aa60c982b502693ade395872f0eba1dec1c3842b0b16163c3068eb6a36b09540e491b4a54f037401e83cb0131471e3668729238d4a9602283ab00f54a8e0cd8321038542f60ce81c2a15b06ac29c50aba15a0fdc20090aaa15b42f41fa90ac9faf15c43214f998c320a8a7a4cf49029605447eb4f499e92053c7cc52a18112062294fc5170d394a763b18382a333021412b9198a53714441f252998486460a94bc32b0d390c9e193869ca52b10c42785191a32207e2949c03507360f2c0389291a3c2025a947c6230d394a360d48140a517161c1bd52898c4619ec2e0528784ce18741505285819e06ea941c5e30d394a0628a869ca4ff063c0ae527d860a035293dc5e321ed446e0d5911aa4f3134421c917aa4ef0cc41c1527588e6050a939d13706f149c62848694a4ab102c92a526f859a190a88dc273223549b68c78112a4d715fc32152698796025a933c51508d5499611691b4a4c71a041714247848e1a72930c03106ed497636b86e10d7e1d8c92e525fa246079a92ec07324b7001c1c15259826e1bac371525788f604ea8d6c6d723593ade75b925584e61822929c3f51d51494611691151c1d493e06f91c100de00d476b524d8d8601ca925c0452225488612380aaa4030cc41c24f3181b6038c79851fd8e9e1a528fbc5d50f6d47d68928574a3c7161c1bc51c7812a001410d51b5812a1b4c10d51a98d2a1d3c18a518b8a22070289bc33f067a190a89ac04b048e0f8c05550e183221b5a86bc273061d43560219112a197050c40ac66305a5204e8da838490230204910480f80b6462a0ffc05b03fd1ade1fd86b68d5f0174357480d81c24802405c25b23f9201e02e91c6900b02048f148038a3244da3fdc51722691fce1fa91f48fd302048fb407380ae01ca037c05700dd01c602b807080eb015c03a45c98d0a17222e3c6850b8d171634285c489eb1a1c27a44f18d0e13c22bcc6470af10576041815c83f3016c0fc40998102026210dc0850435057e041815e82c3020c0b0438580ba0e1204ac08101290e0e02e8382871301741c4438780ba0e1a0fec05b03f9080602d820083f7016c0fd413b80b204ea09bc059026d04e602c8138826b016409a43b7810e0eda04bc081012d1146324845088ab192422a44538c92114a227c649089d087e042821e8cd7191433544f78d0e13da279c68709e51f7e34390e08cdf1914337444d8c92113210ec08504391f7686b90d48faf0bbc865457b8c8e15ea2bac6470ae915de32385768fa701848d4478d8ff61e32390c7fb0e411bde3fd86f68f7f1fec3df47b79016201a398c80b0e611c2640587088f271fcc3c946e78fe61b9a36bc8030dad1ab640186ac8ed3200c3eb475190061da23a7c7510e9d1cde3a887368e4b1d44392470f8ea21c3a37dc7510df51ed63db87b48f431edc3d0478f8f6e1e3a3c2c7b70f091dce3db87728ecf1edc3b3470d8f6e1c323e6c7e90fa51f2e3f487ca8ee31fa43b847c18fd21f0239ec8150e791f1e40a87cc8f5720543e347458e8a1f7a3d4c7450f551e5e3a287968ef71d143bd42f58f520bd23edc7a90fb91e563ed87948d6320143584015900a00523aac8050ea91a5640986949013204434a480790121a523f8c8070d291fb640786948e7f203434a463b8fe218ea39ec7ed0c750bd639f82f48d631cf417a40158d620052356c6ad002949260c7825705f9461e02d9186a3bf1a1c8ef51698a2e45a28bbc65b22ed451e0469146a23b179c88e510580a64412056c089015902ae04480aa840b018c10243b9811e0ee21dec08f077908260318208840f018c103420b80c6082a113c08d044d05060308140828f01840a3414980c20522054c0890151029e04480a6828b01840a2414380c2050a03dc05f00f5437604590dc82cf022c0b35107808a441a888c0472221491e0cd871780c21c5a39ac7e90e69470606f91c0a48b0ca434e85e703cd490e35490e6a48301840cd8140a47f1aa4874523d8b0e0dda91dc74305fd48e62a992378aaa1a7291ac19f0a9e06f2919c54f037d48c60cf853a8e871ea43a1522f8d320cb2916c6cb0dfb200c37e522b805e0dea914c1cf04e24876031921ca44f073c0f3522584da182a911c05f008a01ea36ecdab0be2369205bc6dd016d01de020805f00ed03b602280ec8d67)) (q (ReplayFast.packedGroup 6 0x4f069e593c082770804378813aa79703340648536a793017c74553c782963ef274dc06100be391415a8e9aa78b032405d8063202a4f0e17081c2a7831a0484453bfa0fa163c84853bd83e621029ddc69d0a2e14641ba53b984720a729dbc0c9017606f49dac12305594ece4118867026621829d8c89703e623529d7c0cb0176179c9d781e305414ebe401869ca75b018c03082d6a757017c74493a9841a410a9d3c6c50ebe0e541c1800700e14e5e127880e8d5f1abc0fd522d81ba06440b584ef24d248b49cb53a586620e3c1c153a384ba07ea926c425249a1de29d0c01f004a00ac01890d308d94e7e06880c103854e7606080bf0c154e6e1ee939986760ee29cbc0f502d6057a9cac4ef02c14e4e18e82e6a723039c0bc80a6a71f10fc9c6c3430c854e2e12a8200a5bf4b7c33753898fda1f342e253878f9a1e7a9c2c14305b14e0e0318207005203529c0c7f70f7a15d23ccc79902e54dfe21c937d8cc6190a9bac5db26e94dee21d8376a6f3137c8bd5377869e38529bac34d0ae94cd60ce9334a6e70d3c983537187a24dbe3b987c2a6db198c249536b8be215842e253698bd60294124522b803648aa9b3c5dd05de4d9613f8236a6c74d542dd53618be2405a9afc7bf0fc94d760b79126a6b73ebc80282b5207d4d66285810f23614d5e085844ea6ab136480f4ee9a6aa3ba41e18ee4a6ab0f141e38fcca5ff0d1c97f5353a66e150a9a8c4d7203d4d3e3c2844ca69b178434e534b876243329a4c51907d54d1e26d8468a68b157432890eea6871fdc33553338112023414b904aa65f1a6c12453198112022c28b812303114c3632f8498a5df143c26792faa4cb17f43ed86dea4a700640f352518b0a079a927c50d23a147e6047808907d5474632291d0a3c30ec427851cf8972471e218844ea36310bc253844ea2a7142c32b8133094e043c2409153089d45961d885c8a187165c32150b98fda1aec308504b8bca092281ec7cd0b8d40ee1249033818a40ca81cc55d0aed40ce05c82a4a05f09141505027806a01c48f087e8a03f196c34150038d761fb2800d2ef0e7d3ffe986844c9f47191433487f71eeb1ef43db86330aed3dbe400866a9ed309a40ea82069ecf03bc7b281cf04c6079c2d182a09ecb098c79f4b2396662c8c1a68b1483b307643214f63a19a12ac7b0c51f1eb71e6c7a7c7af0a853d26042824d0dbd3cfe0e782069e6b153c29c4f3181de0c9414e4f2f87fe0cd42c783889e57163c1c34f0581de3bee0ce80d49d6f03bc741c19f01a939f6839839b210d39ce13082269ce31d4c36583cb254e0d5c11491f89cdf0c9418e904a9cd717549934e698af63986876866a9cab0bbc18a4e4780c21252719c513099e10e48b24e158aba15d2510c05324e527861e283c31da5087610e82e2930f191486c82ef239d2016177828321fd1c9e96785c68da7184c359c6bb0ff9087698c865b033a070c35081bb0a261a7426b86670a7a11cc176817702f20594920830f01a609bc13282730932190421f85a1077e445410e86b31cf638d47358e571d0638747408e7d0b1e05342e18a208d6711cc78b86b314521b4c01b872720be40cc2e190588e4f1c9c1cb839f20a51c9e265926500e11b4e7b78f750b863d8a359c6d31e824cbc7b9421d833a070c187827304ca09bc12580d30a7a06ec0b4821d1c361acc78b88050e4e40a4800901f1eb638cc7804727841a261c92781c90d7e1c9c8cd8219236208b479548058cce27842e18e47041a38547ca8f2f216a42e401b822d073e201270ace5521863ce41ca80351c2939561cb84cb24ca01d2723d02f1ec2409c7828e33872e00dc70ac22d100927864c38efb1ffe400c01a833507f60e5c79a8382930f199c4c390391eca40ec1cf89e0930f08343338987207a3da41cb89e1a68647024c3c58f130d1ace70d8e471c661acc7028e751caa39c4736860f0b1e0f144f085e314451ace02c80870b8638547588e691c5e036c01d822d066a072407986b29c8f39bc759925324a23aa475a8e611e620e4c75b93329c373cfc70d8e271d6a38fe0a68e3e9c373cfc7198e471c36170c7174e47829a39ca719ce330b86391a79fcf491e7e052c0a88fe10b863eb279fcf67029e3cfc2e18f4e9ecf3d9c2e18fa2843b28a410e9345006a00dc8dacedb029e3b1210ed1b51ce605347008e33007608728dad1b51c4a37fc70d8e2f1c52386400383f501b608b42c78389238e1d6a9a2d349268a053c9a3534982960544775821d1f594d1e762821d1e7d4d1676d821d1ecd4d0e26592658f2e1b22369c14b02a23eca10ec0db045a0254369821ca36b37fc70d8e1901b607249324e739c2639947608e731d6a036c01d822d0b8646d29a0c0e71db14cfe01a933d878a025a397c7450e5d4cee0c680f702b94ce6132830ea66f1ed44045335811a09ac06a46e5873a112403886e50225469602c91a4a667072410c533180a600ca997c14f222a3872996c56d054f1984321409f852a17ac04f8248853f0a9c05f829ea657061434e532986020b9a993c55b0aed4c9621784a1089d4c8e351869ca643143c34e531f8a1e4b0298ec50f08d14c6e1b08470a633067498bc26b061d4c562058608a6271efc3e8437d8d3e1a721b9c373003e0df2988c7ed0d761852987c04d07ba0cec1ba530d8f0a2022985c6a10d39) (q (ReplayFast.packedGroup 6 0xe2c16f8025002e008c1c883971f123e6c49d84610b0e0ddc0f385c10bd62196432869c92770e2c1c888d11f1124b62088f7b082224b4208908708220e5c83c492d87160b7c276846511df41e4474c39120e12346012801723c510461c582df00be21042088e89073e4f1483d88d121e23de2468c84100be104474480611f76225e0a58848883f161c12181e68823104444b839f07160b7c06680c909d614e485b4411912e0e6c1cf88410822105420f841d071611cc46882df019202ec0318061004a005c0de81c302ee0614194831d11b61a7423f83771f924064849880b1fe9236e34e85e70bc223ba468c849112e0e6c1cf8841083a0e2c16f80c9017601840de81c30652236c0a58fd31f9213b422c88d091b7210444b839f019202ec0e18329037a0e6c20e838b05be0d247c98f91090a13b4468c8d10a2e23562c1869c91a30b7c06480bb004a005c0de81c30a2e0ca423788c58d3a0ddc23fc5cb0bc611fc4af89430aba4e0433748a390321b5a44bc2df112e13042618846912f210402f8ead00c6397c0308e3d0822107c1c582df019202ec2758473037a070c18e8e9503260ad412d880b1c9a05e40bb8e0d1c4a020407991c490db17ac05283ee90831074420896090d70c740e1486786521a72420c84110cb1a9c9eb4863861e3a62420c38d072a0334064805f108214dc75248618a2e1fba42cc335076d21061c5884110b20b7c276485987264f92420c39327ca0e2c4208845804a005c2f1858306ed210e40b91a49083118434e483fa78a3a221a9c35311410b7e06482df27a920ce099882f83e63e9a414c5030a851e2e0098005256911fe2f1895685bf0b8409586a310ce0b7c3c584df107620bc20a847f250220ca411c5dd0af520761cd8fc88f171e2c09582df019a032c031881d0b6a16b442288411046210c3029360904704ac9ef8822903b009400b882f072a0e6c9f185af06f241b23c5c8670f16136406680c900be4f323c5c12b105e04ac16f805f004a005c41a93e30b5e0de40f8883e88ff20ec9f184150bc620ca095d3df02550d261a48413872a0e6c7c2434980be04b6712838d1c4504ae433812b0d024eda095c8670d020b7c02f8025002e4ebc733847f025a0de409588cf11f207c4496412b90ce04b42728473004a005c16f8e6706f21a04095886300be21940f8886a8257399c1a4858b0b5204ac44b8353883a229a095c025002e0de4030805f00aa07ac71b8e871d1204ac1fa8331071a0e1c40e88c511a21d6c1a980148693009400b837900be39c449d834903e63a1c744838d11a90d2602f889703e30d3c743412d85be399c433868109b216d42d683a527a239c474d88290846104c3c5893b10b2206c45281f103da018402f80551c6e3a1c098812d06a60d248cb485980c2017c0998e368f17018402f93b31c6d11fe16f93af1cce219c34086a3093e015407088db09ca0e2c2da85ad27a239c42178e9b1052140c4518419007211fc40c886110d621b4039914d069207d435f878b0d5a1dfc086932488ff3a6c217893b041a175442c88a50ca639ac3dd87bd0f121f8c23f858f0c25216621780cb01760184099915303e63ebc42c88e90542091487b4e9ba7ba21ba738ce9b10c9228e2178503089a1e0c3be87c10f1245344528e6b1145236e16f93af1cce219c340849f004a005c23984d906f24f1446788c511a2225c40e80e1019602ec0308055002e008c43181f303de07ac033820d11aa16a446d84130baa3d3c1a493e11f763ebc1c382a10eb2090c7388ee2a7c304bc09591969e9f140c9838f4ea78b0e541cd906c9ccf399c9f08868a75f219c34082df278a11cc26c93e727d6018c3518025002e402c1bc83750b5e4eba9f5c0e1019202ec0318061073600e47d3900d02960fd41988f57070606f40c1875b02d23bf43669268a7d31afc3ac8382a7cf018c02f8e58a56f4adc04b53cf804a005c2c18378a78b4f1406680c90a654f2e2f4869c90cf4f9c43393cf105d219e9eb916f10ce018c2d693cf10464f2c81653cfa7ae0b849e753e790ce0b7c9f2d3cb216f017c75f8395216d4f8e41d841d10894f862d985af10c610744375025885e1132433c06327be4f5c35182e10d06407c9e793cb0cb2430441b882310ce11e481253df8cba0b749d653b1850e0c62733c5a50b5e4ec4733841d27bb229c0f9894ea5670cc495953db91660a1c48c53d980c6017c1c9839f1cbd4ec62d285b3276124ee45181f312754f4e02f8ec10b1e3ab216fd3cb05bd4f0671a814d1c394ef6031806100be4ef471881511e794ef6031805f029e053470c50c1a1824ef448784c311914ef625684b1119d430641d882f095220da7eec0610872126274dc8fd03e6226a733c8a103e624ba16fd3c12182018416f8fdc92271d541aa486780c601847d585ad104612b4414c8a1125e07cc434482390464ef441442df85be11e485942df80c24f0424a93d31cce219c9eb82df113a0c7474d4867a7824f4c7338061092a4f5c16f883710ce227403681f3119216b448953d781924f5605d81c29ccf018424a806300be40b47338fab029e20da9e9d3cb21114f46489889d03e6219a9e7c0cd019202ec03093cf27a6053c9e88fc0a7a7033406480bb211a4f460e186a3203e14e29e7c0cd019202ec02f81c30d46407c9e6c5391d1d) (ReplayFast.packedGroup 6 0x32c064802102ce05a408986e30dce1bac36792a9026e3a5405882e5012a39b4114822d1e6239ea499c05f00c238f423989331d5a11dc7128eae9c4f00ec0b581129c4b0334064853a9bcb009400b850f1f3924ce02f8eab1266018471e8e890716212409981310aa615542a78eaf0d021a746f283f700c6017c72f80cb0176389c712824f04b6097473d8e6f1f323ac2712ce6300c6017c72f80cb00aa008c8dc87151c4a3972731c0cb00be008c0428e5d844e39b2713c0cb0176017c00b80dd01c6383473d80ab0bc60c941514e25839209541c582010b1637d62df85e10b7937ce01f922c9267017c744847300be0e2c06480bb21823ab49e184ea923338441c68e0a918b39e41c68e7e90cb188488143498102093c06d86e0866f017c43240f9866e03e402f834910cb3a24743838d1d151ad6030805f1c7616461c68e40869303e419b82ab00be0d24714458d9cbe121672e838d1cc5108697b8864866f12141cd833708420aac7c74421890a0e6c2104485866e03e483682ab1f0911fe3fe866e884303e44774337872a0e4407c8f89072a0e4407c82ab20e103e61c58025002e48f42c882ab066e017c7148f910b221a0424288c5066e108435a847b032a1444200838b093e018c2c6847f1db20f747ae8df51be63dc47cb8087066a03e223fc38b08020f0428886b5032a1a042c6847f1ee116362c688da8d6b01847a54421866e23142428061084211ec7a54421866e121446284010b223e4424f806300c210843408f4b1eba37d46f981950d6a3b641f083dd07c63e5c19a88db1ee2021c07cc24f041a037c02a8003237201a43ae80f90712003c0fa91c491b70c9c9478e1c8d6b0e2c34083c1006a036423f8f710b1a1ad419380631eba032c05d80551c3a0a7430e82291f3e097440846b588c2447a23fc0d9006a018c7ae8055002e008c12788110452161c0f3442180be38a219bc485118a10042c88f910716018402f83951c2e11ec23f836b066e14f488f433780be24641b5833700c2385c0ca83c107160154210852901ba37fc1f0911f0aaa236a294c6b5085110862108528923302040438dff07ba389a294c05f066e018470b819500aa14a4370447f918a0e542c8805f1f221a0424280611c2e11ec1c58025002e0de423f8f8108c21a0448c8845093e219426788371236056437d88010cdd246649984cf123111fe7c88025002e0e2c1bc84610b221a041a3849f019202ec29e841d08fe219c0e148c58b220e2c1a38f91093e121406480bb004a005c95a8f8f0d02389429e841d082a070c88f832908c2236c4624e2580be38947ac868100c23d1c0ca83f701c20e2c02a8025002e3e34370877b0b0e0ddc1e084291f0318342e04f5980c63d64127825b04ba3db47c08f950636187470e4f8d819a02040438ed527363e3295ac2ab0b21483e0308f7b8c8218f424e4f798a3e24722c8cf9100be16442328e1f1ef20e547bd45298f5214a28f4d1e91d120e7483651e9872e0e3c7435073872241ca8e3c64f0cd13e467c982ab1f2101be23d891c8007037c106824f0dae469435f800300dd454e1c590c09f23454c8e38f91073e3e3a8e3c397072a3e6a8a9c05f22a638927c9cf931fbb3f741cb90f1872a421a7eed07b0a9b0e7c83c44859fba43c4242854d238d478e0e4880ea38f0e5c1ca82ab210d43c6242854d1fba43c41cf82ab20f143c6155907aa047414c1cf90549fbb153424282ab1f253e7628883749f27017c7448e8d07263a2a717c5e50d39220e48c88b30506220a434c22d102115362a6848500be21a41558e8e9c3b032c05d82a490d3153c4344de58bd2378e2f285c0925b179c496492f9d660f1c708492d8bc61702435c4fd238d1536434854d07360e442a790b28b230e2c468454d90d21214435854d0716009400b892d0b224f14838492d855612122c8c46506f20dd42f3859090d721ac155907c90d70e2c1ca90a508ca2342434c92d126d1cf633182d88913018c81193d920411216244848500be3894496873c8913121402f8e251f1e0e7c7c9854f1f211216242892d09121cf2410c20d10d11cf641d806d10d112262428397072a3e742a78f9a890b017c39e848505be135c8a944858e7a017c716892d00be43c4239805f071638ac242848910424bbc2a4854d1fb9208602f8e1f071624d4714834907ea21ac6f288210b16161c2de48219042378c4974de5819202ec02f80e3241e3872435c06100be385c06480bb032621ac7104de380be37940318e1900c2385c6f1805526c2430c717473d80be38b41c5873d05be43042758e2a8e7b017c8f1433780be018c70c80cb0176097412d824f1c5e38848f48e1c839707340e5873c857346e43ae838900220ce419b91c505724ad29b0c58f04ba46e43ae838900220ce419b91c505720acc95ac6690e7a1fd28f1c54f22a738ac878c3931c513f767148349279e1a72496c05f0a7a10444968fdd1c513fd63af875d225646e400481369fbb14f41558411125a4f227a7c55d0b9e15da74dc66f108d39c6320863d09311646010801721ee049a2c6c0cb017618842e085e9054103e612780550db21b7c9cb8015231a16442c680f901f607e439e93e10fea19a4423493b8ab615d2363c25b0d8d24b649d82ab1259388e32f8fdc9277104449d8f8e92af145497d493b8822)))) (q (q (ReplayFast.packedGroup 6 0x179c87b411580be03e40318e650226042c1c580c90176009400b8eb9022a06f40e18329063a3a6415a93bb0716018c030869b279e211423583530c7e0b6208ac38b01f2042c08980cd0192379408a83290aae1a74095d3cf25f614ea08ac38b1bca02c402f80f90216044c75c83f500c6399406580c9017601540128017037605a4037869710ca4f3c42285831d024bec1bb824f01c643e41e083e31106384c0988081007646ea037c0b100be1a742a88e4700de3afa089c0f900be044c08a812b02960534746412b822a02c4030805f1c6e0e5c7df411581f2044c02f80b100c2045471b8395278d045607c811301620e2c06480bb00be052c19b811508e611ec747854f038604ac27541c589ba170208ac05f022603e40a58e8b00be044c07c814b038a382404083e100c6396424f810b01620e2c06480bb00aa009400b83f501ba161c4688377078204549eb81bb0a9e4bbc26e81691d1e22cc48d8097032a19bc36588010dae1d3c127825b062d045600b838b004a161c1bb88d108c2008c08a85eb03cd045691b92eb00c6017c08980f902963964030869d064604520e2c06300be044c07c814b1cb20e2c06480bb00c207121f0c06300be044c07c814b1cb20e2c06480bb00c200ec01f8e091d0e07160e291350d3a3a2c2aa81c306461a9c08ac2d11d0a0ad41a94113816203e4030805f002e008c08a8e3701e63a2c1c683f51d0e0f840ca847b09c639dc089803b083e3822089c05f022a0e2c07c80611c6e3a2c058838d1d0e0f8423d84110dda463c468805f00c238dc079810b019202ec222811302d206f4371d2ef106d138e02f80611c6e018c72c824f01c6210a1f0c11500be02c474583e11f25104608a805f01623a2c7c980f900c238dc079848907c33a3c2a78841126d0716012801707c2071208ac0b1072a03e41c58063002e008c08a8f9311de40448e0904511a2161c23081e7048a4a2434e4115882203e4058839500c23ef407986c1231e00dc1c581148913065423d8136882302c41ca88e8816302c42448411278a41e2208c0f900c212247dd80f30162052c01b838b08221b8c08a4411891202c407c80611f76052c079838b0e7a41e407084110a9e41f40ca83f7103615542a984e320860c84499869c89c7018c8068055041a093c45144118162122407c80611f76052c83c80e100c6403402a841120fa06541fb84e320861b9c12791c111461afa271c489016203e40308fbb029603cc1c5873d20f20384208907d032a0fdc40d8063201a032c06480bb064224cc0e08169103a04dc09a8473055e138c230869d0c460a92271c025002e0de473384e2903b02c4244838b01f200dc0308fbb029603cc376918f02261114468481b80c23eec031900d00aa0b44831825b056a206c8d04411891201847dd873d20f2127c031900d0a3a0b7c2088935103a208417b82b505a22282410d04320c60c8445a831723aa19ba40ec0b1091241e428e841100c62084806473d81623f74244c0b10e7a39348118e4d103a03e424480b0903f02ec012801701520dd40b4881e89133974079814b006e0e2c24491c10d82463c08ac8d1088a045272ec0611fa60e7c7e84e4d87162074210c681004a005c468858708c20ddc2e085e30841207605880f9112e2072713c2831c4b0bbc18c481d80c220747e8473d8e7a032c4324933819602ec0128017108a0a8c2f585e906ed1cf649983250196440c3118e2527ae154c39e4e258716009400b923d1c4a0e7c1ce909a9c4b42741cd90b092670c9446d80c9017614648c5481f888a044a373c063275640320e2c46106e902c602f80f91d1224cc0584181810a072400a40b180be02c475680611c7a03cc0e28eab27ae017c0308e3d063a3a540c980631cbe0c9473d824f056a060407186e7238a202c0408e4d02f23832373c05f019a03241fb85371d5d071602f80611c7a03cc0588ead0302032c28981b70aaa153c7558eaf038a207c373873d1cf51b9e02f80611c7a06541fb80631cbe032c064824f01c6471415782b5061e3a520e2c05f01623ab40308e3d0a9e3abc0ca8eab07ee15540798181036e144c0318e5f019602ec26781c51c9a020c373873d1cf6038c40591c51d2a0abc10e473d90ca1a72373c05f00c6397c065824f04ba39ec8f58eb0838b017c755816900c6397c1c580cb00aa05e4706869d010200ec06e93cf1d3a49a443286cb1cf6093c36b418180c6017c72f80611c7a032405d923503763abc192831d032a39ec74a8eab049e038c15a83f7238a206c39e881e8163017c1c580c90176009400b849f0162111422484bb1d3a0dd40c081c50a2206f20e2d3cf0d3a0ca40e285510d42391c48d4181871602c42228025002e017c2248e9d06ea4f3c0308e3d029a146424f869d0652060428e8e47106d060606480bb00be3abc2a881c28163017c0308e3d029a127c08580c9004202c470686e71c9a059c0c0883525f620da373c05f00c238f40a6810b0162383424f80f3019a02ec00b818d026e1bb437f86e70152029c2f58e251c4e23dc238939b1d524e5434e8eaf0aa2445a713c5eb00c2125434e83290aa20712712c05f07c23aac1cc8e9c8dcf017c0308e3d029a127c0858835106e145c97d40b180be018471e80f3016239340c692591c4d02c601d805f00c238f407980631cbe) (ReplayFast.packedGroup 6 0x454c8ab8e5e91df19344778f2ea56b0b54958c1a10206059a955c7b50a8d4aa63db92a38fee19ba949d38f077d4a3e3e787e30c214a2632d84d9092542de25c90b6a4db12ac2608cb2a4d300cc92cc4410c85456621892bf22b21132926d3070fed491607191ac9cfb39f474647ada2ae1eb291ec10f0cd948de8ab92bea45b033c0e15221a28219ba8f5c5f11abd47566ee841d19c9473e2708556a3831ffc86d51bba5e211328d7c05307dd46661b283eea31f066406a518b852e207a1b7c36f07dd454e34292fca28f4c4c2bb511f8b9a373a87dc4b5096e338a86bc7f70cd11c2e3858170a18312d425b84a1198d42de25a84a1138941f625589e8a04706640e04fdd9bb617546e54fdb89564b5a7e9c0e124993e7e26292de9f3b063c8cc4f9981c24e9a7cac0eb24450bfe12b82fe8d6f038435b48c58b9e23127c9c0ef2545060602d81809f2313f48e74f8d83224e527c2c5cf26ed3cae2018f2a9f0303749344f0584ca3c1279ac19f1e693dc62eb92cc9ebb03749494f5984ae0862403c259100d210e28793468ddb014c421433387e60cca0d2c1a50dd93d2e0d28166890b1554242486d8a3221b27a3c19b02853cc62e78e149e5f17349b54eb18356435a754c50326493a6e08192aa8fd303643f44e6f8c8a43ea736c6a126a139460d290dc84830f7c1208e510156399e00e801f044e034c1dc4e638b1e1aba72fc63709ed397634d86971c99394605f80c1044e00c41dc4923881609b406a4917810e245c86689228d7b1af486f4e4d89b6155a725c7f90cd539060e7820491a7138426e88d306a2231a6fac69b0d2e37d2704c4dd0d0537d6234863f0d0537ae3df85769bcb4db4923493589a211a2499c5dd264d24b6131820a92331ef438f490f839e082247cc5d50ae923be967866891b718e422646b38c2a1acc337478b81be1aba10ec31d04391abe3c586ae91ab102c0d5853691a307249c548c586a2385245ac8b5118a175c2ea8d1c918b22d46e485db1a5522d62e685d10b9e347a459c50f08d5228e66f85f119c9228617682392271225e1a8834f1625220e2ea857b10cb4d7c309486381ca4ac2422c043221d210e11c88418b0e20ee0e881e6906f28bc0368b60906b190c89b88218ade00ca40fc6a70c490cce19983c3076d20760ea91468f53066c07391ae8ddb101c29b46e381de06ec0e1829d054a1ad628986038d4a38ba300c1a7061d122630080d30c051086131820686a70e641e5803d01ba0fd41988353274a1d6c3ae87550ef20d5425c842486a70e641e5803d01ba129c256835525da10921a4c4a7095a12cc6a9412b837a4b040dd41158bb615d2089c64d0ab64e0433540f981f223e425588f681f312dc252890e8163176c877406f8b1e4e8a02ac0610162015403780f9072e0e547ed40f980c2017c72183931c8101be02a811301620e2c21080610d6a0e441ca8fcc80ab02c403786ed00aa0e441ca80f90a9e42940ca812a81f301bc08980b100aa0e5434080f9029600dc24f838b1d361ffc3da811485731454237412b8a7a03e402a814b01620e44037849f01e6042c200847b091220dc37186f509ae20d43d488470a4e04ac337405580be02c4376806f01f2044c40e854f05720334012881f0772015215ccea5026b0e3475d405581f202c4089806f0dda207c40e85530aaa2084340838b0d3a015432f8df480ab02c4200819501f21bb409a811300de207441084730a7a032c02f805510ca2314127883b1232020406d83490ec61ea42938687108202c43768135032a03e40798401022601bc40e882108e64714159854f241e017c340849f00c601541a985a10b1e3cbc4a88deb0571210606680cb0c2e181a41dc0bb002e488240fc81d0aa61a0440f48218d020e2c02f84e90a1e153c410838d1d4a11ec40f890d071a033405d805f004a005c47383b91d3e0f1427789191c9605e405448218a9e0334064805f004a008475d8ea108f6243440f88e707723acc27783c71ca224640bc8166903f0e2c4969236903b1a041c584eb02160e2c06480bb0d0213b421c846f1037145c0de481789fa10c42264115893e03cc41d84ed0a8a11142a38115091104ae3fb84fd086204aa39ec5d50c211bb61c5806f02261bb406480bb004a005c9eb81bd090a1cf41ba837708c2235239ec01700461464373869c8ddb0e2c03781131bca1554340869d108a160c2e046e78bd64912271c6810b81121619493d6883f4cdc2a3441184321cb47a443e186360c3a1a9cebd071a3a9a09ac06300be1212095c77f089901be07c889700dd0456283926d0dd901be037811522a6033406480610a6e125208ac0b100de0e3c1c9805f1d4203e40a6847902160e2c41b92ef11a101be08a8113016203e41c5805f1d720e341fa8ea307c210446f28353025601bc079805f00aa04d48d086ed0102021c000918f1c263ad41ee881e8257017c06580e31d02219446d406f8716017c0588eb9071a3a8c2088de501f2042c06680c9032a42dc095806e86a7017c0588eb9022603e4079811507ea0d4c0318e650196032415782b510c5104608980b100be3ae407c80f3022a0fd41a993d687c3018c02f8e650196093c12e8e8123d63b021a9c06300be399402a8325063a3a0474c824f01c60ad40c988172341045602f80b1022a3a8c1c68eb8866f)) (q (ReplayFast.packedGroup 6 0x34646788d9a96130a0458454bd880e0ee2a09c34b227d4b5e31792d69ce7074473946ad8d5a1d4c1ab4cefa82633baa5dc431076252e625a834b082a11341e887710f0552de1418318a96b52d42ef85d1176d52d667b85d3173552ce21887dea963062407380aaa95f4afc69983b11bbd350e5d68bd519e310c48714cef99e2141427d8cee99e333c427f8d429fff18bc7ff52fda82651d4a4592fca95b159c15352fd8f6e52ac3fb92fca8eb1a14a3a54aba82633546cd94970976506a685cd0b0ba2174c5cf54a9a95217442e98ba0a95334542ef8bd6a92f34641a58cd48ad715ac2b49496a3770bbc39f4727896e12ec25f89c88c731c9c33546318c7218c48dd436f8a32179c050836ea94f35542608cbca943355426289f4a93f102c2d053d582ca058c045856b0ad2031ca509496a4db15ac13551598c9a357a860c27f0625235e6ef85d317f123261419310917f2324860926d117d233e27e91589193235c46788c899a7527ca4b48d79a6e354c2578cb4919f129425d8cbe919b022c014826a9193334c2518d7c917f34fc2548cba8fdf19443268c44890b4f9c180816302860b421b8c5170fde0d7c1b8848502460ab495082e103be44e4a4b816327a912163f7837106ce0d7c1b5851702460ab4950858903be1a74a4b8055117e121446b88cf11ba233428292fb07623d8c46454a5882a5222a51d1df0a3e4bca6bac4fb0a821eb427a47ef8a2e1fbc09182ad08de4a84170843b087a4f5c87e47ef8a2e35d421c87eea94314dc9074d75824635d2a4fc0cb044d35d628b846f254210ec21e8d75055a43f40ef80cb044e4e4a6bac5171aea1aaca4ec5850d39526ea48819d05d135d62d8851709d6048c23842eb811602341754a0b941612b46ba5499898a12ac26089c4a92f00cca4ac16504d5524ea4984b3098e32faa49c9c9095e27e2950c08b254152460c480e70385523e34386851b5143d628f90f4a91b0a0c189548ba91617442e98baca9172fcc2ef8d2ea8db51b42e985cd17ed522628f92f32199518ea3185d10ba617345d454878986107aa42d4851b4e174c5e854858b9a17645e74ddb9bb6174c2e68bf4a907520c2e885d31755520e5f885df1a5952062e985cd16dd342e5e785df1a1551fe21c84d308d151f60ad84f6a8f719749c2c2e705d220740b18165270951e63a483188e670a0c39987490fae085ca3bd3bb05cd51d63438daaa8e737341a88d2ea8371a1ca0d54718f6e51be3a383189bb7376c2ec8bf0a8db37742ec8bf2a8d7140c27d8d46a7ef4ca418093f6a8c7518c69585df17dd51a628385051539519e3ce878d2299519619d83bca8c7175c2ec8ba6a8bf1e343ce4be1a8be17642ea8be0a8c31944624545f9b9217745f750a58092029a75dd0a521660e4475d545d97e617746e641718a0e05c2a2dc43709e1516628f8c2c9b3319842b78642958b2b146cc850115992b1627d85071589515e0368158a8ab207417354498c8218fca24540da81a03fc176545385de107a135c2ed05d209ac113544fa89e13ec2828d10a8a3178c28a92eaa89f346427f8d9aa89b1304a208576a89713ec51d4a7794ee13ec53c544984061682a23c64525ad51161a3846ea8870d1c7305441a1da19a2a1fc651016150f63268d28a877197c3214d139a2614142838a989a27344c2868ac8a87350e468c850d159d50e62828507154150de6a684ff19f950d62e885cf19e5462e32e8642952f13fc54b4aa58bca462a551caa309f614045524aa39a86141c5515433861e0b9a730c5cf1cc238526c3c64d0c9e361aa18c5dd0f6d50ae27e942aa85f0d3ca16ce15269f4d3c3e14abd8a162af204ec519013950ae1a89158a85313f42848d08a84f0d441a78caaa84b176ca11c3511ffd2af627e85031579508627e85091a2145560ad9154a83f1efc3a4541d80a60de2a0dc4311ffd50663268da4a82f0d44983541585de2022a09c4fd0a12140c683541196e22f2409989a2a81f039c053540d85da4e540b3540b8cb6190aa04c5110aad501e10b92c2a78f4f1c3e154058a121fb2a01c69b0d2e473aa00c7ab0fe94ffe2ad864d21dd4ff633082d6a7f71d3c8ec53f981de4a1414e4fff8c923ffa9fbc81d05a54fd63c386fb02b14fce17b82e6a7e304cc3c386fb02a54fbe02580aca7db174432493eba7d61cfa9c6c3412719335e2d485b519ad4f8e2e793e2a7d71efc46253e786020ba29f2d3e50bba176c5d353e597c2177c68e53e38ba617445d153d9812620243b983d4a79f012c05453cd8ba2173c68953c98ba2173c54c53c78f0a11529e1c64f18f10d0e1a18570a7770bdc18953b3881218929d7c5db022545568aa92bea74f173c3db53a3886210bc6b753979902433463c5395861a0b9a9c5c2e70346059a9c4c6850aba173c8a453818d0a15742e79388a6ef0d0408380c7077d37966f28494a6d719642d0536181820efa9a8c65f0b414d1e068830ea283150c8a08668a5cb14541b692e4a6871f443df8e14a66f015446f4fdb8c9e3f6a979c79b25e54c962ea92a8a59b12dc966866ea5fb12dc33752f7883a1842978c43f006547968f28668a587173c96152ed82b64afa970c7c70fc14b3e1a183bea59b14643fb877f25c11c6634285610c9a1c649a14e5f88a618a63c287c28c4f397c31386290b924e1c27b4e5f8fe2) (q (ReplayFast.packedGroup 6 0x28a2144c4c10b62341ca3182891b5e2f546888b490ad62832144d46306e233bc68384c128ea0a2467e8bbd1ad22cec4fa856b898a2322144d463096e436c1888fff05122eb459682810cde1ff435d86130be2169c6944289896e10c41d8841911de433ca4485210a4615ac20c84b70c8a05a487d88c90d6619bc449888f04fa0a243fb86d90d621eda87dc8cd10e22d0487d8b569fff10c46988a2d22b21e747ff5159896e1fe43c08e6f089e313408591d2a1b7518c32290db11ae12dc32283b1083223bc2d38c9328a62fb287dc65f2202190a86dd4631a622fdc64d82ef0fe2455c7ffcc8519e1341e7ff8d071bbd3ffe7ff8d071b613ffe7ff8d071b813ffe26083711ffe436c19b86a31ad60cdc35186a71bb6169c5fc8b61145e37646f082810ac217c430987e30efe1f3c7c885c70216085c156831f05cd436e1b88d071ad6341ca4184c11a662fe45b090db21f616c46f050fb8d7610641408614a1b71e7c64294aea19f13ec97984f09fff13047ff83370b6616c43554fff89f61304a3a83712916341c64e8bf91ad60bbc32487f10d2a455c3a794af02b60ba42d882f7291a3782683c5b30981235e6318b2d0e422eb22b5c1e5119a49b49ea891d0ad51f8664d8b5f17ee1c861778631a7f61a522a0c407077513062608dab0e4213043f0863128ea0dc46de8d6519ca150487d8d2f0696205c3c291c08e4313043f08dde898318c41b8872111ae33345ea8d9b169213042e98fff066e1a9c6838dae9fff333486d87ff0f6a353428184c11a22350e20a8546999f0a0430948d78e421f846d847218fc218c4a3a83710e42235c19b86a728da15045a88bdd19aa35546df8281097619bc35987f70ffa1dfc3918817073608522a0c3370d4e51b42f3831106e205a46678d43167615046b44d97887e190a6a1c43106e2179c19b8ccf09f6350a2a0c41d098213ec322866f0d661fdc3fe87ff04fa0a0414487b70d761ed4449888f05ea4bdc2a084050a461b7a6a1c4c10cde1fdc3bf844f02160ca41564ccf8a3232f425b866f0fee1dfc3cd8cce91af1f84318872106e2235c68c8cd51aaa0ec41a584bb102e233c3c2815b0ffe4f9c685d0d91875235ea45837119de1f84318872111ae342c35385e10d3a05ec89c4d0b8982342ca5d8b3b177a23246b44d0b89822cb45d68d311a0f107440448d7a91632f45cc8cb1164212dc4648ce90d4e178434e913902fe056c1568cf105b61e7496d8c0c91931064404c2810d651c861b88dc119d62fe46b588d716c213eca5d8d33066e1a9c6f0841d050218543f28721106e0852318c3710c6235543188dbd0c621f8440494751b360cdc35584fd1b822f7466a8c890ba612ec2d18d068c630dc43188d650c621f84404947506e2353419b86ab06e213ec6b58bbd197a31b42e984c105de168c8ac94468c631f84404863121f60cdc3558ddf192e2fcc2d18dd516b61934962874923b118c628187e110120cdc35594750c6236c46408bd5096e174c17785a32832511a318c5031192235c2e984b70b4618c2464c5030bce146446484b70b46341c649864d22e64b143fb879d0efe333e66788169a0f192431882ef255118c621886490bce14645f6864d258a1c643ce8631199f0d1c665c3e522720ebc97648c98a0619242f38519193a33ac5fc84b505de506c34a83470e6e0fbc048936516c120261b888091aaa2024a5487e11b822f7464482ef295520261b88cef0fc251d4464837119de51d46658dab0862522c6978ce5101252e4277915e99970dc467787e128ea332c6858d111b6232046668bd5069613041778fff288d332e324837119de1f84a458ccb2976318c6998bad05de4bf2665c64919d6534c97e4c8582b644e2464d4b519fa35ac5de8cbd18da105432282ef290e27d23f0c7e10d460b8415691390b0a05fc34e47e183ca1f8428c83370bce19f433882ad0afe077c2c3913902fa190c9bb83ec8fc30dc43f08d550fc216bca31837119de51d43248c8519962f2c63d8d071b2e0bbc20b88c8990b51d41b88cef0fc21924642913902b6346450b949719aa0ec425e88ce990b16bc6428bd705de333a3f0c5af06e216943f094631aca531497094c88fc30dc489c815b19de16bc2d28649219e533ca318d430fc1433e324946328ea536c4048d31175a34bc63182ef219d537616e82aca9b7192467294d31a8553668ab84f2a9af128c25e89f8a9ab12a426189e8a9a7316c1778b9899a723340198cd3019650ca404c4310c920f041a584b5089a233c3c2948b07622024a68cc9705de2fcaa67cc8105de2f528afc34b082a12d48af8816a99b52c4a65c04d0311531e21b851f22994c4620a9486a19f1a143f887c70f6e1f8ca6383b108323cbc8679311050e2bc2a63d4cb1712531c5d254cb8506433c309841d0be232a2a62cc6d177a53146b4546b903a0af417347e1a8d651d43db87e30fc1532667e8d4d1abe35a41d88f2ea987067498b4d438d0a518c40487a10f6e1f8ca6194c9299653146a154cb98c633c464054c99a6233c46d754c3a9862ef298bc2ed262e0ba2a63c5f125ed531614190cf0c26107445154c38d0a1edc3f18d5f18da35a42f891d58506184a3f0cbf323aa325c8678ddc8f571eac3f04ccfa9522f5c68a8dbb16960a042d99311082e333aa60c5f11b712c261418b08a97f) (ReplayFast.packedGroup 6 0xd1c237842d21c63462186c6b906e20a245a6830d19a12d365e58ba1169a2eca668c3710d722c24677864721ea1e845b3815b29192d9ea5f8d5496132c2463246b986e214645b39377024605940b182ad02860b7435c4b6786e22d9c5ee430d8cba51ec16e830d03b20ab40b2804f272d2d9e1b88519296a32245b382e7042e2f6417785cf0d0a191c3f687350fae36fa5b3d4b505ee2d9c5eccd9b09fa35525b3c5cf0d0a191c9f64b4d9782266425387cc961331c49f284a713712bbea4294788d73048c15694b528be0a7c35c8b7b16ce2f045ec899915de2e3c099828726951ae658482ef29122d345098cd104fe01b435c548985de173ca428732a7db0bbc87f880504fe2d32584cbff18e2321c4dc8c55161204cc9a5c4b126954f9663d87cd18b94dde28b812329354d4ea608dbea6971a047d950f78b9643dc9f251ab8a0613ec6a64371a1e60dc23b3c06d0ece208a87dc4d325f543ce17090cda35644e27adc3c302292f8628c94b491af0d1c1d783e68fc346c43c187818f8240e21b8c2890f020dc43f092e129891f86144878106e236846918dcd1b0a287c1d885438a3e150a1b8cbe105121e04970947521e652241b8916909f6191c46b87e1145a28a44fa85b521f51f868b487e129462fca3f0d16909f6191c17787e10b6a4c4467293ed1979150e27d84ad1eb643321b8c64726ee150c51489a306e2280a2a1c4fb0c8e52e428f84ad26a6150c17787af17e61e6c9a554b989f6191c5e4872116814dde27d8d05175a279c28f9376a91343cc32382890f024b84a445377895a4ddaa44d475289e2f543908b48a1e71e04a698c810f0243ca9cbc143244e0b5a879cc6318f2325c4df94c9076210dc28f8123272e0ab43ce82dd0f1a45346004be18c8e0a243c092e117c252248b48cef22d2191ca3a90f3296e2eb45f989a32947433c5de548985121e049709475289e5354a518bad17e62f244d18419076212b4a4454a38c1a51d417794a302b652e417454d59aee2f545068d1105de12b420c841e97c32f84a69d1692993318c6408c97137e31b4867c4b90f992f866318c791902325c4df8419086e0ec428f84ad219d1e065f082890a3252d43d18781298b51d48b48d5b0c92519a5f0c519296a0a243d18be10c8e51d46d787e189f61f82a5cc2f71009451e2ae86130456451ca5754b3875e0a0c17786470d2a1cdc11b80910fda1f0479892f3868e0f9a5f0c519051252d43d1878117c24bcc27d947522d252e45f989a3177a157425c94c502b605940b194c90a3a3d6ca5954c9a9921ef42bb54c9934645a45de84b90f5e151c20e8b992356136416e8141092953164d1949b05d2042c17b8f910f0e2bdc3a78287062d52e627d8647296f0bbc6f552f38c8e51d4879cbd505de45a46a685031bd71edc3a394b697c3320464b82890a3252d43d1878121e6056c0b281630aba45a463692f317c214746f594b2a5e713ec9364be1886226fc25c84fb170e2f8416e8141053e2c44a5c82810f861f1497987850e4a534c7c8821509b252ee0a58fb297c31574156810b17c152e67c294d309b21252879c9bf19020a2428c94b50f461e04a4d810b192e15748b48c6d17c33e443c187c10aed1e8e5f085cd0ba6173c5f14781a272056c28c94b505121e046478dd117ce36146d082ef23be1e8c7b0c74f296d1e0689c815b28ea1e043f5cbc917aa268c25684fb1ec2477a3c0c6470a3252d43c090f32946140c27d8d4d1b5e517c14187eb1999528e3db87f10e8e455ca5b8daf23be364a879cc8118f213ec87991de8f031a4c1778c81137e31e464d91df0a3e10dc256879d29461e043c6841d229a534c600945f05ba31b4156810b23611fae20e87eaa96b178c1be54af8aba171aa33cc8f17ce3684a338b54a957525c81c4e158d0a449470a54978e6e1f12a46d4c305d11fae3f58614a90f04cc03681570a8e1ee637d87b89233246410a54858f7e40e2a41c34f2835519e27d87209bd737ac3ce503d8fda157481e545f8a32137c091931aa8a70a1c5f754198ac219542f881f30b2550563d090f4a80f517c2404bcd98fa0bbc5e653e388124e341df53d588a618a470a46b98d7208523b3c7c30ece0e8a9bbc2ef26a51f361d88351102e233c3c1815b0f9a501c17653658a2e048c23892fd80a64bde89b8376a5e712d4a174371886e0dc2976c35128354b869f193e4a5b710dc96d41d984d60bb401681d8a5b7147ca3391dea58f455c3dd41d98062110c0ec526d8c8e4e228e0c351102e457e314857aa2b30d44a16515584da089a87dc9e729762752659d4d5196612b44e14cbfa9ae32fc25389c8a1eb1a142e99414a1b71aec3a54fff8c92140c9544d078c9e4b1a665c43f21f91ace14386b291df0bdc10b82e6911f0a1c5b946b18e8e4762260d45f21990dc617790f4851313042d884c10b4e0a2468383711b7a51b45ee8d551b7e36e45a88a170c9a17c414084bf111d0a2626085b1051213042d383631a0e0dc43588dab0bce14646b28dd5096e1934962879d19951ac62d386b1290a35345ea8daf1b4a2d2425b88ee8d63169ca3686b1177a35a459d89f51abe0a0426291730be21b4a358c3630d6123be32685f10502223e96287e50c251ac62f3851907ca12dc1d7913922aa19ba144cd0709820a242d8946317e634bc6ee8b5b0ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x102c151905f0be216b46d241d9821a06dc696810d0a2652d43d182b1021a35940ec865d0902325c5f98fe119c9076608685131aca07640ad84310d0e1a843238c9717e60bbc3f8941b22ae0d3c2798d4b19c90ac60868513296a1e8c69693bb076a4bcc325865d0561120621886a10a26473c28e819f262e14ec0ad8179080e13cc1f392ff0f390ac6218855d0d0e1a8432385131936364c5fb92e5189a0bbc87a91cf0f6e1e3c28e874709020ac472a52f3821a144ca5a87a31a5a0ed49dd843103b2058c97992e599362fdc6748fe185de520a1dad3bb08621a1c0868513296a1ae4a1792e50cb2197424486a10a260ed45cc8bed09c2473c2f8819f028650447f043b58c8e0ed4a5b8c92a5cb4eec218810d0a2607640ad816325e610c4a1792e517314bce3508513239e14ec0bc840725e650b2972c431285e1a8432383b525ca473c2d6851d1926505427952e588621a1c3238c5b25ca43d29ddc10d0a2652d46b493bb0cb22ef41da8d5ea777043428981d902b61a1c3238bbd18da350487a843725cb1e846b1d4b309ed34b60868513296a1e8c6968dab1ac635328a3c0c10a75358e6bb842f20721f0c17082ad0f0a4d5a696cdab190234b45ea4d4b8a3a473a696c2ef24d9343e68784fd09fe33ea687cd4b0a12343a3efc34f195d195e1a886568ecf358c64a8d2d05de508a32bc34f1945108e9dd82e8876b17c48a3430d8a2e11aa144ca0f096635e2086c2890ece36d414487671b9a1d9c14494df28ce043418687670512121489c815b08460ed4290c4ab29c1108e09182ad0a2e10e4a6092e503ce07449c943b5988236146d08657143d04363b3828929b6519c2428767051204346204111a3025152086c30d0ca20a243b3946717ce174c32286851296251c6ad8da1143e12dc21892c51cde19b43ce87e50ffa1fd4088810d0e4644e45aa815b0fbe13dc87185230a420ed469194b91ba20a04404820f0c26108c12e81cb232d519e186876705121a145f385d30c8a519aa70c4c513f5537e27d8da0a9b7140c6ad4fdb8c8a3f6a186c767061a0a246e954d78cbe190c410c56d104153562f1836107c953466cc80328fd712cc50b47678ece36f4a6887eb29aa145c2ae85cf093e1d9c09192fb08d611c489c842d068e056c2ba87bb22ae535c8718d191afe0d842578cd4a9af15742e78d6d0c9e43baa6ad4d10fd61d9c6aa94d3897e285aa68c7671b7a15742e7847f0fd5533e328877ca9930d7423754c188724bec23784d128bb014c1bb8d078062079a3f5c767061a37023bec55d0b9e43ba23fc47f0aed1d9e3be828902460ab489c815b0ece1fac16d94c91a0e145ca2e94c1087211bc1a3805303ce448c3258e68a98330b450194c11b1d5326a2e8dab268a30c2a55c5cf27d91fae09182ad2272056c3b394c91a0e13ec34385170c8e0c3414482e328ba1fac21c94aa8fd7533c3f54d078956341aa67cb410e4231e2a64c289169251745ea8c81299e36ac13f8aeea5b712ac26289f6990b134497d4767824644e40ad82ad0a2e0c341448c8505b62fe46d88c4f16c228bc96d8d9508724bec237849f09a20d1c0298ceb03ce1d9c018841d06ee52e46f04657886e195a642c30d190a13ec6d854ab88de198ca27c05324bd3ffe63f82ef17a53216186948f297e191c64e8b610e422fe23bec28928ba513c7ff8c850ef951762e7945c990b121425b94ab17e636ac624946114524b14737879d0fca1fdc3fe87bd0efe1c8c40b8c8528e6363ca5c8b5b1bba24cc140861321de375410785ef0ab2197c0f485a0a89f3ffc3be944f1aca12144fa8c2129831314867c65127d93ffe3be8289219e46aca3a864529823ffc5f98c9728ba1c845ad4fff896e51d42e78ffea98353448678691295712dc9f250cf98da1914a27947523562ef43908b3a8efb0a241868dd3061a1df46e04b098e621d1a242c6b909091df6a5594c1061a0a243be4865887e15b4a1d477d8a06377c6d88a2f0862433c699851910ca33ac89c877d05ce074411380d303ce007c050836511af0efc1f3477d945e433c699877d063a0ab23bec15b0a3205f458487830efa1f048ab8f3111ae4afaa60d4ab061a2fe418694bf0c8e5302a62c43f26595306281948f193a1c845b054bf8bba173c5f84b0982163e445174485a6520c0416d881d1612198c24254b98d4e49eaa55c30d1ad5321664291dea9471774a2f5495a37e1092a44c64721fd517ea5587d6a71318a440b447f8f8211fa8a3c5dd0c8e4e248a38bcb0fc54d0e9a194aea7cb4f943374411849a10429f5c6470d0a4faaa27c5dd0b9e2edaa03c4bf094a27e29f6c66927cb1fdc5e5c7bd2071195e32b813317954e5e17182aca6ef0bbc8fe8e54a697195c9a54bcb8a3e2f2a9a5c133179543ce26f8ccc99df18a44624cd18f0a205a5e5d40709e52e863e2872521912d9e96a83d086e30b749da430d86e20a241868db4969b01b410a430d861a0dc46de4b09a8aa0b4a186c30d06e243cc584916917b249b2584cbdd05de3222432c5cf069e12f4a1647e18b9e0a1c4329038861b0c341b882e1055a042c0918bd90b9e35fc50b87e11aa91ae60169494861b191c1b886b9061a13e428b8b09169a43d43d08c8516cd0c3635c8371061a4ddc091815b19122f746cd944f05de173c342864721ea1fb43d087c11e62) (ReplayFast.packedGroup 6 0x32ea5f8c9d3094628021b2c111093e04345f88513035e1ccc98b82ad1ac605e45f482e701a60894171865b2526079c1b283e697e3043428981af262e05e45f480d30a76155c34b92b907d52fa61878bd3a5a60b9a5e8cfcd1c760e547e44b2b89324a3424948d78c9e364a466c65118992316289836122f611c421d88c50d2e060c1f748c58a26155c0c1912107cd21f602a887c8e6706bc0bb93168d7345f41d64657817e02f418744e38aba1712088c10d036e0444091810d1c66138c352927b25c21ae432b88c50e6622ca462c1110246043427186a524f61ae432b92e10a26136c462810d1c661cce31f938505ee19bc23f88010aba1d3c64b8e5517e51ae6088810d09c61a9493d92e10a261a74091913902c62334719865706e206d40bc91150e6622cc238863f08760d1c029938526ca0ef491381e705ca3974011911b0af61f143a7938505ee1ae40a18169193a395418b8bf11c362682399c1110246138c32b810d0d4a49ec970851309b61ccc462d45d08dd1cce0868e330d4a49ec1b8863f270a0bdca3a8c9d0c8e36c45fc8d3309fe4dda32bc10d0d4a49ec09182ad0cae22cc31f93650b6a0b8a271c1110246043471985130f461ccca3a88d709c622cc238834700a6044c0f388c527ca44cc1b08b2b289217bc6ee8c9717e60a0c4414b2b9a4a368c5f48c911b0e13fc17791d0918b11c4333869d118a17b246bc7cd02211cce46b810d0222048c89c87cd06e2056c2898ddf18d22f444598471085a0d1c79887bb0f8a1efc8ab874f0e66438c5d58c6123b22caa399cc7f1ffe2f4c3998dac97a32f440864c6991ae043408881230a2631a42388361226531a6086811111ae2f4626d913291af044409187cd021a0dc4289869d0bda138c23888c586c21702271c11102460ab408684db09c51f3608687cd0d421fc609193968f9b048c89c81630d72043471985130d3a17b43e688b308e2155c21d836d0a76334c06981d128651f3609182ad021a195e26e82e2822334b408844298ca252aa151c1331f7d044615181111aca0434352927b21ee2fcc64b82ef284236aca39941a82230a8c0888429021a1a9493d865711ae173c342864705de1f343f884fd28361cfc1a792c5287a16ac65847f185de34443e6c5cf0a124faa32bc10d0d4a49ec32b8c808ed71ef44624429854604440868c6d1a9a2ef4352927b286e0bbc352927b0aba173c342864721ea1e8467e83b122a6085c176815b25ae13da1ffc6851ac90a8e3d18111054610a4a1087f107fe1f346958bef0ed6369a3e6cbd10f9a34c25e8cd0d17a20bbc9f543ffa8ea0ffc3b388d797aa1f345d647f19902325c32bc7cd18c510a6a3a82a3286e10a2151c6570fe24f9415147f18fe2235c6ee87f111ae2fdc3f888d70c8e043487a82ef0f4236bc82f941a91af235c1ffcbf328ea0ffa46bd475021a1d9c5ea8431285a0d1c33787f70f36235a3f8d3e5192d1f7e217914a8ecf0bbca518283042e4fcca444657a7ca3592214cbbd18da35a41ffc2ef0c8e4c921dac34702250c2e6a0864f0ef907661a887de8223076418592e102220ed41ff8bf11b5210c4696948f1a1e1d9a1ffc1d9061604447f083b583b20c2c6b58111a5c20434289853d02d24c2c35084d70bda18342da86210c2e0dcc2ab81b70a5a44e41dd817702f204441da9427215241447948f8b214642841ff80e300760f1404b91bf08510ed6a3a8cf718d232e46a38bb709fe0bbc1a6912682230434289930b0bda44e40ad85b506e60ed408684d70a261a8498585ed0cb6155c28e81b50c4216d43068e6d25c21ae429e9171043a490408882e72072085c0e887bb0f86089c8ab87c70f0a092c96894af25860ffc24c842d0fe2195c27e84f28fe311348289097203a428c7e7850901c6016c294c1930a510ed608686a109ae196c89c815b25c21ae48b89241093210b46778d4c861707641858d2d291e52fc323810d1ad60ed45f88c951b520bbc27e87f12836455c82fc34711af44e4289815b257e0ebc0bc83e6876b04342408d6b1b6210c41da430b821a39b416e810d0a260c2c17482e702f207440f38227003e014c06988d686170c2c0864d63836a05dc10e82ac861739b40da821c83b307641858d631bbe3f866d887cd1a65358e0ec830b1ad51dae17792ec86171dac89c8163021a144c98585ed0d7216d40a1837306163594a138d8f145231240998fb90d023f3a3b5c10d0a264c2c2f686b92272058c0a1830b0ed6358c6a087cd1a09358e89c815b021a144c98592e1086e33bca1087cd13ce358c60a430b8cba51ec18582dd05ae16a479f4d63886e056c9a5851d280650bc6584cef99fa438ca42879c8ed734446bb8d4d06a210bca108cef089907660ec8d2d0ed5352ea6c87f09a5b06dc0864aef8efe4d5a3b5c76b1bbd1e3e08684238d4a108a3b5c10d1b2a35ac21783b509031a9493d44238a261a721dacbf9193a0bbca4794bf0c8e04342898de1050636c427e90f50f6e1e843a3842302b6358a0ecc10d036e0762151cdab09fa35920ecc1d9021a144ca5a87a3054613f46b284fd0d26043428994b51ad231b45de828315de31b2151c1d90d260a8a158c76b0eed0a8e0868513296a36ac5ea8d4d190236bc14182a3199a3e143df9478854736bc5ea8c8105061a8428984e1239e067c0da853b01a6)) (q (ReplayFast.packedGroup 6 0x54be2328378a637137c98d552d885a18dc973950286fb17941be552b8d0a174428687b6955f2abc2818acc98f72b1c2838d9a94ef29dc283850118f554a617985070f6d549e2ea8612a92f177411b94970ae94dbe87685789cd3175473443d78bb60f5c9b7857aa42b4854a3b55258eb21d4aa91c0dd28ee0f1495b541b81c2506aa90c1d1291138562e78e14aa3f12fc4fd4d879b0e285aa8ec66105b118e62b085f10c71546e1a083beaa330b4c16b81a71f164dfc0a14be997d2428a983d30721ad545e11182eca4c300749305515809202b2a89c2ef0625544607581bcaa1f105c30a505187364142a86c51506d611a2a85cf2900654fce20593f2a933015c02c805d1c79039628b9498808301040725509a5de143c267805108d1541e21b91e0aa0b194433555038a2e11ba49ac4391269398e2018e62aa03036403954ff8a2a11c2a7ec6490a161eda46cc5c311b153ee1068fa8a9f309cc30354f780560ddaa7ac0f7026d53ce0ea921ca9e3199c2e054ef8b32190aa76c03500e153ae328864f180d539e00d94e6a9d306a40a354e7805e0ddaa72d00d056a418aa71c1d504d208128e6c0fd239a05020d0c1030341538607581c2a9bf489ca6dc2db29ab013c15654c1801a004c407449b84ce47ec24d54b7867652f2a59c0fd028952be0d3814686070c0c173920b065950c625f9430a613147c98454ab87e6109aa53c50f0d4a39327d1c50b021e11525ddc5d50c8e3e8c316862b2291264ea538999096e264a4d0cbbb17b612e44d054a7898a12fc5d954a38a2a0fbaa4cd0d308d1524e2f78aa4a553191428682f125514a3e94785c4a913014c855503d8c8e40f2a42c06105d2040c019478b849e1e2aa41c221021951ee2f185eb053d487e071921e8db7015c36d547983ae08229d2c401274951de1fd833507053d2e0818f4a8dcb00dc372547386461a7292bc19524ad1d963bf8764a8cf404c15a9066a8bf037c0395455a31a08020fbc1f70b2550de331891ca0d741ac2c790628c0b033406585e50c0944968928114a283140c25b9140a867177423f54318a16511aa17ce590b1e3a22a16c661275905c61788170a39f14448e74f9987ea3e627b1c4fb1ec50bfe0c782fe87fb14741fe4c95814a3252271c5cf09c5508e2e794aea7c31454a6a4aa3957a2a8a7b8c5051ee1468607e8f469feb01649f0481380b246821f4c0591fe90f9e1f4869b07cd01be2c7881300dd506e1cd803900e13dd63239430852b191c7ba428f852a0a3c06a541589fe1cfa89ec051227a049a021c04300f5504e3de857aa8230a1c87f54038a12504a1bac05106e94fce1338eb6a7d73df4746814b1f7d4eee06780d10c0d0fb6044808f07d94e5e09e8e70a70b04f424c5377827a0b5a160c2c10c85039607280aa919712cc26388caa5db078c9764fdb8a0a3f6a9b2c10103114d5e05f922ca69700cc0b282e8a64b10fc1a24d978cc6365a97fc17729194bce1638642a5db17843c752e586d60fba96bc43d21f94b0e1af843b08dd496632f9258a573022c04682eca52702e406181c2a157023c855527d82ca04640c451ab8a06151a8cac0ef03850a76069829c808f011c03c41a18342050a8a5c27f0429451e0679194853b030414e4f81807a3e02893c31d05d1416629b936ca0533afc816820d20b93ad68148eb5041a4162855c33b00650ff61fe90aaa1ef4e7440f50f58b86086a865c3410771430616b82d3034e050a665d37d1e52332a85bc2ef218142a67469047041a404a850c0bd228d425e1378206a0bf09cc30550538c8a4aa281cd0cb05a13ffe27684949fc339fc827839120a53e0e9d983ba9b47368c7c14fcda1fa04641564fc98bbe08da7e3d49929252f668d58bd89f170b5c7bcc1050c853ca633192589cbb04640194e1b891a121c32147198c8a1c626f5cbdd17aa147c5e4400380b6000a6d6ce91029e3f0a6d4cd190762366a6d3c9371ef2249a393c51721a600cc08d846a896b12d439394a6896b33ac6b584b51b81368e7e3814b1d3132ce85b8cb29b0f28346b1c51f140534d60c3869c9a5702949a44d258cba0b4a687c51326153436080864299df3ebc15a9004992b14649574be98d0241c24ffc64f0c9a362a181c30324f927de28992c0897b283425e8ccc93d75084a1b476793d6129425f89f68903005c012805f06f60eb21b2cd2d021a12040868111093e1d9c462836506e217023b3c1110ece2fa44ff47678f4604444ff8c7f192a12fca3a8a2d097e26fc3b38cd389fa283264acd6918da0a0c177903928be1f1410b874f28ed27fe1b287a3192a0442399c733094a12fc4ff49eb93d612cc69a4c95893e043464a8bf9093e043464a948f0c8e32746f08d6b05de36c427e8dea992b1a848b84365821a12041b24c7f977a12fc4d14c6198c212ec25f89d498c332f426389f497d3359425f8a28975f157487749e9975e2fa425d84c713d12fa65d78cbd097e27125d7c4a5095e32f23e6c7cd094a12fc4ca47cd975e12cc4c947339a7612cc4f84365821a04443e6836518d21ccc15682e3021a06bc5f493171ac60b9c11280d302f2144c32d929303ce014c1f34bf198c231fc5f84c91992228a425e84a71985324669d89f1096232e2634cc6918fe27542518a0298ff12f42538cc898d332f46a084b113e9318669f89f30962) (q (ReplayFast.packedGroup 6 0x9b4765801b017e099c7669587230e0abc17f814700de55ec76f82711d9209b476581c92b3e006c1338ecd00b6040c76382731da210447318083020a03c401695a302c21c14381872d016e3d6420082291dba079c248926aab4701bcabd8edf04e23b241338ecd2b3e016c2088e6302063b1c04195a3100e1b62ad1c06f2af63b7c139826d1da23b2c00d80bf04e23b240e4959f222637fc069802f005a1ca43aa8f59043e08a40f383bf0ae6161c76b8ed3066a0ec41c8803906ad561e1069586ab4301bcabd8edf04e23b2402d81031d8e099c76684111cc6034c041959f005e1c548dc83fb2b4555ee03795a11d9a098c764805b1cc6040c76380832b3e569cabd95ab0db1569e03795a11d9a098476582631d920724069959f005e1ca410f85c32b470efc76b55a1ab423b247678105005a0b0cad18208ab43559476a4e6380de034c05f81031d8e00840138191031e3b74768911b222a3c141378edf1bfe3b347648ed524323b62037ced52b4e3b7cad7802700420bfc03780d52b423b24acf80d7222a4d047a48e631bfd569e03795a71da20414851905eab5f3b54013802105fe01bc06a95a71da2568476495af1dbe55947668ecf057e0c6c32b55afab423b2403781052146182430e8ecd041a5582037c1032b5601bc176558d880e3b5a037d5a71da2563476782bf00dd56361f895a11d92016c0818ec70106567c05b87032b5e3b7c76a95651d9a00b4ac655af81e2102c2048edd1f1a3b5aad6ced907ea3b52ad5d58f1db156a62c78ed4ab4f040c17b82e8ab430ce4ad055a385fe051c32f94eeab3f568c76f959f0b3a567c12595a5805a081aad1d59f049600b4102825f1da2559cacf55a1805a0812acfcec904aa3b2c1278ecd04b63b4417288a0ab3b10241df559b85fe050aaccc1431d89565e0e78ec8ab2b170c7655593a8923662ab9c3f904be46e2ab7c4030b1e0e12a2fc20d28bd4bce08292f2aa9b0bfc1f0425984b2065c768956f04ca0bfc37142598806096404295732a9a163cac9554d810a0964201957300ba563c36f918d0dc21d8c1ca82ff0e820e1c76284731eca3b24aa68146aae70174ac786df231a1b843b1839505fe162c3f98741070e004c7628473028e0abc1009572a1eb096487a55939eca3b22ac8c77b0849563e070956085ff0bfc76a558d8472089a17fc2ff2b19441e03880070709202e1c692768de7441c6ff42ff9db20fd417f8ec9222a06640cf819d1bfe3b1c76e8ed101c211ec40542ffab1e44543798edf1d8a0bfc6ff521d839e4872ac7c0cf1d9e0b0c720558d83363b12881c50f08dd0bfe767805905fe038476c474188f60e1a17fc19d1da2097c0cf8edd080a066476380830316033c05b86e10e821d1488185fd0b16082c7b482af05fe3b2a881c0cf0c1a440c766860f1db100360068ecb0712162c7b4558b8b163d92ac4c2af0409561e8898dfeab0b08140168144ab07162c76c82691d9602141318ecd04e23b7c02c824b01c60fe43079264801f064c02c82b5027646e48e28715001e080209dc009001604eaac0c26f2ac63b22922c60f248955fe0a08ec4aafb11cc23d8148aaf70fe476c55799d92469c7675577872a3b62abac08504ae46e2ab9cecf05863b22998d137266155c60d48142a9e702fc0608608849b092c126824f04a63b2c76494f31dbd55be18d8ece82930524762556d833a1b8aab5c3251d9d55a607080729e930e541c9838d1bfe3b6c8888ed28fb309b4204860a8303558c76481cf01c61da43ba87d90eba1f6c201805d072a10ac0c0858b1ed23cfc765826f1e923b440c98ec504120ce61618ece83030e5420187f323e60e1c0c08ed70a4a0ce476e472f84b2086c39785f8a77309849dc551b880e546aab3c2bd1d9d478e04291e2aacb3b64ab1d2192ac344546ff521981c6097410683951cc5201e1fa8ed88823038c76c41a588223b440c781931d8e3b147a581b503491046203905e8673062c30780e307ea0ce41c2875d0ef2487c21583c10a7a52f40d2802f1d8e063c0c68ed11d8a0b240a04339865e4482115c06f1d9d060600682530c1e038c1fa805d0dc246b43bd8745085617ec282833506620ce400980e307ea01746f68def0ba20f543b687710f8e1fb42e4822b082101be0c592410206051c763818f1da20c7432b821c80cb100c2c781c9010a097402d806f070a08343ad87610eba3b348c68807055e019490c91b880cb01940c080f12481486674d8ec70316063c0a38ed101de0872861d2190939428e2cd90c29d4755847518395214555861c683911d71557e156955d809e049aaadc99b2ab3177c4ef55578bba176c5d64d4f8bb626424d0c4bf098a353a2cac55b0b29264e4c989a0aaab14641f2555393c23e227cbd5531f2e0f1c76c555387960f0c76b55518b4216f2aa7c05306f5409e06c9026aa9b0abc40354ab878652aaaa5d1bf084d0fa68d283e900220e0aaa4c2ed03460b9a523c2ef05e2291a1ecc3d9296d33d6285850d19e9551e1d880931e65551621c943aaa871cd411955418832151aa9fc42f094a113aa9cc5e72a7154f6218810f089d54ee00c802903cd4c863529320aa7314541b583ecaa6f0d9c49a55358a1e136c980553389b622ca9c0c647270120162ec8804a0970224046904a9eef052c7bb5531818602e40e185132541) (ReplayFast.packedGroup 6 0x21c19a8f49001e1b7c36b91b9231a1afc3ae83832afa11d41578edb1eb24a946ff400f801a0bfc0ca8ec5222a003c6ff94770ec21d8c8c686c9020e3d62084d58f04de09a41388ed11d963b7c0c980852ae5041e157814080fb3b6c1cb91a7121e3b441618ec5236a11e40c983e880df386c0a1401584e216749c1400f801a0bfc93a400d9daa201c76c8109001e3b7c0e5800d1dba56ac00a81071d923b540378ec500b2567c0108027222a4fcc7a48dff1d9a497403e87610ec64634364957b025e01d203eced5020e3b247a480270042003c76f800d1dba4fcc7668109222a37fc3c5858b00de3b14acf8059002a01f4ad581cb24ba0bfc20580d528ee069476b4109801e3b7c0838ec9001a3b740108027222a4fcc6ff820d1d99003e03e800d1dba00840848ecd1db200540378ec5020e3b24ad5959f1daa163c0078ed1004e3adc19080ef1e92101c14e82a51e563b5c30687610fb608e4aca85f882133b5408395651d9101f600a81071d923b540378ec52b3e56ac03e8edf0b1e003c76882651d9a560476c407d802a041c764806f1d8a567c078827304da3b447658193056a485a00ad5ab1daa01bc76284791db611cc0838ec9001a3b740108027002a064c76891150a9e0bf46ff8edf00fa3b6490c8ecd1d6e0c849cf407d81a63cd200ac1071d923b5400a8ed100fa09941398ecd2aca3b7a03ec47302c201bc76281071d9201f47678133055e00547688ed508f23b6c02c959f05fe46e4361813b0212568410686f28213041c76481091d8e567c8f19586827707cc1bf80750de501f676a806f1d8a11e476d8473001a3b7409d82fd1dbd005676a806f1d8a11e476d8473020e3b2402c959f01e20ad409d8edf039646e436c88130d861c541c4837f070200547ac86f2802b041c764806f1d8a0164078801b03da0054033807d1bfd0e260378ec52b3e03c4409805923721c543ae81071d923b540ff820100260e1403686f2827704ec0838ec91daa01bc76280592b3e163c0b091b90eba1c54ab282011d9a004c1c28ed9072a03b46ff4161801a3b74010802705fe021c76b84072142035209dc00d1dba0bfc069853a820f041c09d806f1d8a09bc76881932b0504ee0068edd020e09a476580852b3e098c766841100de3b141378ed10326034c078802d05fe484c396410782123b1c083802d040a081c2cc82a6801b00b409d8ec9001a09bcac4800d00de3b140ca8ed508f60424763959f01e256ac8e280852b0d00367688ed501e201bc762816124ae1bd43b186ef02763b240ca847b00b2567cad591c52aea00320b0c13b1d920abc0378ec5032a00b41049583040904ee0378ec502760ad40b08ed082773b541c48edf0b1e01bc762819508f6567c07895ab027647120b0c1611d9a3b541c48edf0b1e108417f82af07c23b3a210ced500de3b14078826104ca3b2c76882b50de2495a1c4c1611d9a01bc76281951daa11ec0848ec72b3e03c417f95ab0396471415a8ed1064203bc0b281ba839700bc1c44161aac210440378ec5032a3b5423d959f005e08340b0858f1dbe072c1c4c0872b3a3b5a0e5c06f1d8a567c0ca8ecf1daa11ec07891a5238a46d415782b51da20c749314161a57a53041c441099daa01bc76280592b3e020c0c681611d92042476684210822162c0e58edd08f6100437087630e820e241c580130662203c769820d008e37fa0e5c02702123b340e5802105fe104423e80d500de056c3a146f3a39237fa084c1091dbe008401382ff04ce56ac8ff847d82123b7c0378ec5031a020c76a80592b3e0fc4204840b0dc23b5c76e8ed90ec61bca210c1091dbe01bc762818d01063b5402c959f1d9a104423e86e10ec61084204840b1dae3b7476c86f3866a11ec7a4838288430bfc0848edf1d9a072c0138021084111f676681cb02123b7c010802705fe0fc4210d39d01a90bf62058f34839710440848edf02c23b240378ec51daa09cc1368ed11d960ad44039232821305847648ed505fa04240b08ec900de3b141328ed1056a56ac0e54109ab563b540b08ec902120bf6ab28ecc821301bc76281611d92072c76782b51da20424aa641cb9daa100c0378ec5031a567c04180590dc21d8c36f918d02c23b242c780f1102607fc100956500263b341c2838b00da1bca084ced508060584764858f00de056c762818d01060164acf80f11bda37bc1578109085a56ac36f86e1102647140ff918d0ec611f4ab282010026072c1c2871d1699058601682fd02c210442108ecc82c3056c17e8e63005a3e34134826f1d963b440b092329f1b0bf4ad24e639daa01bc010802705fe0fc420184011dbe3b7413880d50e87042422090a085fb00b417e826f2ace081217ed5ab0b163b442ce8edf1cc63b542018ed500de3b14041818d01e2567c8e284791db611ec76e80590dbe1d0c36c86ff05fa3e340ae52339daa01bc7628083031a03c4acf91c508f23b6c23d8edd00b21b7c3a186d90dfe49fc9248f8d82d20c449194e639daa3b7c201806f1d8a063404180592b3e03c4017802d05fe0abc7318ecd0822081436c86e101a61bfc3b183bf1dae0cd47c6838924263b72ad0c3e11d99561e1728eca9eb33d64039557b841a517c7acc00503f11bc637888d09cc7098c01695888e5b47140b0c2af041101be76a806f2af63b7c1388ec92b42)))) (q (q (ReplayFast.packedGroup 6 0x541a062c063018904ee21c950c82630bcc2ef93d882130d84a7f4075885e0d44284844c80e70d1c2bd406985de3dd2032caaf0a16141c6a940158066434c1ae9502802717ac086400f8bd634aa006c3f7032e1b5a005c2731df5001611c829e8007003c0778ecd049a56b4005957900d2003c05d91151bfe0034001934100ca1afc0378ed3000a1c6c38a8763002602140438ecb2a423b5a009d1151bfe003c9a080d700ae46e400a8ed5072a496c17e400580d2003c00991151bfe000c9a080650d7e00140058ecf063a46d40fc82af24c5001688a8dff000a0522032c00b222a37fc0098ec5000601a400780d700ae466c09886d700ca06348c381088007002c001831d1d9d000e0398ecd00d2002c0098ec5001e44546ff8131000606340ca8ec71dba4d0403a86bf23363b5490c8edf1d620abc8c3958680eb003c9a080d7222a37fc03a8f491da9000e0398ecd00d2004c762800f01ae44546ff80570dae46e48c280030d7e1c54002807503f60dfc76a4131810a020c084cecb05ca3b1a039c0ef001d01a600791151bfe083409d400b801e04ec03991151bfe002c10695970261002e00780d7222a37fc02b80131d8a3b440c9800b23721c5436b86bf02123b2415a86c72af63b64034814985fa3b52084c073001e02fc720400b80e63b440098ec5001e02fc05d800d010a021c0058ecb1dae0744a448ed30262042435f919b029239047644149856a07e2098c00f017e44546ff820d040a3b22084c00f222a37fc037934080e73b440398ec9021204c4769800d010a3b2c0ea80871dae003c05d94888263003c098813b81de3b32098c109010e3b5c0428ecb001e4d0409d875902623da209dd1151bfe0e6c00780c10eea3da42ce85990cc23b7c321921f0782432a084c0131d8a064c00780d7017e44546ff805723721d7476c81091da63cfc098ced50b16041a084c00f017602e40068ecf058a03160e7933080e70abc0098ec51da2064c00780d7222a37fc9a080ef1d9a083476a8395018a0004005919128bd004e00780ef1daa04ec23980730d7e1d640988ecd02123b2412791151bfe08348cd800d1db20fd41c1801303f20abc9204131a22a55dc6ff4073801a0bfc0a091151bfe3b340848ec9041a04ec239800f01ae02ec05c800d055e198c0988edd091e122c76d839700e600e489193311da504c612791151bfe0834007840126823d2417e957b000e4a7438d4109801a0bfc19c814080fb162c1c3400f801e3b52037c039073655a2032c2af001a0bfc097957e802b003417f847302625662007ced9002a0194764824f222a37fc106841105fe4864007839507ea3b7c357858b00de3b2c046826d01aa0184762807d1032031602b86d723721b6c92e86bf0e2a001403a813303f101f60c9807d1da101be0328ec9222a37fc00a820d049e0fd420883950d5e162c90c8edf001e01bc82f8ed080fb003417f818d032a3b1c76e92550c36185c34e817b02cd01be0328ec9039202141fa91151bfe0e5400a824f041a104402b800d05fe01bc8dc925d0e2a11cc0a481f880df0fd488a8dff072a00540328ec9049e083400682ff03263b1403781f90e36466c35f945f000e050c239929c80df064c1154065802a44546ff8065049609c476f8ed907f2183c76a818100de162c2fe406fa22a37fc00a841100ca092c1388edf04d23b2c76c8ed504ee01bc1fc808505fe3b3c03e86810b7a16fc2f0881f0c4a15540e1406f80ca073c0628063001a3b5403781d70b3e4cc2037ced3222a37fc767806504e23b7c1c58ed907f2034c02b8331075a01bc48782c31d8a04243ae838308e611ec79a8edc80df44546ff8057001a0bfc2c585990fe601bc3ae81091d89075e031800d1d9e073c48782c52661019676c8015222a37fc76a83f51e7e162c2ce8edf04a6183c0c085fc802b3b341938ed503ae44546ff82ff1db2563c1ca83f500ca3b5c8f9875d0ef20054765808d2416480c76481ed0636183421386ed13c107b60308ec5222a37fc12c86b704b607b212cc19303d9005612c801484570abc1158ec4802b019476b8ed5222a37fc76c8395064e0bfc1c48ec904c64e0c00a9203054a16ac46c8ede8713085c0eb91151bfe47cc3ad87290392479c76f82e721ea09948f84065864e0194ab5831b054a09941734149855e0ad40a4431b85fe38749054259842e3b3c18d82e680cb0c9c17f808f24063b2476a81d71d9e019414b91510636008c00b80611da2079c76282b50b460b6c45240658c3a3b7c76c86210c461a7488a8dff27723b2c12c8edd1d9e0fd41ca958f03ae0bfc1ec8ed306624acc03291b50a92070a193ced503ae44546ff80d307e20c9c1f0956b23ce0a9476f8ed90c1a0e247648f650b56168c1f48ed7080e3b7412c93b91d950fa688a8dff072a563c17f91f30eba1de421594ab084e14f476983c106e6145c0e0438984520fc488a8dff04723b2c12c81c907110f86ab5829c87033d948bf85a329bd0c9e069838105420a74310832687030914069838087131cbc76e85c32b190e0634e8623054a0c9e1938ece85fb0e54ab441ed86423b420ebd56b23ce3b7cac595a91d91072e90d8b5a834b075c10341618ed21ce209dc00d2b35041e1fa838d2401003e76a8ec9049e0174ac783f10182003417f95631dbe10242058ed71dba) (q (ReplayFast.packedGroup 6 0x1dce25591c68edf10bc32792f88c3f008c00b81e68c33187c30c869c8ed30bcc1788b7a81f3096407c88468e873a841e28e9e8e5b3ba47e546f38de61cb4593474181ba00d495b91f28e73007401681268e5f02fc942472d96461bcc1a58b188e3b047c08c88208deb014493946f3912e2c8a08bc449022d0bf617e83f527d11bc6027804b03111bbe1a893d48ddb040497846dba44a417c17346c7a65a534235bc69f22ed15162ed85d11b99115e07f8166883f03fc0cc816687a7039c1e8c049015105b628a816d07a2107c22b83d3076236c42698d7687a714540b6841f08ae143c1e98d951b8213446758415225e0eec7ca88371d650f4e231850f07a5115e69984d31a09107e0b684630a2a143c24f841f1a2234cc68c84370a3e279ca6e8c15229a1e343d89308883f143c1e8816d083e115c1d885451b82150c517454589be33542a189d488af43cc6d8441f88e6118c287838b09d60f4e15682e1037d0f460b685150a1e127c6de8d2f1b56377c26f84d319ca28a46c784150a3e10dc2a287af0f621e6c3c691df229a056c62493e7037d05b622b85150a1e13e40b68dbd1a5e36ac514849f07a21ebc3d887bd0ff239bc62490df1b1e134467291731baa4dfca56855926ea37321e8c49f1a864c2467284d11b1d05b632286b728ea118c28a84f9093e05b41e986c70cde1fe41e88d230b9e107a363c49f0cd2143c28a8da928ea0f4c6888645093e1ffc3fc87b5261234142688cb107a2348c2ae85cf28990f4628a947509f20f4439f81e329150f4e1d88a0d0762174428785151b52191423184f9093e0f4c61891d319020bc49888fdb0dd90f4e1d884f90ba2143c28a8da90ca239bca2387f70ffe1b1c3de87b51b42151c2ae8f5a82db143c28a86b702da0f4c2e8947509f2127c36d8cd509a235fc32794470a1e0bcc5ee81e327da36d236dd4750d6e05b4287851507a6174423184f9093e1b6c37784d120a60bc41798c791792474c0f18c2d219e3612377c49f08c617443778651181a474c9548c5a8ddf13e4a2382f31732078c9f68cdc8ddb33342688d768db717443278f630db64fb46d046db8d8e3f6a1e9cd111a3232c42688f631a0905b6a3a851502da0f4c2e7948b03c6348a1e9c50f0a2a346423184f9093e0f4c691855d289a107e24f8651182a414c17891d318c50f4e28a84f907a2511c328864f287a3054682856726fd0f4628a82f303c62eb20b6c64528ea118c27c849f0ba20f4420a816d07a6368420f86c785e61abe0f18bd487a3174428784f90d321a6c1e884171b7e1abc6da855d069a4dd43dd87c30f8e1dcc2e283d50bde024c3128bdd052e4aa464446af8a1e0f4420b8dbf0ba2168c6dc86db0c9a13e4179944687a317441e843d38ba21aba1e8c50f09f21b1c1e883d3069a024c6da86db83c62f72363c6450ede1dc43fc87ed05e232248e98d0a82db51d427c849f082a174432286db07a605b431786c70cd105b62e8841f02da151c3d690e28db71dc43d985468d6f2b7428786b715c614545508ac707622b3c36d8a9509a23d8c55d46db8d6e2b8c287851515422b3c27c849f082a19bc363d2ab0ffd1ade28a8aa1158e0ec42878acf09f2127c26f84d3152a529455d46af869a15749b893748c470bbc11b828304fe2d7a2fed4410af517e625b94468b8f39dc822839b2081170e28a94b48b3f178c35290e68a930ab4341810b093e115223ec5cf20791136335828723b510861a88114882318cc87743f18d320fba1f4d30503c204f401942ff862a1d3c286869484070bfc1018d9a87c319bc0a986f90ffd0f662ee857706934fec3e242038c96193c6bb8651186219346d28349298a18b41019351124e24ac5068b491b42531432081d31b56173c1ec806d199a13549cb933108fe210c25f8d4c87b336845a48dab1e9e1f1439285cf03a624ac493821507b233342d584d51b5e4e5c140803303c22f521eccda1098e11fa101c64d1b4a28342cc8da10ca230c43268da5040624ac3278d77124e18b49bf8f291a9a00cc25f81e128662f521a4c64d1b4a0d240f48b49141a169c66684c700da19bc3fe872304210d263268da50ace192c2d042ff9b361944618892b0c9a36943278d77124e192c17f8daf1b5628341a48d4d097e19bc3fb87bd071236847c292108713159c6654349899e10e49779509263a047441a42ff8c1a1944618864f1aee17bc31692ad1b56173450682ff199a0d2416d8c8116920a1c30987e30fca1f3c3fc85c70cde085c25f8d4d25de38cca0643498c9a3694506859d0c96249c3278d770ca230c43268da51256135431682d32236124c21c8d4d0b4e12fc23f8da085ff283426385cd0c9a36943288c310c9e35dc2f7864b0cde1ff435d861305fe0b6c640828716910bfe13b838b0b3a0b5c5a4922305fe42a219cc2db23a60cb4169804f1ecd0c9e19d83be84e3142c138431b8506544a17fc48721450b1626a849484e3043c80042598692096425f84c51a6d09a604784071d05098e34b832c84b30d246be8349097234fa115c22b142a27cc2508a00849b4fac1268f4302a238da126c14f029a387a115c22b280e27b2115c4b720f90816897853883f73f8c761814b1f4907e6067820683db0a5c19641d79d460e6c75641d5833206f20c0c5d50ab618449af8574829313fc2e883b116ce) (ReplayFast.packedGroup 6 0xaac02f91c71c56212406480bb0376473c0bc8e13007605a445c80cb002e1b8c8e2828504fe0254367871500c63994143888927ae079c35a894304f60b8c2dc895f055e162c8d2820105ee073496f869108fd473e43b93370556212448180cb01921b8c8e2888927ae02ec0dd851303123b7417651c79092240c43b88710556032c06486e3238a018c3d3820d02963d7a8e2c06100be3a048dbd4bb1ee5240e42488770196032403082ab0dc6240c8db91c182a2053c7a051b780c2017c9e049039092008c43b8871266e0aac9de801727ae032405d81bb0a2622e4143888903ce1ad4481895f0b5a0b749ee4903917221c41438849096612fc9ed8c851205222643888b904fe0a1c2d881e311111e9e031806129f63eca293c5f11e85114643585270f4e1d7493b8383086611428cdc123231d4496031805f27a639927b6c64d0b9a17c43694e558d0e505242bc50d09fe215a720c5e91a1d269623d8fb291fb01847b98f4108f23db247dc5db1c8122762d884809133176c2ad912490ef21dc4244881a8ce3efa43bd1b712d221dc15780c9017606ec156817701960c3c1744877819202ec0dd81c30a26470499b805f10ee13547238551075a1a742c1848121f2433243bc0c9017606ec15681830216070c8e091b71172018c030887705a24eb4a1682f70c96220425f84b311ed220633487f710021dfc3a783151caa1a4434988810cda54fc486488191fa22049ff81e311f521de8cd889d11362694334842f0fee20043bf874f2a7e11442848347113242742cf88771c4e229a8e0d337019202ec030805f038606ec26d8123049946de9ef91b69f8b018c0308fc4a36f46dc99b51bf8cb21a0a8dbc0cb0b6a02ec15288b90192018c030830f12c222ac438828726b53f16a728fc49c9b143c72651b58a1e155a5e5c5cf179546a62e685f10c2140a627082de8acb018c02f90288ac7158c2b251a580c60184a8e82e2a33b0144a65519b8c9e194444e51918b0e17023d5d4190f56184a8c7c51708e14636285810f2a7d461e1bf9042a30b0f143f444e39e624c4c271516d8116463a77bc081010e3bda872d0e508ad45ae5fb827f193545667388258a2830ec4a15513f84fe0a1c5fa512d8c8e19246ac4f5b8c9e3d6a87ac3f3078a10948df8098a1e7021404080871e1543ae26d90e78a1e11c2867d0d308dd365e19890ce84b3365ca85422b84b208aa82bc47908ee415a870d09b208d433e02e8403236d42be23a8fba9fab0bc49364ee986824cb2396cee90e5a3b9c1e58fd4a13b17ac886509ba08611e47d74b0f87ea0fe41f990ae95eb2d7457a8283161d05ae01d816b26793dde1fc860f085518e60cf85568437193431c41c98392095410d4c2b9eee3a12491c08d1245305e04190e0935f11dc75649a78a3e33224d2c9a5182e26bc25289a6982f129c25f8c2a934b269460b84b3183d41f61fc9244a08b35ac25c8dc0a07b44b47564f09810a0204784485990b24834a3b417182e2141c97a50378a120d449e38420a0034b1c8714bab975634842ef8be4975717742ed8baa894752fc5f285d31b950e86251913f0eca0e8270ac6471c293f8e2ea8aae9fb7130ca2b4fcb883218527a2c4b710d5006600c94f69c4338840a78f449f4b198c8ce93049f1b10e498e4f858a0e46a27b3c03b01b6204212dc25b143a173c513425b8baa173450d425784b6095c7fe4f5b8ca230b27acc5152505052628f841502913d263278d769e8717648ea4d0b8bb6342a79ac4fd2a7905b628b816c9e570b84a984f2989fe541a2cac64d0b293c961fc921e86cb15cc1b241118ae60442462c4db11893bee28392c890b30fec42c4d2b8a1e34aa405c3f510153b7e29e82029dbb08f48b54edb8a2a532276cc51526353b5e2f1929a9dab0364a764ed3806a5402768c47527493b3e35091ce87a7060c1e9441f82ee107a766c4392a113b2e331938e8c4f1a1c3134ec98b9e4562464c5df11913b1e2ed91c0901317644044a0ba5b6282a2b5c5d90ad52fc64f48bf09d8b14149744eb38b9e4d0a758c04f22d93ab60c694f49d4709b49694ea18c7e0b5a74ec19724c9075e0eb8ea3072e0e4c1c78ea083af075c74e839d07323aaa74ed09b073e3a720ebc1d7213920fe41f90789d3f143c26e86a10aad3a0e2f3836307c9398e352940884df09bc1054e418a0a0d4425b93069c67131491091749c3f49343374e1d8a0a55023c6c4d30f1937fe2f2929e8d5b43e408645658ab615943564def82660f826f6c517126936a63279140840b067c1024349869224ca6a1ce51093134de97685bc905312e44144d2b89ba11aa082c4dd028603f408288b28da71b4c3354d0b8a12505a138c64904e132fe09984a71e9932d632f843909252d9e08792f8969b0bcc2ec873e964f12cc1514b2385e25042557c2f10e7d1af6285810f0d7a54fa4f6c1331dc5075e0eb90b083db1a9c0f649e78f7a1dfc2bb868f2361278681b8f25045a412246ccdd91bc217c46ef48a5a072050211bc2f3012614348758236912f350425f8a02906b32cc65f8cb513da12c469b481980a254ba407c49901fa2caa0d2c2d505ae09bc0d24807a9c60b9c176826f0fe7068c18747e58b0616ea3edc43b25ad1eb62ad84208f1b10e497d846900a20ddc017833f092612640d4937f02811e2e35182e126a9))) (q (ReplayFast.packedGroup 6 0x339218fccc9096627520ecccbb03b2336a0c0c419030101d6210862900e90b7e71390db1e850af61118519014a0af419e8341255d0af600b934b00660b949b241cd8bc64432064c19902ee06ea05dc2bd29c5018e1ae917880c30c84ab6405f802e047c72e405581fa050a012cf790285008e3a18e0a802f073401282e100aa237c01293df0046009400b805f09c240a40e680250d464d546d3405f839a009435193550b5a018c9e8901280474cdc02f80231091017e01293df1155008e09980250b5a254c438806300c220ba010c3912035005e00b849f004a0b7c28e8e4700420ab449b80c90176212425c84ad037a048c47b4021804a0b840e64017839a0094170849f039a00943518021002e008c80f86830c7e18f432c81b7055a049c287931d0d3a161c0f3831f048a18148848849123a0734012849f22de017c4378889114d017e030909b00be183c83c84791f79017e030805f1b5911462838bba86ab0cc41aa4243896637ba07cc62b0c6a4be2066c5e7248500960128870819741ec809858f211d009699b8849019a1144012893701f212ac23980cb090213c4273889f00c204cc7df82430e2913c606480bb103512063b987ff0f6a1fd43c484ab0a3e10dc8ba914d1b52213c28b889a819b114423980f9004a24dc0e680cd0192018c030805f108e22a409989250a66147c7228fc11f5608341928fb488a325a407c80cb004a24dc424891d1156194473787f70ffe1dfc3cd87b508a2147472384d1120e249c2628f3510ba14644798ec71292078c2d888910ad62582228c4c509f2450c8ba885d0a32145c4798907124e10c440b83c309e103e60e682db275a50dc4b481cd05b650b48e980cb004a24dc255810b12a645cc3fb877f1d52241c231846708a1032e01280cb276e03e2228c05f0759032e06585b1063d032e07c8451055611bc0e680cb0b0a219a065c6410c7e018c06585b888a303e4031836705560e9418f846b0b7218fc32080cb8b4203340658606863f07343538017004638bc0f340f9804a0c7c07c80cd019214dc90788ab039a018c03082db1d424df207cc025019a032407c84e70a72369c0e68565064a423218fc849039a005c01189690ca2241c493866d02160ab4194869d0b0a0c74173823f03cd04be18f869c8153178c9754025839a1aa401280a91c5e179499085110aa62272054c0250b62187a012c1cd004a0b6c01281cd0d5202a4097869d0bd21142097c1cd004a008400b850f0a26049c8e940a9839a1aa400b80230152079c097869c88a350b42dc4025804a22aa13dc4bf021e40da097c05f0b0e154c1d640a9802e008c92840259092009428e80a9093e135426d89690ca243643fa8789123a1f7c48340a9815200940e6812f0176017c0db854b0a6a0eb41a3858308a222e448d89110ca209ec335445180be0eb42c181cd002e008c373848084f743b446e40a9825e0734030805f026602a409781cd0966257c19284b3094e2414099827b055605449de820d11f909ee0e686a90a1e1a742e5806300c2017c7188de71c6a07cc1408951111a169c15582470bd6251487581b71c2e3804478834710ae4d7442d4025825e073435480251c8e114413d891a8e2b018402f87a71c85114672381cd00c2017c48e84b3026602a672183250f4d0096097849f09aa136c22890d90fee1dfc01288f7039a06dc4298f351219009624f90d90fee1dfc26d84d5039a1aa400b802302660e940db87150d3a1b9c06680bb00c2009400b80a88e2b033405d8061004a005c28880a987721c54054872c88a31354097891b0266136c48281cd00c60184010801710ee11440db885b024e23960878f3c90ef136c48281cd00c2017c0108017036e216c093810f1c2d114626d8905039a0184106824305563d040db810f10b5090e19281cc825f032c05d806300c2017c47284d51092153c097891b02663e9c71b820d1f5e0a8412183a5213a3b8c7de8fb9079623c2097c49f21b21fdc3bf84db09aa0e2c0e680cb0176018c030805f025e04cc7d38e37041a0e947d781b71f7a3ee41508243213a3b8c1e58714825f1ffc37c87f70efe14f403088f711ce21dc09784511f760ad4481412f825e054a43bc1cd021e06dc42944518a7a0734010801708a221dc7bf4903839a3f1419093aa91cf018c030805f1f4e403472c9015025e052c228c40108a123964248969039a1aa4030805f0042005c1268889036e049c287869d117254143fb87bd0b0a017c48888dd068e0eb246ecf31122922e628795371c4616e2444c1cd002e018402f824d004206dc35481270a1e1a74031802302663e9c71b820d075a43841b3824503cd21de0db812684f707340db885b00c2008400b8e4d120a211c093810f197d073643b81cd0d0225a443b81cd0d0209ec8d282f7093e015445c866f10021d3c18b88df117221c4143827b0b56258243ec2872a4d21460f185c084f709ec06480bb03751c5647288e7231a214213dc27b0e2a032405d86b503851c5630f827b10ee21c40e68681093e015445c85b111ba19bc400874f03c6476443e427b92a6258445c8871050e21dc0e6868112d23db44ac41cd909221c443b88b90196032405d801700464cdc9eb8903055606ec37191c5050e22240f386b5238e07342d68d0f129e181489241cd9206008c43b8871266e) (q (ReplayFast.packedGroup 6 0x1441bd521783c24bda595c65f0872134459552138c8644dc22f8374a42347c4421520f8b3e2492906c9bd18d650c4540520ba5720ab408e8936a40735442838aaaa403356c2858ad498f70aaca22857a983331ec27d8501159d299e28091d094c7298c28584fd14cd298e60c850114c547fe2788c32a3eb389c5de51f39a7604cc4f8516da8d245b42868d14a3e30da41ad8ca7103654ca8f7cf5b23a1473e23491cf08e1479e32f8439101e4c0a8e7c43b194d46b626d88b3164d15ae1a3856a97df2b6c1798bee99070b8c15681db190532fe4838b2699071c7465f4ac995920bc464145218a1e4712144c5210511438628b91ce99db27bc285897c93af275c2598cec9eff0474684c43b108d1f6e09187db2a0533e64de8b2718ed33d60db87f0996b00bc0a248b3828a52cc21e88b2984f134465a4b258b964a0445a4285850a46b251dd0e10a1a342251ccb25147213fc51d4b258a1a14045924a5594aa33d47bf4a9d984e2aac2848a9c984f142c2868cf6953f2a7c67c49a9984e12cc4d449ad985212cc4d651e39f6e053c7424cf999f2143455651e189a24c0a8eac2e72a920c3a6a2c2e905ce058ca4180d4985f50a467984ff1a89306e6178c1aa39f048c64251c78862478286dc5811a192aa66ad84bf143d29f66af84bf1449295667a8aa894a7294c86d8a7a941f283c52a82ef14f9283e17882f316fd26864d08a0ea38b197c2688439101e32128d2cc3b096e30828d1c05f0559298653085070a1a303a74eccfd156214245504cfd8a16143467e4c3f85e20bbc52e4bd3880a3a725b6cbd316d2173c5b64bd38ba6177461f47f397a61fcc89c518f8ba637328b9c2ad23125572530ca610a0a29a28b6d469159545661a88c62a2a31a1456e514d98be143453d409b82ca22340c482ed01361554191939f10dd450e9128fc4a24b039c124511b8cbe10e4267880f25dd420628b8123258642042355101a2022e242e88b92a203174c2ef8caaa1fb141c54a4b9186ba335454a9529173115962b28b910ba63362876c5eb2501438655f84ff1531436e1798b7c9a1314046844b95a1b633842e98b94a1b717342ec8b92953f142c2848a9ea1af033c1828bd2985f13f461750d381fa55c2868c46d002e143c27550cf9a1a049a7e6c4411f9942ae40d8468a13b289c2e9899ea1371a146ea5081887a211a838c0cf017a0a82814c68516b5406e8688af286df290c1788b10813b0dbc04e91129f9b198c9c24fc5a79e09227dcc11d108d3eae423856910e13e3628f8db89bcf453c6864d399bce547c69c4a5385de0bc45294f7f8a122a6a507ca0f096e27ba7bcc35b0e4d3d0e018801f03cd3d068d082d09e7b0b6ca6f82d29e3f536c0f34f1b9cde0b5a782c46d02da11ba75bc2f12a5515162a28d229d63336caaf4ea183420ba2737c2bf23de050a6f7c6410ada11ac653c1251bdd181e653860719b11c5638a82e88e170bc43854ca78c0e17446534e5d898e332244bc897094a12cc4fa47eb8fd635fc2628a028fd712ac3f54e4786024ad49f34e2385b64ed2700d55f0e7204f445c42378bbe08da6f7c11d0065379e25984a513dd36b61748da983420b626d3c6851b99336e07e82d699973e2c8604cc185e253f265fc6ed28752a2e21f88a8924f03fc0934925924e24945454b67897e2d9a651c3510af529c62878a7097770d1c5d0c4cf1f1929c62678556948f0bcc7ba49ed8cd21ff467287818b9e1e022b5c5190ad525a69c38f2892c3191c8fa495fa9ce005a4accba11265240e48187de92a7024c4f649519bfe04324a7c50723a12526029881a928b23c489c47998f3213da4a1c7bb0f8e508a49bc439115124be40d846a924f14042868ca2924b13fc543492388de247621e843b1237078448ac1db0065116628a864327c611641f24911a9ce229a486c59d0b2e5462483c19b028d241606080d1037521662778858878f0f1c48283c507863c6a482d06f07963c72011c023125e0f0c1e58e0e878f3c7c84083c720e1005628b80a50312059495081e103b60052481c49f11fb048c8c788b300a64dea47dccdb139612cc66048f789663282479c6410b4123c68c4816691cf24cc13f8ba0802f005c86748df802e248a46ec01722d922e600b915884b3005c12c48ab802e3ac23edc0170fb50e2600b838884d3005c13443e9802e0fa2376c0170dd9208600b88209153005ca6b471d802e1c72363c0170d8d229e00b9330913f005ca44400b802e002a00ac0170029227600b92e29137005c93440e5802e0392147c017051d0c0e00b83029123005c9f9488d802e4d2a444c017215521de00b8fcc90e3005c6654727802e1c9a437c0172669219e00b920a90bb005c75b485b802e3c1214cc0170531215e00b91a290a7005c96e484f802e446a424c01722a1211e00b90fc905f005c88040d5802e0352019c0170065206e00b90d28fbf1ad408847a782b653643dd4773850e1d0e17883188e2b068416a42ff85e20bfa373ca4714e20bcc5b94629a2160d9230fc4fd0a12328a303c5db0b9e32aa302c2bf295d0456284835111f618b4317934f022917a668590d68b070d1c4364481897e12022b5c0a5192a06241d7947c8acb17742e78b928a7312fc13845338f7e18dc2bb44f18ca24742271c3b109c5120668592a282eb024c0ba435d8d0a) (ReplayFast.packedGroup 6 0x476443c8b6f10ee0a1c7b6801f16d6169c5b1807900da39da44ac8a929022252454c8a925da2db2454d2ed112b1a149da8b7105de112c60d905290f701ac600444b8ba64f92214c287189908269f28afc83ef2be46608a3283eb2bec9328a3282eb078c035866f0fee1ef47a78c4080d7194433488010e9e05d403581f5155e26fc0fb897f05e24ec44c541f78ca219a4400874f131247644cf41f580d607d40fb8aaf0ca219a4400874f04120a1c3a18e2514b90826328866910021d3c7138af683ef07d4035842902ea199c1718aaf16fa0a7c32886690ffe1be43fc866705c619140df81f7089616fc1048281208e472473b806d18b508265b9911b00da08245bc444b8d0a28d45738b4d0a022c1a0fbc50f0ca219a43fe87cb09b60d9ca9b88b3263a46b42d38fbf085a07dc63a41f580d610a433382e3155e2df443d81f500d605d4557829f0852194433488010e9e1ff4391866705c6112c5af889522d61d0a44aca9114b201b48a5444b8a1e136ca9b9047235a112c59e487b80d606fa3eec5672a8907d60358175155e1f7421486510cd21ffc37c868515022e0c9328c87241a2c3433382e303ea315c0368abf18ee0826099815683eb143c26d9537116633e2035c4290ca219a4400874f00d607d410481e31c4e268a104c06b137d07d60358175145901ae21481750ca219a4400874f0ffa1aec3e5866705c621ec10485cd155e0a7c0fa82872832184c82385f3111601ac2d38e27112a2ccc5cc406b8b7e25541c583ab074a39dc821904100d6365a445c2fb062d07d60ba8aaf053e21ec10492690852199c17181f50b7e222c82384e910ea2c2a0faca3f10f608245578175053e199c17181f509aa411c445c28315ed07d61c5842910f6082455785a70ca219a43fe86bb03ea149c5ab41f595da07d4578420990f628fc934842902ea199c1718aaf116e0824445856712ca20bc0f292591151222e14f86670b7e13548b59046841305d4934887b155e22dc14f84290cce0b8c10485a709d2411c65f844b84fe2f1a104c66702ea16fc0ba926910f62abc45b88bd053e10a4342866705c608242e9827f130e411c6c983a5026641047d7844b29663daa104c88b178e2fac43b813303e600c40178209028a3e9a45ec29f0cce0b8c5dc8d3d055a09fc09994b31f5d22de3428b3715e6406c4c384fd168d21ee51f9269085205d432886690ffa1f2c33382e3155e0a7c64d8b11283222dc4dd85bf10f60a0445e8c5b166721dc036801f00f239da43dc66705c621ec585c877005e007c54549bb89aa169c823828116fd22de33388b70b4e13a44dd48b798ea22dc5bf813310ee0a0465a8fae955f078c2144a3f8852078c08649bba4ba411c1408b7892fb01b4746442982ea194433487f90d0a191493b8429161628fc12d897d137633b45574a3f8ca219a4400874f0fee1a146338dd10b9a322c5998cc1147d319e32886690fee1dfc6338a7a961710a493b928f02ea2c2c328866910021d3c6e88b5519170a1c3a18ad49617194433487fd0f9645346468b0b2832322a8a6c9bb0cce0b8c8a68c73235a53c28a6c5210b8131f60ed91a2801f146405281e124fa21b400781db11111c262f0932116f905d60ba870903c631f433382e316f931f60ba8709037e17849904b7d83be0ab413581e5124d2afe97784cf23863a32384d2ed02e90bfe0b294c282eb199c171842924ee0bfc9478a530ca219a43fb8709055a167c89c804f0216056c41d82e705ee4b7c5298a7b16fa45340ba8c5e85ff49dc3288667085219a43fb877f05c6179463e928f26421914156859f03c2042c09380ff05d20bdc17f886b157e2a9e17892de85ff1a14553943505fe33ca947d277037d4a168c094e305cd31f62f286510cd21fdc3bf8a7b137606fc9908c6798ce3cd463e5277885249a493b5283841a40fa93fc86d1112003a93bc66705c60ab408586510cd21fdc93ac77f1ab621ac6d052698cce1fc2932c50720a5497633382e3197d46a6513810f15b54366328866910021d3c6ee8e2717e503e6087850b01f253f25c1c5d30b9a2e0a67ec50109fe2a82395c5cd155d1c66558859f19f90dfe51d84f08567370c1bf8cd884370bc41778a4a83ef19442b085f10e320acc2c941f5826643643ff86f90ffa1aec3e586510ac207dc293821b0be246a42c981f504321cac12181570d8600dcab4525b85e20bbc5224a478ba654a22fac68516f229d46398a470a0231ba0fbc5610bea07da907d20f0f6d00560918014822b12dc08a46298a3218a20b5c0dd02d53dde0718f76882318ac2084381852e0e0210dc5cd04351f6e98c87daa1034c6484052578baa24ea77bc0831ded44b6322912c9db710ec76d52558a064b323c6c65b0f191bbe2ed86ee8263143409845f98a0617e283ec25320f949462e6928e86074ae418142fd872a0bf208bc03f022d11f6342847c88231a242084741878a1d02372c1510dc9493617594849d9314247645249a9660ab2919cbb505de319a5bacb75246612cc922c97105e626323b4c76914f148ce5bc82f314e92dd617782f112de12cc5264a73a46629cc1798b74a4670bbc1788a48987f30fc54282f3170d29fe9198b8105e629fa919c2ef05e2295a479c63f11e548962f29320a4432b541788c8ea43f0d64886521b814601441f75219a26e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a144c68971248a174c53389b6865f127c840431385e20bbc4b741ef82ea07ba144c2892a5614044ed428992f639544ba417580f21944342806b093e199c25984c7098a0a240ba83130a1e0cbc09d953722021fc4373892523a10cbe03580790966131c262828902ea0c4c328866b10021d3c3fb86670c8a0cbc5c682ef0fe22a24a958e271942167c662432f80d601e425984c7098a0a240ba83130ca219ac400874f0ff21a1424f86452a6a0d9c98e8101087616c49348b75065e174c8e8837f0a02389c6b9437f90aa211a197c685177e29345e385010e550c4e328866b0fee1a1424f8645062604eca54832f171e3294177810d2a562a32197c3672a6e37b427c84f105e20bbc52843138d0a2f0417785d3021a47441978ab282eb0a2403584c5098e12cc03c86510d0a05d428783132a6e316a189c6510cce19145bc8c5318de16c463b866b0ff21fc453a8501169905d63428b7b02ea174c27c85170ed24742144c06b098e01e432886850cce191433587f70f7a1fc4144831317420d1c7988a5306fe159490794f086ff294c93c92e114761eda189c2890cce01ac3f88651062619ac400874f0fee12cc03c8b75299e19145e18ab52a56389c680859f1b050a26333806b0fe21944189866b0fee131426384b300f21914144837f0aca2e421bfc68524f24b841bf8a531a2647fa1bfc6510cd61fdc3428e61068e24d427c806909e20bc452842898d0a01ac5e08289156601a4197c5011ad90c4e03584c5098e12cc03c8651093e199c322866b0fee1ef418987f10bea2e841a38f31191d0c4e62a8c7124f2459c62e87692a5629e217dc35109c50be64bb84a512f107de4da84b7137101e60f1807903df533c50f407983c601ac03c84bf03dd01e60f182f90a1e0bec32880790cd61fdc3de82f90c8a07dc178952b06262e8493c83471e62348a189c06b0966533c6c241f78ca219ac3fb87bd00d60be425981f70d0a0c4c1978ba124f20d1c9e48f3106fd0cbe3be8ab48627194433587f70f7a0be40fb83130d2201ac25981f70ca22ebc55a407983c60be4287807905f7180ca7840798ca207dc03584b305f201e433587f70f7a1914197952b05f62e8493c83471e62317a17dc06b0966194463985cf05f50cbe33587f70f7a1a4417d831397420d1c798922085f72ebc639407994ea01e453d42f980d60be425f84c51aa90be603584c5098e12cc0fb81e319aa194434282f905f649e49e684f109f2344ca21893485f71df46bc42f98d222ebc56442858ba22eba12dc9d9095e2702104c979095e25ca0fbc1e3041207dc35a825b268a287a104c6510cce01ac3f881e30efa26820fbc1e303eb01ac25f86670fe207bea678d5a83d712fc636417598e254dc62a407997763982035c06b189201ac514806b0ca219a4400874f02ea07ac53f807903de0bdc33382e303ea07dc38490d883ef05d40df41f58cce0b8c15682e7009e20ea0f7caa70626290413f8a5683d701e40ba865100d6199c17182ad03c2042c0f5812701fe0ba417b8aa7155619b456041eb82ea07840ed81e3257207ac40d81bf242253c20f5c5e5264206fa0bac66705c605d49da81eb00f2194433488010e9e01ac0869285055a44e40fa810b1d360a7c0f782ef041207dc13f8cee84132cd43368b4483df2edc3368bce83d705d4328806b0cce0b8c9da81ef03d507de85b9453062507be08882ad021619b46ce41eb8222355a0bac1e300d601e433382e303ee07ac93481ef1aca05d410485d51b99082603581f71bb905d65ad8651014a17ac0ba8209014a17ac95c81db2346487ca7842098ca236ec14391e483df194433487f90c8a22d417c86510cd21fdc6b28d0b1a5d07ae007866705c601ac328866903ee1a449da80790d2620043a787fd0e4608245a9893f127a34746ab89411b920a1c35982ad1116106c20781db0216017c226821525f20cbc0f581ef00ce10d48cb42098d261a4432886690fee1ef433382e304120ab408585770c6e4be2104c06b0ca219a43fb82090d2201e4400874f0fea1e243fe87230f7a199c17188ff1202358467b82ad03c20a1c35981db00be222c86486d3041e085420d840f082e15ec2bb832f1aba07ac0f780670c6e320c7fa8d97090634ea0fbc06b0bca1ad493481f71b9a176c69780a505f636f492a84311b5507de93481f700d61ad42f2860d00f2194414280a505f605d46de42fb80d63592142c6510cd21fe4322844b050a0be668e8e551b390a16328866910021d3c3ff87b50fee08246858d1511da23ac7cf88290a060c642a382fb05f20fdc9b982848897191467b8e551a8d082659a8d0b165107de33382e300d6194433487f70f7a1a443499269055a042c6b281f70cda15dc6ce41f78fee1dfc0358637089e35920fac5e1084505d62fc863524a901e664b806b80d626c4035817500f221ec33788010e9e07d458181f704fe1d0c53741f7948a1dcc5b741f590f619bc400874f00d605d403c820903ea4764035817500f221ec33382e3041207d433787ff0df21fdc92d8645148a54ac5b28b7d10f214541b581e503be005c08581590b6201b45b141f58bc219bc3fb925b0d0a2b942e981f5264207da104c66f10021d3c5b6820910ee09fc225874314d521de9f28b6880f305d4035866705c621ec33788010e9e2c0c454829f112a) (ReplayFast.packedGroup 6 0xab48b9804f024e03fc176823f0aa64b021d1c2e10a9216ea1bfc06d0745019641a837f05b60b8438c87b100ca1e8c3b98a2f15c61d945b047b1906a331c5498cbb13a6302c9ac810f27e11dce50a8acd169e1dcc9ac810f00da1e1c37d815480cb01944f98d531a7e307c59c841d290d1e8e5008d7d15721d9459f4719906a2d746738a2b15be36446b3806d021e4fd49ac437f8e320dfc675871906fe139441a9087083a3702095c5eb02550dfe41a84e50d460dfa38ccde1106a139435186830cb20ab438c8ce88ee728540998c388def4f141c68e868607022404783e6815b325c18180ac8c2b0ab4027910e8607377c17085ad0d464d543b9849f0b661a0c31f82ad009e45bc48792490dee45ec08e8a291b1e12b430a850f263a4b041ad85ed0c72076c0dc80c706051bde92486f71452129c6c7477385c21a8c9aa877322de49247df8a29189204cc6c747738b5a137c2d982e1055a013c0938101229e19d432147698266183a37bcc1d0dee47cc7d346f7983a2cd40f98d5c8c230e447fc40ad992e18446ef849f05c21a8c80f86831922196439585bb0d060ab4092863f0b0e078ca868f95015a44bc1dd81d7078e32aa308cc970516377a1d1c50b082e0e8a145cddd0d460b84145837f8d061964244908f114616ec159c5871f2a39f2145cce505c21a8c1bf9177056618448e994db0cba116c08e846322461a7437b85851e3e08a488585bb22da1b1c7a3828b12611bde59281e30ed118565088c371b6e2d2c4198d7a8c231a8c1bf82b30dee2c943088dbd0a0e2b72308c2b31b7a0dfc3b9822905c21a8c8bb924905660a2e20e82052392151c3d787b321123ef4745879b0d7601640ca86110c2a101406f82531b0e245c036828a8ee70b841bf82ad2272435c08e81668def19d417086f706fd1da62e5928128c51bde156857f0a67116c321437f85660b841bf86750a6627c46a88cb9166a10742a387b10dee472c7ed453385c214cc2a4c1e316f914ce2a48ce484e3175432482f3169a14cc138454985661a8c17085491b662d4c50d8ad30ecb1074036810f23561ee40ac454986fe17541a7915f0a910ace35182e105661a0c32c82ad0e323392395c2e10d461a0c32c863f0a1e4c743f2869c8e3341ec8e185bb1d1a161c83942b385c239b426e87190566311c5138d6115b6363467091a90a1610bc099844f0f0e1bec0aa806d16b1183e7e18fbd0c1e3eba159c2e11cda137438c92490e561d941598cf7183a32e48f984171f790ace39582e11cda1d9426e8a9d0ed20acc35183a18aa65272159cd1d1b023364159841706960e823b4c5730b751d9628885bb0bce4b02395c2e11cda137438c92490e5627c460e8cb923e62cd403691c91c6d1cae2d284dd0e562a7445a87651436347466c8ad316a6105c03683a28ecb0b8426e872b153a509c2d284dd06e639b45f487651a06105c6614765a2be4092395c51105c2169426e86a3221645ca38cc2e123a61974aaf8739020203f48eb82d70c86166484b4709821e19b62ad903687470d2c08783a30eca11522facd490a022ab21b5c8cb107212bc41841ddaa720dac28a85e725860fbc025801703ba029c06083bf228915ae525850d1735148628886a51cc63b5c31c91b28a07143c35c847089e3268c2598bc889c736142598a1e8957131c25789fa8907340425989de889b113428684ff149d11365248501173d112e542850b18d910d651e8501168507de0fb84c5097e3192098c3470261103e21786ee876b2e9c5db8bc528062e4a1bfd2030a06142c5654313a5c2167c3d142ff811a022481d42898696336210dc86b102e042c2b54209911a0bfc01941f58d0a291a0bac223013b0bb4aa4845680f343ac0ed91f080d701e4514807900d612fc6b2809d00d6131426380791b7a33945d083470a1e49e429095371a5e37549d78dcc813b01ac2598d8f00f301e44d8807900d612fc610817500d6131426384b300f2127c04e81f50412086c28795371819086e09d868514d230245308c0f05e20d9c2e891e723a2193461a4209898e12cc3428a65180e0bc461185010b6226b42e691ee83eb2ff45fd8bff03df143ca9b409d82ea01ac26284c7096601e424f8c0103de02746068ba1068e191493c85210fde19ac73087f714d63adc608409d8d0a30cc534809d0b9e0bc427c8e1523a20d1c32691e7186907be2598a6503de140461141ef85e226a42e7868523dd05d603584bf24d201e4610409d9866309460485cf238a24d41da8c3480f302740ba80790d0a07bc4fa89a305de174c66984f083df26fc04ec17500f201ac25f809d03de07d45de85d304361a1432891d10cd620043a7871923ea35a20fac6510cd620043a784bf098a2ecc8ec8b30813b01ac25f84c702ea32f40f7806b00f205d425f865103ea2ef42e9868505de474424f89eb0bce0d8c04e83ac83df01ac25f8c6d02eb01e4328868500d6127c322817503de49a41bf83130cd61fdc3fc82090276103c14484f0881f174c2e889908413194433587f70626127c322840f041254ac12d95392a1a0dac7bf94fe881f194433587f70ff20c4c342849f0c8a0d9c20785d309e213e42349301020210ec1449539108d103e328866b0fee0c4c342864512de26544cb952b095614044c8899909e2167c2e6909c86ff49a40ba80790ca2)) (q (ReplayFast.packedGroup 6 0x117471780650c0a23aca28945c88bb16f428a845d11d25172475c00b05c20aac302806511da13ac287860311d611ba476c00b05564ae403293a108da10f448d88eba272435c86e48e9a1462a92302c00b0c0a0b840ef85c0917b04cc5a04605801622f430248cb93a2270420c89c8917b0b848c8483f9d2a0e3474b472b90364342302c00b05564ae417080650b8207943b9881b09d611b22cdc1a105a115362a68604882b1054509841713b916462cd8e588953435c4a243818c2e5542131cbd10952098a183c53b0aad098e2c88e3c840b14c40eb8380838b014c1bb400b80160ab420f9138801701940e2922500160e8a0e2c00b03c616ec074c2970bca07b40ce90f70379002e03280e9011e07143548205052e17940f693b30372002c40f420583c2076c04781550676206c98e84dd10a10716074806503b6078404781550676206c1029179225e0eea074c1e103b6019407481c52666206c2f290a3103d07160f1806504c60714395426383c61cac13188bd0bd61a5c03281e103c6539c0ed801910361b1c41f82a309d60c1c9b54415882a10744f2426381d2078c03288bd0d36098c0ce88cb11d237d42e048e9838a0192465c1e103b606f405c82a3103611a4321865909d522f6032931f040a078c395c5c10a671a8c8df420580ca14cc27540e9852e078c03285c10d461964341872b01d20a5c0f183e729e20f1c1028cb0916f249c17648a98a620e02451d013029e3e9a43bd1e91cf9215637b83c71961181683d90f11d19166e8068395202114a63028ea0881f013c86741359d4a04d475743818f724232145c05106f101967ca80650c1a0e0443b840f0b362fc414582db05560c7442a85e10bc6185c8c493ef06e605140eb9499250a4e4c0e882271076399c12588310a7a228c45488791d6a008c75c8e811c863a640438b0f01c614a2454cb19163e28dc58d8b151626157413d48a397e2274c4e589c3138253ac2f4485585160194207859b0702207c42a85bd03be45549c94895a25e20c4305487990f208348db48799ebe052c7d4485580ca0e0440f840f0b46428c8c48f430885200e1b981d68517019443b840f0b361a9c1c0832d055a2fc40278739076a079c0eb85a30fce0a2a2cdc2e110a9103e03281e303c2103c2de8aa50b36165c86782ad063a428c174819921b9103e03285e503c2078c43b83810d4e0b842d4832d0fce4bac15684f90216049c01780ff06f22a940eb905f273a0bb4204880305163b74648840f078e327c2538ca0881f272c4e289c3081e270243bc06509d21394170855310f221da445c3730ded21ee4e589c313823b1c4e348798d4e38ba1c0c065052e0c9419083810c2a0b4443b885517e222044d8824d009e1ce40f385a30afe1994867487789d221562d791729073414482d463d847a0bb22c6c04f2246190c455856903cd0ed62c38854851742a459040ada0d23f0415a901480cb3e54032402180421632032c83900ca0c4414585c103c603340569463153a3244a3a866f20a61fdc3bf83b50a930bcc56e428b90721aa414582e10d0618fc31e854922110a2e0328311093e0a2c27448559a0e0de241fd17f23020cb2032cf9500c920de017801f024d019641b82db00ca53c433384e917e2191434285870b0a078c41c80cd2582518c27c831d1eb619a43fb87f90efe1e6c174815b03ae1cfc41f8a9505e62e2c8c68b8c907f27044e38cf1138520e603294f103c6161c33384e903ae199c5f8866f0fee19145ca8b90906f01942a494f0906302fc06781bc8feb08e473947e5837a033c15047b9999a269c66a47b3997a33746588ec719990086010839b072a4062010c02120411ec601b803500051e8e7058e11071a38323c3ce79071a39ea254c39b07223f42102c065040a170425487738a1e1aa4a4e46f7907e1bdc4748e8a8e57119415644a98e561dcc26184a914011dce50a84b11af915362a68e8b07263a222a6c3970a991cae3b982db1f2a13ac39585c10f0e0aac0ee47879a2e20dc75c477389d63e5441b8e8c8e5728ac6c88c4b16ba04cc483915c840b0b843518205093e45c434192490cb20ab424491c30e5633a44518e911f86053c4ea472b855a470c2dd82b38b0e075a102c6a305c20acc10286830cb21224847837f914633a2183d2ad277606f2102c37f05c214cc2448ce91146332435182e1060e0cb410280ef212206f483f819b08f63f0a183c30705c249247e1820521221bee23d907e86ff137439542b38d460b841bf86830c7e18f4159910886ff0b841bf85338cb214ca1bfc2e106fd14ce95c82ad054614ca1d1c1e30b750dfe1568463264616142dd430785c2197418383091e7e3c6a151c56d0ade055665382ac80cb31a403283a309d205546638a931976274c08782a305b61e1c605813305563d32151ccbb13a62a4c08784e91efa0a8caaf80ff27cd0a8e4e98cc724920a8c605415580ca0e8c27481550df60b6c2e08a2f1ad61e1c6ca837f02661dca3c3c1b1028d1dce5b0915d23863d340878ae286ff03341bf46fb80ca0e8c2a485c086ff29b4580837f1825055603283a309d228ac56f8d911ace043c9ac87870df61dcc16d81548ee7359c5158adf021e3df45ae91c312f905566258b5d026601b40aa476599623b2466e4719826631121d1c6a905c20e8c32c85a50d06) (q (ReplayFast.packedGroup 6 0x1424a1240238c22008c0a5872c932f0d6c653499588ca261a4c7cd95145e04cc62746f58dea2fd42ea8be4930f20dc14546398c7206ea4c2c12511a925f609290aa8a5b14b42ea899a92f717542ee8a5892f30f1c690497781a64d1a4bac43f281525c66b491eb1ac925be1788a5a8bbf177c2ed85dd17350d2e4b7834b1ab1177e5da85df19e50d2e1a5834f1a4125be1a6834f19f525968f1906692931774aac493f8c8e19244f7493d85e60bbc54148d590364842461c647229122e646c9090911747746d04855897e275a424ceeb1f6608b47d6482f9b6234cc6e98ec71ad5207e2f88dc68fbb411451747398e7217642eb85d517451ce639c8be30bbe347a39cc5db0bba2ea2182c30505d11c5e296899e8deb17642ee8dce8b1b37046d8851f1b2915b625984c519fd14b62ec85dd14390ce628f8d0486071fbc335400b9f2a002a102c48705ad002e10281b7040a24f4181833903c6002a19cc6a71c5e0614156400b927a002c2e0820506061a8c87c916906e60ce4445808f01120f1c4614339840a002c2e08303127a196c63e802f003e10fc2dd88210c850c0e0868204852730ac7db4205840a1aa449e800b05260c0c33190e903c60ce4aaf86150882430a19cd21717410c0e10286a9127a0c0c196800b0526198ca6d91d306720b5c0e7856d212e159caa290ce8673002c33194db0c2a10e45d0937f224616040f3430380160a4c33182050d5224f419081b106060ce45d090e903c6485a181c66329b6474caaf90cf0c2a009c16b8f650ace3dec8b9852d051d0a4e10286a9127a002c7368293060625042c6856d0bca207a2c6d34d0aa6152c24a456d840a24f4149859f001651745d091728607081414986a9127a002c14b92b9036221244a0852d14e245cc4b2934c852725dc02792b9040a24f40058293129239b42df42939cda1702102c293127a25c4102429b80a60ed2102c293040a002c95c882f0cb649aa102c5bb127a002c149865b0d4645dc80f82050b4a25d415686f50e7207841818917127e15b4890829b24690a4e149858d03c60814005866329b6474c49e87dd24e60c0c45c458d80160a4ca6d91d3040a24f4331896f08720474891858d2a72079a14dc0e707cd0a4e3ee8205127a002c42a86a705260cb414d871705590a6e2f186a711aa1892149c93d0fba215410285e300160a6c29a829290ab4ae42df800b0fba24f4156804f0e72197c37684ed101d1f7610287dd0a2a02a42df47dd8a2a02a43ee800a881f17ac8fc4205881e1a8c005893d22ee08144bc832d225e20c40ce8857055a013c89e8127005e0ee442a49798d46002c8bb897b048a25e24bdc00b0d4645dc4ba85bb0b0a25e628d932292eb1a8c8bb85a522e51f763ee85c0881f24f415682050b7e002c32f8975040a17042b3840e92eb25d44bbc93d055925d608e81250016081495c89370b7d081649e820512e316a400586a70b5e45dc074917292df13b430a8e71219d22e62768e008e2f491c7ff429389da185424a42058e2e24f414b82050d4e45cc28d934c840b44bc49e82ad0e2e0a4c14d92b901aa066c00586a7024a047442e849508c64d341024717927a1a9c005871709da0ab4027846324164d342de47178d4e24f4196819d037a02e4897800b0e2e474ca6d88b9221e10e482c48b98cc60b5c0e788b89283491c15647178d4e24f4196819d225e002c1568717107344a424a439990720e641ce839f209d0e6673f83991cf120e641c8e80903f0ab4027800b103e16f42cb865f2416433a49ec93d12de4bb495c82e1001607940ef89410b7d218621c886092df24f417081b70b821a9c18e82e9021a05ec717493d864a24f24a2c2f301263f2249fc65f024e1bb407e849c927b002c95c8945127e16140ef81e505c203344a085bf106244bc49e493f928a16142c3857f03be079449f81b900160c7435492b905c2250496085350b7e154c7c18495264a49324a2c2e10b8216f495c800b128a24fc16d918924824a144b7483f92e220fc1c8839b213125c684a8e93072a424a4b7c00b05c216f432f85c10372430c3208381258214d44b2c553092925260ef89418ace245a49fd2b905c2002c418912f128207940ef857f0b0a245c49f4941a5720b8400585bd0b8225044a2c1db03c22a942cb891692834b4c9c9493f8b7e24f6305881e926326c40f98a24924f05b49814917a4b22a2c019441388263e241c88f8e920310041fb8eaa91ff32c439680230c22052c4ea48eb87360e54826412d825a38a2308cf972aa63e1a302c39b0c2111760178378840b24dc2de400b9f2a002c0db800b08ba0b8410293b509c911760058605040b002c10282e1055a11742c288c9830a4c8a22ec20505c214cc22e85ba917f23a41b9801924c2048c4a4846a840b081422e9190840b23ac22e820523a616142df88bf2342198419191d6917f474c995800a840b002c8cd81b7117e0814194800b11d60cdc0eb845d0016466c0db88bf11d6078c1558907119223b629887b91d7e3f7c0a58fa0919327044e889d313922614464898e91d711742e048e98a2e14641b94605836e13aa22ec6a708ba002c7178d2c88bb1174156818500151176005806582f6449a005c00b25720b8403282ab0c0a1172395cf5906ed18160ef858703ca1caa22ec00b0c0a1a9c170806511d6) (ReplayFast.packedGroup 6 0x386c1d64a8b88621bba4ebc9d70cc2391a544d20706592a0e3508e0894f729ec15681db03f129ee8c48a63a1821f9c79f82d5019e050a530c2ad023e046491390c083f307e484b8a5999b643020fcc2d505a607e402a4a5397c20dca51fc48724dd104e9fb8663147d04b6209812c94a34e341de41218a2e04848ce9502949f04841b49502946b190466548998c8e142444c436d80c61c9c1b6812108e128ce933837708d9277e69983511ad5264e28a83e492bb4ff407e90c0915f54941aa47cb811a0224124477d84460b9a39cc6612abe185408094ef27f90fa633181db055a20dc30a83e90e5b1f9c16b45fb823249fa2cac0cf01a2182a2c9c2730b4103967bc80e48a9315cc2bc857b0ab617544ef4451848601aa050c519014246ba194c51901424662121c0b1036e0ca40588a4f04850ca605881b7065211440f081db001602c412193b52632145c091881b002e32141a38f5b1cd219ac3fb87bd0a9231ea121c539065219bc3fb87bd1e9e090a2a4c5db1a610ca6058845121f20ca4195936903b6078404691a3005e49fa29cca352941114605881b708a1140e1b0919a88a3043405844358f7a3d3c6b2428d80c61c9a121ca591a5d05862ee88c2816301ac058800b02c217ac121862f0ca23d6c537927914c6308492191a50cde1fdc3bf844f021e26c2121c66b0fee1ef47a780b102c217ac005828d0a2a0d8493c83ed1246042c6248a290486363a146cadd1aca36ac91e8a2882c3058421a877d051910d6316862b0ca22dc461d8a6f14f6177428388c2851b058400580b1051a49e43f584350a922b746de84511bb910d6146945101610a362a48161051a10d420891d1157a2ac44a78d54886b1a24347872c851b19ac3fb877f0f7a058400586670ae62a8c2d58a33051a100e2ee89b6851b264c52e8bd51e6a268a0b0c00b01621aa40b086850b9e09ec3be862f0ca229bc53d8c210a7226c213dc3611c9a210c875951b23060f9a0b0c00b01621aa42b98bf315ba51846248a290bba0bcc20881611aca46241b092791c9a136c94690eb1b1e29445934161a86228a206fc4350a0e512a058c06b0ae602c406f869112b9037e2b9827b14c217542e7857300160c44281822901622cb460a8a530ca216ac3358d290ffa07cc2ad87230f96164c10782110b2a094c06f84030bf6058414645038ae602c413d850314e62a0a281c573016222bc53f85030ae61ce413d8a60915f02c413d88af1507555c53048af8d224ffc45740b1816201aa540cc9305e22b62530d439136d11fe61f89b681d316ac074428585e6230a058c27b050a11fc058862d0aba19ac5148a811bb911fe61d8a611b7902c62ed80b108fe194426289b0950313144e945498a922fca142c28514ff16ac00542858bb64ffc3f782851ba9257660a865121de1574697427b84f63054328877d1a5d22be5d282f31535140e55082f3175909ee13d806a8953136c281427b84f6194400585db016219ac2ae87f70f7a15ec1a884a903b607846b2895d11a909ee00584a903b6078445788d504f529ee53782f316e129e6554905294770bc454a49bb974226ec9bf445386a2114a3a4c6450e8e1d2451d87b694eb024c9b34a718a1a26da2b5c56b0a12142c5244a67834e299a536c409259d018e21d8062813700b404d49038b3e240a486c661121905c6178817094d7142c5b347998a021e62534c25f17a5299e73794ae8adf15bc6f748fda10223f215ec08d0579018613280608ddf14243774a659e6224ec6ea4a618aba50fa52dc281046d29666de81151ac9294e2ed85d51a61294620f9126936f10444db4a4f8d4e2542526c351069a32f2525c4d52619291e2ef84bf1293556c4a48d4e854b03bc15241a5827a0692522c0dd21e9280e50184b3095e2752501ce5d1405290632081a493af4ca49f38f6913ad28fe1809329103a166a4ebd2b105a123de298908d20f6421c74683950f71096e12d84c711ed21564eb8855094a276251ec3a50aad28ee3158e4a946b12dca6945e9967617a46af49d193a22dc22f4cc211ad227446b2427b94de30844d8827b097e18b42f449b7936e4742519cd5f1ab624cc5de49db93b62bd2515d13713e5287628688c2943700a40158570942b01dc0768248942744dcaa741c9a37a0722508c2f11f09276e89f8c99227e276a500cd211b3e0ec46e549fb8be21f82118c28104611b4e2ec86d29287250c7a749f584d6269c86e48f185da552447849f3a2463f5a4f8c6f12961245698c812312460da41ad891493df17c41d8925093cb36240f98c2893bf349c2ed8dc493b70a045c249d38ffe1ed470e49d1aa0a5004a0c49b98716002a44cc351113105560ed81548da70a0436948e583e604cc47248eb824a24da3c3cfe111d61e1a465cfdd0b9e447a1a5c50f137246d20ecc34b03b1189e1d88626882b105446549c58092049a4ddc55925cd166e2cd82e891f7177452444ab8cce12ac47d497d823a0494019913712f907ae0f589be9373428431c49b78c5a230a4b7c55b0b2517d62fa850b09fa2b0a38bc7170a1614045d84717949613f4527452d8a5a1c5a49ec93d12de2e124dac26b134e115a4b7c93d12dd26b62f189a986c2528a4d3c0cf044e55224cdc3511cbe1082396c66b0fee1cb48e849999d364c5c0d382e88e5b3dd42ea8bf68c23)))) (q (q (ReplayFast.packedGroup 6 0x1b0c41988792562449a0b5d229222a0f3c35285570a26398c914879d0cce183429e90a905561ec41e48f170772083478c905d07ee10ac3bc87770d861b3476a8879120a05ac17143b99cc61a942ab85130f3a14f430683c91e2e42a41558667205a3c0c1fb842b0ef21ddc36186cd1daa21e448283b905c50f267408e131d7e205c73242c78d4a155c2898e6324521e748da860d0a7a002c7ca866f0fee1ff43bf8723079a0aac3d883c9079e0b1c74082111c263afc40bc0db049e016c04083f708561dd460b86d71ca606549588e42858f1a942ab85131cc63e541e7879d079a0aac333860d0a7a3c5c40b820d1e3241741fb842b0ef21ddc36186cd1daa21e448287b302d74ac4163816b1fd9205e73186a50aae144c3ce8f171f2a0f3c1e682ab0cce183429e902d1e060fdc21587790eee1b0c3668ed510f224143d983b9a5620b1c7f3816b877205ac75a43cfa056416c1068eb887930d745898b15146e2c5c58292a9102e0f241e78f36879b0d748438f2121522c4c51b8b05079a4aa23d8c0031f423e6c7158f7307ee03743d8842b0ef21b0ca2f8f5f0e5e48724dec58706e50e3e23a838f1da21d7c3ca84ca8367141c2a340d5836603524d9c30105b6275a4cfd18f17cd25e6005806a920717646674371a2d20dc406193b491db0b7406148cfa96e155a445c66b0c9a337a419c7b100e11f7629c87dc905f34146948c1510662cb23efc87b20a91ece00582e28f3b039c9e74571a26e22aa1f8c69707e10a2622886610ae60a2408685ab12050a26091931903b62afc0f0881b068e0c3424f86430ab20a2227bd2b90d8d0a269b7866e850b4f8c2d041cd8ab6177414241af835e07342f180a10b6220ea0e6c1cd021907664458d84839b07640d785ab1ed216d441d804f008a014c00f81d10a2643ac0db86f1039a4b4c2b890cd02b6034c17182890cc62a3416c42898a261a949188dad0aae192c24f87df25c20a24919879d09ee2f323cec79d258a20ba27bd3a31b9a438c6914289985e51d48e8882e83b316c40d7c10d035e178c05092ed107506be97685131076013c0d781cd85ca27c20d7c83b00a6013c0ec854f21ce01140d781d70399076641d804b009e06dc0298513035e207473386f102b61ecc24f811103b2440c766863f1b5a23b20ecc49f03b230bca3a92e120a619bc9198bcd0fee10c43bf879b102e13dc69183b1051107660ec8a011b3e233c6ac48ed80d6498c4bc47b38d4a144c2ab41cd99d631843d941af8b5e043441d804f29ba012c0228053003607340d781411cce0ab434088ec91f31574871879d0f7e23e24c6c649280925d61b387da92a3136c0844333891e124489142b192a20ac419949738096091c0f348479a1a25d4423495187e60f0c40648dd848e27c22b7c87b20b90316062856f131921ee82b8fb508ea3ec22c9d39f29e648b4304456f850e09fc4cf436d86da0a1c1408b7686db2ee413f8c6a869712b42538d54860f0324a4640c5850209fc4de40c380160b8c06185a50556002c171834b01860c1c28b8f2b0cb219f4340869d061a15bc8cd843b087a014c1b68377018a20ec1f181890d5a0b9c74f81b50b26527c46e430780160b8c06186591442002c17186810cfa030c2d482ab069614a47ca83070d5a075c43d43079f2a075c6878513001625444bb819d060d2546173823f0bda0d9466e48ff848a0a7a1a5c00b05c61a0400581bf00160b8c33e834b00160b8c06182ab0a5223fc005872f0fe523fe2d28659156a002c4b981e124e63e5452888ed83ae23fa44cd4e90aad19e620f948c8ce7034c8fd40c380160b8c33980c305563caa061c6730186002c05c81ba8ce7002c1718a870ce61a7c155889917c219e46ff851728ba11c426e89508cf322643398a8700160b8c476867913661392476c67300160b8c44c8be1150e0dcc7ca81d70ce6002c1718899150e14a45f082ab1f2a19dc4d9887b906a23b443d49b38d6a46247a1844313e5226600582e30d0222624b9cedd279e02fc8ea489980160b8c3398a871132170c4e182ab1132439c472c00b037d2266543800b05c62264029867724e5226600581bf1f2a075c00589050e5e2a1c8ea8edd0ce6167c29482ab1f2a243c1718677077223944b989b305e222621dcc59f0771270ea7392610cee229a488c9111b4522661ae89cb1386273444c89c0922338840a8814d1c7123a666e8a4d196119ce54385ba86db014c0ed836d0cfe19e487c891086db23a445f836d21f219cc9394abf8a2e248a55ed1951573033c1524ab58d4243a222ec01b08b90ee69c683b895670b9c13291d4950f002c1718681150e002c0f182e315661a840864ab383c6002c08687f30a26155c0699230950f078c00581df05c619dc2bf89f50c8528d640d846c93132c7458282df15d1187e1ae8c9f1712314465686490c3e2012472c02318062c4c5438c9f1952239465049838c7e28d245cc4890a62163445c41a5855a013c0ef81a510e108de62c8237195d26064c489810506260a11bca93172e09fc11b4aaf8cba0ab40ef81f89557197453d45699ed2425c1734135826a3aea0d2c6410ad2198c0d28032840f04f454d8fa5040d04d609a83950736427a551d1251f892a6e3319376950719745414a918bb2400c66743eb91120faa475c11d11d52576330895c951b) (q (ReplayFast.packedGroup 6 0x404c451839f02a23d5c8d0924700ae063e2398ecb201e548c806405781e2011c006900b220a3964081901302a23d5c0bb8fe511464684923866308e603f41cf81691dfa00d402b900501024034a91900f02f610e42478587202a553c0c883c120fa4f8c80b417b811e22aa081c2ad02063e9c07881691dfa011c006900b220a396401a91a101fa0144239848d090e448c80685911112548c807410381e205a4023800d2016441472c814b1eae119477e8e59006a0e94806859102060fd42c3860d06e60f040224103874a396477e900d0b0e20642dd833b0b161d0480740f19dfa011c006900b220a396401a80f107160e9480988a302a2066c7ab81bd037646849238051221e14f435481ef0872198c3fd8361119e497c8078229148903c6023800d2016441472c810301e2228a081c047001a402c8828e590b0e26547ab814b1f4e03c60cd800b0375011606e954b012d0036023800d07160e6c9118e58801b3bf402280f1001a0184175400d84f2396402b83cb01ba02040309009001a08a495386d50d9a1dec40684270a7a183455e8103240e062c36c823904ad040e1958229254e1b2c8048279035a0a3c081825704be08ec80b869d26562244204817b1eae40548078df31fc9040e80480dd01021b5c0c9818f1f4e3f9408188a4801b018413c83cb01ba011c00681691f021b543bd84270c1a0a8413082e6801b018480482791cb2015c1e580dd0102011c11687750ef60cd41a982a104961b5c0068193031e40547d38f4b1fc90d4e13c80dd01020d4c80b825f0dae064c0c78fa725623f921a9c8910c32154c046433580c2402472c80570102011c903818b0dc2097c9439016845b2034213853d0c1a1f92078c0451cb23bf4802822d0eae011472c90051dfa03c4116c3cb0d9e1de43f48f25045208b42c1901681e3401472c8057079600f4040875d23963d5c02780f1201a3d5c19883f5070a0d5440583570ca61114239855b024e46844f381771f4e1f247f2818d20fa25ba078cf5700ae03c407e80ff1f4e3f940c6907d201a0cc41fa838506aa202c1ab86530ac625bc4f387c8808b011405b427987f20fdc80b8891202902de0239112812b00d402b80810e021c0c36186d1016e3b4c13c8094838b0f2ca4a8f8081d70e9c8e140b99cb20266a0d86bf0eb2202c80640478c7a07148099011070e402c02383532019011e19a80b90182026405f885d200a03ac72c80470b2e409a1c3c3350172030404c80bf10ba40140758e59008e0edc1c390268a4b0fcc80743b7817202640758e59038a404c05e88a302a23d5c02a80fd0922123c2b84335813240441e083c50796403ca5b900a838b026406080bd0a9e14da06bc47328ed026604c900d017a02fc0609011202a215c77e853f20260cd480780d707820f2c805833b0b0e0e940e24387845208b47fe80531081035e05e80bf0182215c77e80ef200a165c05e80bf0182404442b8efd01d6396401a805701de401429f901307ee011c06b87e90d9e1b543ae86c30ef63b4c213860d04fa2044292880b070e402c2c58587074a16ea19ad01101de401405e80bf0182215c77e80eb1cb20fdc0238335078a19e48c286cf0d961d743a894770a3e0eda33cc0bf0b2f08a411692d31ff90266808901507ee011c80680e71dfa03ac0778e59200a00d404c900f078a1b6c52282791fa502660758e5901de401404c901107ee011c06b8679084a1ddc36685970fd119e680880c107820f2c9cc900a8133405c33c808100ba40441fb804701ae030405e827704a63ddc3bb87750d9a1b5c0068c1701d606548048fe51cb21b6c7d38035201e040c04c83c10796050480582cd2196448c44f478b809a08f442046fb82a23d5a36dce59006a015c802808120220fdc02380d7078a2914212822d0eea3ff460b800d1fca0b94804467981de401231ec0e71df9011e1c590110b2240341c680472015182e8138597845208b42c1cea31ff9026604c822d05ca3ff22bac3f501c210943bc875d0d86441a215c28112b10f3e2d6800a879b160c2ba43c98cba0b749b18a7a845f176440288ef045d0ee628b812312450ed60b2863d24f908861108248865317ac194927e858f0c0499482c70cc6474c16d8f691e810b1e994830105b63da416942c585ba197400582c10b5a29ea160c78b00150ace84886fb1f85089e834906308ea419a0b5c5cd0bae32aa046c6a50aae089c04691710016144c33c948d055a4ac40cc80c321ba196c24b408d844e05ac0468cea844f1a942ab8513044e1cbc48285ab0c15089e3528e630362089c2d885b505b616ac88a91b5075a284c915866502820b12113d1150d4a155c28991b51cc616c4156804f024e48ac1d6416b8d4a46d4731838b02d63e54163416b87161a948da8f9503c607941da81d6811b05ac35285570a2646d430e808d001616c411380b11551089e35282db06020cb2046c6a50aae1a6c30e85131cc601ac0468aa305ce5524176940d11e24374156857f0581023635285570a260744136808d02d6199c8da822703c2241436d85ab0b2e245c5f8416b8c3a1a9473191b502d60e2c7ca82b3058f0e2c401416b8d4a398c8da82c70b6205ac5968b5516763b1c5a4416b8d4a155c2898e630d3648a43ce860d0a7a05ac88a90a9079e0f241558f171f063ad41f9842b0ef2) (ReplayFast.packedGroup 6 0x28141bd947309de0f6c807404d8092404c23b8129202214fc28e800d009901f68088049202614fc28e801b2016014401e800d221e3e9c23b804d892a27e200dc047009a025c80a80492026404400d8fa708ee003403e900c8037011c0cd87d30035025e8be8047033e404400dce59003606f203ed03d101501ee02383c107960f4477e4049a022001c0248059874a402a024c04900af45f472c4049808e006c0df81bd03320c1200dc00d02d2060c0244007807a003402380072016006c0218e5909ca11cc04c9010809b3f940bb81d480933d7477e401ba02600f441a8007201600342399011009202e2003c01b007a001c41a9012803700f42728007807a006c075800706ea0cfc015837309da196c42340079cb24044006900d08e63e6489580e1072a0fd40268051007a001c093876303061b2476a8efc803711cc806800d008e404c03d8e59072e006c1e080f7225640441fa80e1000e1d743b187790d92109476a853f1dfa40540c1819f00160702003c3c1201a014401e800d008e51dc1c1900f000e4c3c0388efd0d82015c3668fe5012e3ab40b4910f1f4d006e806803d001a0dd419d900f0036016203dc051008e01ea026c03d020203f4026807d2026126432d84b481ef00347cc901080fb013401e845d09da196c86d404d807a03f47d3900d00a201342729012809b011c23c8cc9072e013202bc1770016408a01ec03d201901260238042807b00f4024901320220034023839300fa11cc21c812b01fa03dc29f90152386067c02b92470922396477e81bd006a006c0b4818f02f6403a095c07d08e6404401e80471f4e04140218e58820b00347cc912b1d5a107c7f240f78092404c8088393007a00344e4407d8092404c8088393007a0174664403d8092404c8088445071601f407b900b201a017401e8efd201a03dc805838b0092404c8088445001a202c1d6875f0f2a132429f9015033e060ca8840f780fa0e2c0249013202211141b0835b07523964806805901e301740068ed50d8a1e5400d84c9201e14fca5e901480fb0124809800d008e11cc93c900d00fa37b4882835b1cb20f4c77e801b01930ef4807407d8092403493c84730716404c8088445001a011c1e88efd007a402c1d48e591f321e54264853f202a067c0de403d901600f41e588ae80bb11d423c901521a63e9a024d011088a011c232900b00fa01241e0805d016f435472c405d80ba003401c941b0d821d541aa900c80fb4044232900b00ba00344ea405d871a4032024c04908ca402c808800d008e13444ec83cb1dfa048c1e8404988ca402c8088445001a11cc024838b201a0cc403e80ab1cb200e402e941a8157011c86a407d88ca402c1e5805880934034232900b08c640441c6804880bb244c3604049801a011c4e084eb082a0f2c77e804906fa02aa02cc3d31df9013603d8e5880370e5c90a8ed4801b4044006801b00ee396200dc01b00b20034023804d037a154c288901307a21bea026c01b00b200340ce819b009a3e9c0df814b245e4a647ab401b808e016402e804d003606ea026c00d00ee066c7d3800d1cb2228c0a585551eae0f4c87491828037017429e8059201a0fd40068047036201f472c859101c202dc8c193ef281e3d5c1e0801b009a052c212900b1f4e1de419881430eba11cc1c140b7801a0174354824680fb218c095871080bb003403b900d008e01640de819b1f4e067c80a847b03323f94041819d2012062c89781bf10620fd402e800d1cb21644070814b1eae0f4c8c19299078207b4802907d04a2405c8dc86090eba01f202cd00d07ea0174006804702d2060c0bc81871eae3f9407a80591cb21644070814b02a23e9c809819b016e070c07b80c920160cc40789015020a40240af838308e6051c4c18d2508de139a0afc0830eb61d7437f91b92ae6057c125901709de215c204900e820b061ca39832314ce1234243804b0b0a091c92f40f783224054078c48b0a61032672c80e1019251cc8048f9d0f163ff2064c047226902de00681831eae016472c81512026061c02385550d3a02dc89a900a816f00340bc8fe503063d5c02c8e5902a2404c2a790150aaa14f405b900f09de0ac205bc00d030e1a740c1817907be237202cc0770019015e00587a8801b003480580b701923e9c02b81991fca067c80a80d11dfa40342c8847b00b20c9c80740c9801a402c023910480b30f1442c4057816e0034805804700ae228c8828e5880af00348058057016e3e9c02391111cb2052c7ab806100b203241744059801a402c02b80b71f4e444472c814b1eae119402880590aa606dc94b81270b1209148c4405980ae0cac05b8fa7008e003480591111cb2052c7ab80612012064c02c8efd01ba06f40b4817726563f9407b80f1202a0fdc7ce8ffd04760432078c0dd0102011c80683f51f3a3ff413088df04d2405c807825f233e4cfa05bc057001a402c023819b01e246840a381a11eae02dc72c8151045a404c08284e909d6143c11c82cd05d108e61698321031206ea082c19b028600bc00d81470cea34947c58f930afa04141bc40b78336050c00d80b6845b03c48d08f57001a402c0a883a5202503c607880571d360ba40cd8141004e0c844bb885a81e303c402b4103867a0cfc9be40f180c2205202bc00d20163bf402391051cb200d407881690206))) (q (ReplayFast.packedGroup 6 0x35b427f85030ad90d565ec8a0509fe140c4ee43538cce13ec505434386864f047404343a38221e219fc50f0a22553a08bc449022e13343cb86e8867737e487f4335964233a4140888e866703fc0bb955c8657134c26f88ec864f0bc48fe8742864710e4407430580a644dc02842eba6320ee2167c38b0b8e23b426b839881b73c5c07180db1c210b3632391f68597143c8f891ce83830a1c0e0403d8b9a00f2164c93326be240a024c2dd00910b1635084dd056e34ac98e850f0d0623b4909857d0f190ade31f843911da1a0a158c4dd056223f451c42b1965a1434521829d8b661a842879319024601e42da85ed0d390a662da800a80e701cc8cd428f85b6104a13cc2dd155509c600582618b660b120d2c3890349095e21c912312f9092e27f91c68477142422942399c4633d2116c517122906ee17781ba80770abc2284037806e00ea110c4fd2529026e013809a8437142c13842058702170207cc4bf01f10756252876e838b10fc24c41c18bae3f2a0ddc5d925b106c6284899a83534ae46a241a189c2002a0cfc4b908420d449c441998c520cdc66e417b85a60b540e7817b2499063e2c387da831b081492f418b8d420b7454182ad0e720f2203dc77f0f3601ea0afc5d122c904ae34293a6820b4e0485c83c312c10366148822081930d8413d918307e103168b58b5e812b03144c04023812a0ab43d985c10b7e078c0ef94ad13ea02542e081df03ca4ae415687b30b7e52b440d857f04b22fc427485870b0a078c08282ad25720964294881b0cc23e54005946b227236a414282f70b4217bcaaa81d72722187c4c4802301923ad204ac2ab012a04ac0e885c103c626d204ac12b03a2470c08292b902d2048c08c91a302be062c20f818305d2063c2b482cb298a3ba44538bf109d2420c43b907b1fe63c848238e8d1f7e0fec0c6933b01b202520c7d3fd0b7d062e0e8817b030e53142df418794ce166a0bdc56905920b3ca62871482bf002c97f412b883e0bb2082c00b10a20a7a081c90f011d04063408e7681bb1974510403f81ba071201dc03b007e382a07bc4c1298d03c62ae896081d7366465340d7a21a01dc1d640c9938e273c1d889c0818f02dc2f086a5018e154c2a5808d0c4a144c0f193f8818f1a949a640b9a5063a1205bc5b1001502ae03c81db1309026625f8f34812f0fbc05393611325023e0f9800680fb0a748a3886680f710c410d4071aade163ca2a876080bb313462285f11891016634f901e80af4ee455940518e565072026ce91041a4122024c65d03c63554026804900a229ea024c1e1055a012494981db04b20e8c38e81be809b16b402640519f2a07840ed82ad0e724a4c38e82591966139447b404d8092078c1e4867b03c62aac0f0865d03b60ab494982590dda29049b681a9273e14da024c65d03c60ab434f85a906fa45c45558049209606141f4404983b6078c30e8f6505a60b5c54d8a3f034e47b41a18a1b081a0a62023d42f1d21010e4878006807b17c414387aa803744c424a4011872e11e403880110d7d001e00382ac801b0e7c00d4007800e00f4021900b001a3e9c07e901100f601344228e5900ae271477e400d8086402c01e8007008e003480a8551202201ec8be8e5900ae014477e400d883e3f940249013001a011c4d7912b0d8a02dc021900b001a506c8084051a14a43a41e8404d97424682021d011201a0124809803d001a011c1c980430ef21b0c026900f00a23bf476a80b680a30f741e84043a01a010c02c804920260e4c1fa8051000e14f40558e5901c210941e0928a80b300f441b404d8092404c1c9875d009a51da021d00d0092404c1c983f5007a001c29e804700860cec031900f25763bf406e83c500ae109472c877900ba1d7406b4043888a40340249013072600f4003853d001a011c02c805d1cb2010c3bc86c30f263b542668efd0cce0f442c383610b3e1702021c0e10092404c1c983f5000e14f402184251dfa0f04078405da01a0124809839300ba0ea4664405988be1114806804920260e4c1fa80070a7a003423984c90f221e4c3ac877928ee403c6f28407297a4e6c1e08efd01ba109202bc00d0092404c1cf8ed50d921dec06c80070a7a10941fc83f3202e403c047860b04f24012021c03d2022011c1e880492026001c29e80e1073e010a024c047000e435472c853d001a403402b90110b220fd407080492016119402c83c10aea10942c587790d863b5477e83e30a22161c98585bc80b3012480580e1007a001c29e800d008e4aec1ba8efd06763b5480786c9078a564202bd00d2022011c86a8e5907ea0164024c03d000e14f4006807b28360adc406403d807a060c77e404387820f742928424807b45f472c8035007a402c0b4800d02ee3f940218fa7248e468480881030b22006c1e083c50191010e0218e59001a1afc2c88ed480871bf499d403d807a036402b403d82d2001c29e8047007a010c808900d07160fd40e2403d82d2003472c8f5d2021006e76a80d92521001e00d900b00a200f480a819f000e03f492391a10cc60ccc89b80c70a6d001e7d390110092404c00d900b000e403423c83a9020a3962008c7590dd60e0c0088136809b11cc02e403d808e00f40268fa701fa01f40249013202214fc00d900b00a200340bb8185248e066c8d08fe5107a040c7d590390386) (q (ReplayFast.packedGroup 6 0x19ac3378dc713fe127c7e68faa872720043a7828f03ee2d5c56c8bed04fe1d0a1c3c2c7051e283c56c8bed0bba26dc2808da4851f0e1c694828f070e0e4c1638411072a176c540924f15b10e56316943d15022b642ed8a1c8727078c6e34387851e0b1c5408b5703c6371c0fb8645070e1fdc400874f2762426c6ea8dd70b9e167c60c87b6870f289486f866f1b16022c53e428f801e078c6e38a251a52176c2408d5f06ee0bac6c589ff068e12cc2fe41f7858e324a06fc387051e11440fb80df0bba08a42b993ff15b219841c98c3f183226da1c9c00b23120b6ca6f927921810a3e2ee8229070e02c4a1c89b7051e30fa1c3c229021907de1c381f68713043461f4387848608a42b994db10764ca20fbc229070e30fc333838705de07dc1c486ab190231b476386ad18c50e261c383890cde1fdc3de82ef126616ac64943898cce12d4337838705de316c3fb8bd90bba4dcc636438797b2100a06fc16901620bcc2ee82290ae626dc280850701be002c8e982db29be0e1c10190ee870f2f6427c80b127fe18b433587f70f7a15ec1a3893512ba36e206fc2f30bba26dc283850101be080c33540df90021d3c06f91d914ed0e161c285db070e0e241798a7087130e1456785db0a0a11fa1c3c38514ba176c286847e870b2f9c5aa8c8f15aa09fc8ec8b09128906b625f84b3165d03560d680d48707133c977808b0706491c24a43838a1e0e042a893ca87030e04146808b0872491c1c18465261a0dec91285b687070ddc5d081be87034bbc1bdc1bf06ef048c146800b0116145c87d87f085c743b414693cb0f190b663e394231bbd0a3695c81db21c20a341ad8439194e4844642869b05b2309c898853485b3076c146835b194e321434c869b055a10e490890e106ce022c4f9865b05c60b6414b88950c490b66146835b06ce10e44f9865b0b71006e1d6924b239a006a146c4d1222a0eb212bd517006504be95c832f0065022e0f1808b025e198c21c84d114564c3409e805309ed04be268866308722e84249913124960eb204dc6a71bfd022e0f1808b04ae16f2045c1e106f60ddc04582ab1535022e331843922464cb404590ed06ee0dec09e82d90bd6145454d812f01364bbc0df409b804e145408d809b05190dde04585eb0a2a47e449b408b88724cb433181e304ae0ddc1c0846f023a378c045438188724cb4331869b07020474045c8ab011622843e5438188724cb40f18377124d0dee2cc937e84af095c1bd858126fd095e1c090fb09a6198c95c825687030dec26986630872119c89b89f30b5a014c519437b89a651fc34c917086f3386c98243758efa04321b5c55b02c10d4e46581e31bb50cbe0e8938b227509ee170827a86173a6c6a184948593161c510427b853209ec8e586a30a66407c8b7830b00164ae448785b305920d4c0db90e901560cbc74e8e6b0f861e141b58103185a29bc4d8935918410dae5a0898b23622cea1a9c6a3001616cc185827b203e45bc1a98b5516062d045a88e6b0f761e244c594c716910d4e299916f121e09ec1a9808f18750d4e00585b30a6645bc487827b065e1a8c341853322de0c2c13d91cb0c7e407c73587c302061ed43c2890f001630b47548c2122f649244d8882f095a3872164c00b0b660c2c13d853322de0d4c6208b0316e20174164435386a61a8c156804f001616cc41d853322de09ec80f836b2342460c081898b15ee2d045a88133095a21221b5c6a3001616cc7a1853322de243c13d836b01da45cc19786292a9e0eb21b5d07106a64ed490343538d461a0c00585b30c7e06dc8b9917b0a1e0c7a197cc41011e2d52185d16f0a6609ec626890f011e2d7a13dc53304f6357c351800b0b6616d434182ad22de14cc95c832f036e0c2c31f931d06a602ac9bc83472a2a0dac1ba8c3d15a228645ef89531a350dd62a487c50e6e2d5c6948ad917da0a044a2436b9886349c56b8a2312a62faa1a9c6a3203e45bc459432f8a6636e4351830b0a66407c8b78c452492289409984ad1f7d0c2e3518533203e362a13dc6a30a66407c6c585332396002c2d9830b04f508ee1a8915f047509ee6e38db9036e2b64285827b0f861e148d88a2486173aa43c187c11b8e09ee7a78dd482d709bc496832c8227181c0b580c719d1035e3f5849f112e035c287908103c6077c0f289b508d64c041b5881a81af138c08980d7112e1fac501849f04f612cc42580aa84f7248412dc0790596048c0ba40d78aba1a1406b84f102c2096c2788a03112e1fac287860d0ae60bbc18586a904f60c7e2f692c084b71fac2ae85cf04b6235c877425b912e096c73089ff0b56280a12dc49f068e12a4290831f069a096a185c9bf096631e2089ca290966363a06bc11306f20c2c27f80d7093e0dd419784b31a090cbe4f189d90c9e0cbc730411381ae127c1ba832f06a60dd406b8379118a0c7c26384af0ae61a3c333811313fa0a242e0437981ae127c1a9837506f2231484084aa86f3035c24f837521020c2c27f8482865f0d1c8cd430b86160d4c76f866b0fee1ef47a78d7109662822185c0d706ea0cbc6b784b3140d035e3b384ff10aa0c2c1a9849f0cce34e45f885e706c6035a185c73306a60c2c22384fd1dbe39821bac375096625fc28084b314190dd655d85011aed0d5655b850b1a790d4e60c8fc717b20d4c24f83550966) (ReplayFast.packedGroup 6 0x39408b813b8b6236ba08bc28123b65412072c2af048636840058b4903e6169c6d240bd85c20f3c02140b5816a10141fb90b4816b42cc1fc90ba8167051c0679584815f10041fb8405216a10041fb8fd120f242c41fe80af090e12345368642815f29b448392f31e8d021e6fd833a810b07cc4d8401b847e20ea00bd2b9002e0474684801a802f0d9c0f281df002e05b451a401b823a049444e836710860214268937f003502162d885a706ce210c15588b881071924938408185de0daa03fc3011e7901f627e822e80bf0d44a0987e303810006000895a80830d1c17540018082256c000808300be1f443ea87f90f4219ac337894b0c5e193406b895500fa23d4871892880fb127c00085a70276238425d890880bf000402f80870102021403f85cd12961724316866b0fee1cc40dd807c80ff258c03f89550b46252a03fc087010a15842e4894b0ba601f60f1889280bf000402f866b00be01f432588bb0602536c16d817a80fb0004a8288ac80bf22ec02f807d00fe02869f3841f23a501fe0008243129501f605b896280bf22ec03e80010486252c0f188930fee1cc42ec805f10e501f63fb8731117601fc114807c80ff22ec3fb87bd014217543e792d1110e01fc04180870102536c16d91d303b64c9c2bb89550ab2198432180af1fe23c740be90e4815f19846868ee9006502863fb87311296078c449807d810202142ec805f046a0bcc696884c80bf0204042823080833d3c98992d08003055445d80010082224a000c87300020bc40418081010a09fc02f82330d1e05cc386874d23b1017e39a874b23b10006000885e808300040aa8083010e0204494885f11760bc4020890908621e62020c96b008224e4350800110be055445d82f11252020c04380810a1e0b8c48f84370f310106000885f02aa010417888ba8083141c4b581550106021c040892911764b2c383879922ae10b4218843709ea242448f851d0cb6022c2698999092d002626d80e4800325ac0aa800100120432008c05f0311002600880090106020404280bd01a2058c777886f05d1002600880090082146400980830102021403e8eef0312486c15e931723164e7c967407d801201f4172919526d101f63be81650012004c050927e8083004c9a4400980820022008c0a50022010634f8dff17b2020c0438081125223d448492bf0f3e1dc403e83d506a2010203ec5db0083078c4a5400992c6020c0438939125223d40048f7122d21db491b8908802324e40528083010e020447a800922d2258c49489091d8a4b5495f40098106021c04089631252247c76292d523bd000635085130002091c35090f90a26390400490f31e121a8404080850a8251947838f0d0aae0e3427088d31181002611f8d0e80031a840aa80af0166000400484d711da0ab2004c0011a1e172c0b48083010a23f413880b5001201040bc801104823fac7f4839d1c91002668780010b9623f413880b502d2020400181b51f2a002403e828f060a21ca05ac58906e502be0aa80010a261a842d684e1016a02bca66818302f2144c0438081010a000c0da9105022e3c2c7078f6900fa05447808f15041a20920c1c4e10d42233a08bc0870102233c79940af82aa16b405a829d12aa13841c5800129ba343c289853d02d2020404281830312000c74d80af022e3c3c40e87d91e063ce42c78f2c822f020404281171e0e3b9440e814d1dfe20940f9882a822f112448440af810e02047938f331dce053408b4009815e002404080851c0a3c3c3728f06830713840b480af0012020c042804102f200441208f511fd63fa43728e48802302bc0048083010e004205ac6a101670cdc05940119ff6393c7a986e51fed00066878011016a00040c183db02ee3bda05ac0110246343c350858906e602ce314894a8023048c68785cb00223e5405980b502fa09c44398305051e188414f4305860a01b4416827f104d0c1604087a2851f02047888e0707223c4a138c081010a0d74458887f1642231c46082ef04fe550c4c640b580223e540418081010a02d47778ef31c0606d440e807d1dda3bd47788391041a2c8205ac3d3016700447ca8d0f0106021ca3d85e30166135c4768177016a0f7c7f840b5810602047798e031de2181419a40b38bc651ec0c181770106020477c8ef31c063bc41ce83348023138435c40018d4213848b8917d07a605dc0578001016a02cc04180811df2380c9238ee1029e004477a41a1834209ea0aac96b0d460b841e7827102d62554456808f10e5009e013802f02aa46220fcc379147e1cb20fbc1f71bb20b74a6e865d0216013c0fc85af0d3e16d413c817b22e20c148e486b70fce127c16b8e1b0c2a15645f086f70b6a335c65b9037195107e60fb8dd929ba013c32e82dd058e4ae40fc828f03b615a416b82d3034e03f401988a7271a0f2434b83930d42325413c843f07320bb450a817d049219cc1ca4399992a08f49cf9115072b1bdc1e38537251232a21c9c1f71bb207e414783870cba076ca6e82dd0ad23ac21c3c08b04f10a3e0fc81f71bb2537402781e7107644ec9ca84570cba0b745308e6d021907e60fb8dd929ba197416e92b903be06940fc41f783ee0e1c1c988010e9e1fdc398828f16ae2fb485b82f705ce085c5f681af0fae375a1c9c66b0cde27fc24f916714f90e1e95c83870726))))) (q (q (q (ReplayFast.packedGroup 6 0x234412a87130e52086410f8f4f0f8a1d3c85b8c5a80a3013c0288054825b197434f85a90d0607e4665411384fe316a079c01911c606942d28aae81bb002c62d40db803233aa05ac5d50c8e0a1c19340af8032002c08980af136e28ec62d40af98b22a4c7ea8ce2804f2e64672855d004d00de00c8cdd0c8e159400586e716420d7401b89b7046d00de00c8924804f0f6462d402182963f3a00cc0dd055605f40bd9239004e162c06e8f9502fa05ec16e8019055e1a5c34d85850b82183430b85e50c42564c096878712e6036c01082c3234e2074a4c8263107e153c0008251032603cc01b813514d206bc0a58813080202d2010c001003205ec7ca80270b0a1a6c34b80dd05ba170430b959312e618843c380db025a00dc2f2860d0b1605f40c1849f00160abc2d080210c82016c127910309d2153c09a849d031a04a415f92d3107e29a40cb81af041a02bc0ff41af8f4624047538ebd1cea0f2c434418d893a1cbc15f81af04e9009e06e817b05ba009c06e82dd0b79060e31f8663220613a20bdc17b02fb00647ca81d682f7037416e8019001613ac2768861037d037600c8f950ded01463319227031900a62de8027818e16fa00cc5870052009c16e85c10556014c330913705924bf402880190a2a167c30d959303ce0374497402780a6198489b82c9121a009cac980190065037604584ea805300a42c385ba80a3014c02840298b0e16f416e869f01ba45dc555401980a600a400c81e70a2a103a0abc9170ace079a09dc43f25110456647915918d903964bb90ac80af195c02b40cd8fea0b9a059c6a109ba0adc98e408f89ba09ea036c375111900ee0368db1007633340668261190216b40368db1019a00ec66685b50622023c5ea81e31b420e1c0598d4c819b03340368db1007616b466640cd921e03345ea8b49186236940f98043141a0394640806d1b6200ec666892b133204546d080b31a9a0cac1468d7702663ea4256825b1b35045635780cd986203940368db1007633342da808e80db01b401d8ccd019a19346d2811517aa037c2d38da0822b03343288c311e9218bc0368d9b007633340f1828d1b4235345ec80b3096e320433791d315de1fda066c0cd022904060f0881a819b00ec666813b03c62f545a4803b199a0a042d38da51eda36aa036cb491dbe04046d780cd19020a1c33587f710021cc43a7806d03c62f54a89811791de1f5a08ac66b0fee1ef408a8da0819b03340728c30819b060c6d081e50076333449581df11aa35348e982db021603340d289eb03aa35da080c0c700db060c6d0403b969204046d881bb0cde20043a7838b0016320401d91d917a900ee08b81010716002c640803b18622d246d881bb0cde1ffc37c87fd0e462834036817b158e2a9c0ab82f7025208440f4951d0b7905ee0808db1007630c408b8da102fa35340458f4905d60d1c0bd403b822e3684080803b1b61045e5a481011b6206ec33787fd0e460e2c506806d0016078c640914b17a904061c5800b022e04040f18bd50b52023a080c38b1b4226e464080b31a9a0404476832b22d206d40df4101969228340368da1137232040f88daf0166353414381bb07163e54746810109ba2af20f8c5a9022f2d24904811703e20e2c2dd41f1822e36845a48da503760e2c0f88c3103e6002c64080431f2a02cc0618d4d0cb61a0421c94791cc907c634f820317aa045c6d0838b070e0b7406e9171239207c46a64203822e36845a48da5071624cc3e28725042a09fc10141178716002c2d781e3022d04060808e808407002c64041bb893e0e2c50684bd098e130c2588d4d1b62366c6bb81b59cda4bbc16e865b064502ce059817d82fa36c2059cb49016611142b98203199a0d3c0dd81b5158e3334506806d0d023e545298e86840716d405941bb81662d241a781b503761e0c3e085790ab616a46d241bb893e0d3c7d18a0c836b1a7c2d491711b4a30c42ad81f30af21f143929209042105f60c18d9b096e05f433741839dbe19ac0bec7f70f7a04567a78daa816711146d780b31b622d2408a869317b23b7c335880102db1d3c9d841159b5e2d2414380b31b62175408a8d1102da2b1c17887490e8504560598db1022a0d44101817b9cc236aa0b6cdaf16920a1c0598db10baa283425f866f1c3e20041a3874f10da38945ea40b3a8ea36bc5a482870baa02cc0b68ac6816702cc222817b17b21a84314417b9b5649b405985191b5615746d78b49050e17541778bd503c20ed455a83cd0f8a1d3c18b82f706ea49fa0b9c287059a51ba0b6c2f129fa1d1c3a140b39a2250846d785d5016633345a482872a1e1f8c25e9372822f023c5ea40b39b5e2d241438d1106a2220c2d686dc811f3204114829f1b5e023c2ec82ef169209fc18c8747016606fc1778b4904fe023c18c87470f7a176408b8d4d17b219240aad4750f6d045e091832b0a2e11c484083470af63682059cdfb1bf21edc0df93b517b1023e5a4827f011e2d2413f82dd186202cc6d2803d1b5502ce50685d9169216b466685a500da368410a871f0f7a3e542bd8347059d023e50686a1169239b40478da50cb216b43418ccd00da3e54080408f9aee162c0478aab0b66461c666408f9aee28345a48c310266023c0598fae81cb2d2415780e51b620f3c05e81f31b4903960058b49055e090c6d081e317aa) (ReplayFast.packedGroup 6 0x22407582b8805706bc2dc401f9db6460c21d801f005e00ac0d78515135a012436385b8835f16cc93c85ad04f106960d285b50b5a12220d2c1a523a6069493c81af091216740d3c2db12b906960d281a7035f26b42d58123273a42920d3c1a506c214540d3804907ce16e42048ee9077d069e95681232149069606483610a2a11c4237863f0c8211642f193bb255a070a0ccc055028610f4237418d8c8209620abc7ef02ae3d6a0c5c6f700bd061e09184df045a10f41864009949e0022061c0190185060e20b805e819303244a8417d83e602f20bdc8fb153105561c28a72827b005c00c412d8b5a006206ecdcd0be23742040cdc3103e371202fc155152a002c62d812d010216a467480dd19ba017c350813d16421a7427c835d0169055602f813d1a1e04b206ec5a50259017e0058c5b010204b42d4815519ba03745908cd5010204b432c8ce90baa05ec1b881e1197a49cc02f886d196105ee590815519ba33a4143864701ba04b41ae8b9905de0dc45ec822e82ab0374188812d06ba16bc0c781e319d22f6465e8b99066a1924177822e81bb0c440df408199be0204672813d025a002c62d801906e22c8460689d5197a00ec687803d0862335467484b90b5e1a7c93d876481032a5404082f101b90206672856102aa0d740408cdd0b9e230a040c1e3025a02042d78ce901ba2e6414182ef062205542c5835d09120dfc5908a91053e37f2040c15519ba03741ae8081173105562c58019164230340f9801909f204f4096804311da1a74985867f17b233548b390fc827b04b434d813d19d252d40aa817b196105560aa8cdf02fa04f4674812d01b616bc66e800b06ba061c0408bfa82fb04f467485e5173105ee590817b027a33a42f2869b025a52d42d785090a1a05f40c181f3030e001c5c5878d11d9061e590812d027a33a42d78cdd11ce03720c1c155025a32dc1b88a8e82fb04f4674812d01b630141b88a5e82f704b409e8ce90016036c4034155825a04f42d48ce8827b002c096860d0032201c0bd86590b4a05f41568155009e006c32191d505ce034c09e417d825a05ec2d28cdd0cb2002c62d8019100e2c8434b835d11da1a044ea89991ce2190caa2842d19ca32f401d828509fa02d454a81991f2a32c43778ec90762054471f417b9642002c62d8019181a337c01e8ce482ab4ae415682a30e3a013c00d88b6827b53e447941058aba0412088c0d7022104d6005801900d504b600c897919d5047e3438d4a82271a1c28087b681fb0d841f340f3804e0c0a071c1c911a100de07183f7006d036e2da8018818b169c00c40af804e1fdc3228154804f19bc06b866b0c9a07dc07980af1d9a10e40138a4b027a13da057c0f30116036c07e80c5015d03f6079808b0cde131407e89a301be287a07ec0c501b719bc335864d01b503ce08994c50cde03f425f884b0cde03cc24f8fcd123503f648580f30cde127c7e681e11042076c48b40f3814219ac316866f01e6044c01d84fd18da2ef463085a715520f6459d40f3822603cc07e80a10cde03cc17781ea822719ac3268a7d0cdd03f6335862b0c5a19bc01385a702c22aa2079cc7f0cdd036e6dc84c5144903162d38026815f36d406f8bdc8093179c972400180021b6201fc001237100de00086de805303148c98b87050e2bda012c3f9007d0066013800b0052035c01282dd0032008c02480510b3e031c66e8111006d014608681be8093002c0248051001e06fa028c02505ba009c02484eb0052078c2de801919ba008c00580d7037e0a2445f87b90a6223a485340498032078c66e802505ba008c2f286030b3e108c27c80ae8053009416e80da804f006467280190052337401282dd1642002c7a787c10ffa33ac013866f01163182014c0290ace006447188708053002c01282dd0b7e16f401492ed037d0096a6a8025003207a40248b21001601442de81e319d6222c3fe8723041e044c5cc40518cc2009400c81cf11c61664321881b00a233240f480491642002c07992270b460cd41078ceb0e4a193c7b740f380a2012400c81e319ba332467589e90c9e27b2028c01911c6009402881cf055a046408f804904b23eac2cc85bc80a3198c0128049055a01440f1808b0b7a07842cc90ce80a30ab401292b900a2013c0e781570fcd014695c82ad004a4c1409e804f1f56489a012c2ad004a014433192b915360124aaf951911d6049444e85bc804b014433192b91536009402482ad1f5616f42e0871d040a1e3a028c04900a200a40c393fc80a30ab4472804912ba34dc2df402580920ab40f1804f0b7a076c33093fd05a603f495c81a700662084432802480930064005865d00a20ab40f1810b009e33740ed80f305ae03f495c8033114e4e340968e6d011609644328049024e15642dd8c9500b2127c81b8cb0825b19741568a5901e701440ed81e3055a197495c85690b521664321810101e6062c687823f06660bb2079c65d01e61a0c02892b903b615a42cc864302020ab4027825909c903ce02892b903b619742b485990c86040400c82ad009e096466481e3001644cc33d80491152128466a40518cba002c079812d053e1a7c2d486830016451c7b282d700a20ab2096c01901e654ec66e865d1642002c15782ad23123d0c02788ab1076079c913864105ce071c00382f7025a16ec19a858b2062)) (q (ReplayFast.packedGroup 6 0x10426d807103be21d41654041931606b40204071804a2d52020c66f0fee1dfc4c58b4116764d640db8a42804b0104044807b087a10ec01281e1025d01060388451004e022401287f70f7a176c020857a80f7114403885db004e1fdc3de8f4f0aee156499382a71ba901c6228807b00e234ba044c451004e1fdc3de8f4f00f602240da8d2e8113009c21a87f680f7114401387f70f7a3d3c2288025004e1fe400780a10112167c01d947515ba140403d408988a204d400980270fee1dfc01d8add145214e479a8d6480f737740758c9680e7076c1da803280ab13ec25b807a804b01cc5f9807300aa009412180270fee1ef42ee8135264e16ac6ea4073804a090c038c02717961fda02ac0250486009c3fb87bd1e9e01cc2ea8071004a090c01387f70f7a0abc2b9866723a6536c16d94df03ce20ec735857b000e071c0e980e30b7219840448f3d0612025c38d8763013217bc9a880548133009c3fe86bb0e7a041c81a4097804e1fdc3de8e6b0ffa1aec39182af03fa080413e80a92a4d01ce5fb8071812e01cc2ee80250486009c3fb87bd055e15cc09a94db05b60e2ca6f81e71cd63d3c2bb8007038e157c12e807104021c6c3a285ff07f241e204bc073004a090c01387f70ffa1c8c3de82af0ae6536c5af82db29be079c7a789330152001c0e382010e361d142fb4073804a090c01387f70f7a01cc7a78ddc80e7009406f86a90486009c3fe86bb0ae6240ca938277026a474ca6d82db00e621d48c1883b036e45cc0dc89e1109e3932039c6a905b60cb4a6f918905a241c445240378ca22dc2012c02508a2009c400874f0ffe1ed43fb82af01be01cc32280970256043452b899d170222145eb831506321314719854704a2065c91d8036812f00940868bd902aa114401387f70f7a3d3c8b6402580e615cc3228025012e00ec0358365004e4b843fb87f90f7a26ec0e48e551e9e33da04bc111004b02c401387f70f7a15cc0128097062626ea04bc03b0d0e02c401387f70efe01cc2b986450132025c3db85db02f6177c5238f351291026601d86870162009c3fb877f00e615cc32281170a02167c08982cd1eea14b404c8bb8822f167c01d80b100e625ec05781c90e2e045c2fa41bb8c8a1edc31586350d0a45441ff8a6b145105560098134804b00942b981bb03a223c2012c0b1004e1fdc3de8025082207542ee932702aa31b40348a55026a16ac08b8a9e83ab02c420880270fee01cc2b987cd0ad60754685899114921af45ce41d58bbe414a012c59f004a02c401387f70efe0754058802710021d3c03989a314ba075c636836d0e85075e01387f70efe03e49ac85d5178d07564c58a3115d64d6457640258b3e14f403985dd136e02c401387f70efe1ef401283551e9e2b6c6b09359144d009634580730bba02c401387f7022e53f401284bf05f1045e01388010e9e1fdc3988c6d022e0c6a012c68b00e604d41c580b10bba009c3fe86bb0fee1cc43de94fd0052112c52188092a4e208c0129366839313f4057415580e6111405880270fee1ef47a7857325c22a7414a4073987e114401387f70f7a01cc348857323123d0c9ff857703ee156433086430886114434880270fee1ef42bd8347026a043488a84d5075901ce34986910ae604d4009807308a2037c01387f70f7a1e6c0aa90e10246145ca96803b13e2056c6f584f280e7072409a857309b601cc0dd41c9826a193c61f90e127860bbc5e441bb826a136c92982ca80e71a442b9801d0cd61fdc3de8073107623c20dac5db1945000637f8000835f138413d4103855e040c6ec41a58026008a0ccc2ef0c621bd42cf8baa82eb043c9ac84a727e105b6016895e8213152c2a9808d154903f601d81d91e5103ae3238fe28097002c0258519076a076c194404ba47e012a064c16d0f89012e01d8ae30016004c6b581e31ba628bc3ee8f350f061f0402540c188be0a2a054c25304ba083a053c00b055a0ccca4640a3a0ea41bc2778fee812f140427e8a9680ef075c1d6805e80a70dcc029845d0a2217ac1f5406392ea04d2024c12d04f1007e8be89648027004c26f827b003e3b3c76c8123037d007e0098ed90246137c13d851524f214c485086a10c71004e024801f06c2004c28a83ef014a043200fc049003e33d2024c3610092136c4a880c900c617ac04b4049803e49e403b85e7009211447ad80d703b2028c334404980ee17ac2f385cb24f200ec562858d1ba6191c02480a9093e029c08440a98d0e1edc3d78dc122ea2b8a053c0770bce0d842f5851508d227d404e801d003501de28a807706c20fb40548923014e23c2054c077013a029e76e89a8812f049428a83ed194e05d404b4077802e007c93c8f5b08a2035c334807703b2028e3ff87b501ae36d48ba8ad480ef14541b083ed003e49e42d381dd0cca3ee49c6899280973d3c6ef404995c60bcc5fc402b85e62f9a00fc01f0bd626a403b836100560eb426d84df03c616e428a886d015206fa015c01f0bd626a4051851506c20fb4491802b123a11a2015c11d08b61b1a00fc0c9003e00ac4d693e1077e0304025810d014d00ae00f85150056012474183bf0182012c4ba80a68057007c0d780c906c2145493c802b077e03442dc8199273e0226a6d82db244e4ff2015c01f034a0d8428a83e501fa1a5c01580890a2a51244b9408986c2) (q (ReplayFast.packedGroup 6 0xecc1d8803500890346046819d00ca5382046c6a50bca38bc2a58553011a189204fc05f0f66153423086f680cb002c01b80b7026a0a5c35385e500ca18942f780d501a2027a06ac5ab00ca52e414b86a70bca18942ca859f037901965528065063a1a9c2f282970bde02dc09a869d021203a469a932f01a3085c4a140658b564e740f686a70bca16ac06a80d10d3a04240de80650d39035699982970d4e17948a180d51a6a1a74136932e820700dc02f834d029200ea000c001020504f60008198826b00046e9404b8002012a098c0010279005e0008016825f0004517412b80020b6208bc00106a504460008dd8820f00041c740fd8002277a07cc001127903d6000858c81e7000437a40eb8002263a071c0010945037e00089da81bb00045d540d780022362062c001291d02c600088ca815f00044b640a98002259a04dc001099502660008d7c812f00045b0409180022f6a040c001193901ce0008de080e30004699406b80023652033c0011b81018e0008d6a8083000457140378002377a015c00106ca0cdc6e940278002313a012c00117f1005606e8080800300040388015058e009200ac00103c6000400a8063000200544bc836703ca077c95c881b136a3c1200ac00100e200040f18037002a2f64020810d004e03cc3fb87f900561a34033806b17dd019e086868d01e61fdc322807301e61fe4086806680572f64322802b021a2f6434481ba80e72b846df81f517ed01ae5f98645169a2b72033c7ef0c8a019c5f68b4d15b1019e03389d080ab00b41034037804a000409a85a7058d009e04b8000804b00042c28001004a025c000802709f2078c0359463015e00040f180150711009e27c81e3026a01ac01387f70c8a14642d8947528da30fc3db402ba8da1eda012c001002a025c33386ab0d39005600080c70056179c00a946d004a04d42d38363221a02440db806b0052009c01b87f70e62188c02a8c9a804b00540158001026a0794012403797e62fdc7b68bec805700040f1803b0002031c0158027006e1fdc5f98bad17ee1f3c1d88f2f018a2fb2015c099005500de0158001018e00dc1778073090a326a039c03705de0104000802b050201542c289f680ab000464b8f6d018a324a01bc0010056522c057806313d500aea45803b005633f4057803b19fa00ac000948b28ea031c02080370c8a474432888cd14de296c60a4037806e11348e8402b807600040638041187e04d40f281df00564ae44d981570b4e17a402a82f315ba2b6457080678be21b4a02ac9a3247a2972015c773000100962f38363281e443200ac1e3000300940008ad5002a00945f38dcd00aa019c21c80011b4e191401d802b27de348c7a18093076204d41de8f1d09a20aac098846c805702240158055002a004c03989788113140401d406780ce04d2039c0270ff200946d38645133e1cfa033c0d70056015400a80011e8600946d3801325c249949f7803b077a37345f38db51a46136caa3402b802a0004012802a80ab0054000802500aa00ae0158ad480ab009402a80671b4e009453c4067800200949004055802a00944cf40158002005403380270fee1dfc0128d5b15aa287c554805480cf009400a8d5b00022b546208651143e2aa433487f70efe015679a803a802b00040208015004a25340558134802b00540128db515aa287c7198025026a0a340ec4015804a2b546da85071b9a19146ad84b70cde1fdc3ff877f0f9e1ed400a8d230a8a54ac9108a1f021e3e8c0d98e1d089e0f0c6e886372926171200ac0251b6a356c09a838b15aa0f0450f84b70cde1ffc3da86f90fee1dfc28380251c663cd40878fa326b206cc0ac83e1089e0fdc033819508660d5c29587a50ea500060008025002a34b46e68dd100e6009462095050fee1e6c0db8db5026a00ec02a8d5b00260ddc69180fd1b0901560128c412a0a1fdc25b805513a6348a039c025000206dc01391d31c461fdc044810b24e90006012804100d6009c400874f00022f9c8ec8c8e8003005400085eb05fe04d40f0851910da0d640394001802a010403580270ffa1aec01280011b6a348c64781c11ba1000601d813502d2144c1da822d116a01ac01387fd0d761fdc3cd877f004a251c6e68d23191e356c5548dd107620a1c3598cf110d6088430983f70836064407a815d0be6000200ac03b002a1a9493d80251a46144c3018be70f1e172c6d3864509fe026c01387f9014246ec647409b802a02660db806a802b05a40128da7021a08a404c8015015201ac188809b007631046e68d231ab619442e884b70bf219a43fb877f0f363d141258cf101ea148c0ae82f50e0902a60868099002a00ec01387ff0f6a1fdc3cd877f257200946e68d2307623d8c6c281e106ee198c0448a1f1ab621ac4148cf1021614740ad82ad22760ba40c682bf0939005601294b900d600ec01387f700aa00546ad4099804a36d2044c025093e035c8b389a080830224020853d021a19148148b5b15ee290c2e981f505e6253c3fb8651004e2c0a04bc5b1026901c62d38134808301045a8806b00e22c440638b5f03c6025c0628b56812f009c3fe86bb15ee149c5ad4041804a01045a880c716a901065a880410113009403dc1e316a90106020802516aa04d45af898b03de2bdc59d85d9097e19bc3fb81b714860bcc07c4041826a) (ReplayFast.packedGroup 6 0x39a046c00901b900b600480dd013e167c0f181350c8e03c40ad800901aa00dc2e7804505ce085c2ae9153005a0ecc062847d078208a403380d5023e1a54387852300820204054808d1df605c4a38825f1ecd00b621b8431005a01aa078c18d013f078c00480d5026a0204020809f00e5037602082f10101027e06280b5012d01fe3859358803b00ac03c809f003a034403982c70222025c0318041004a009c140800103e604bc0878325058e243c1558f54805b01e4031401d813e00742d38022803b027c06a8079026a44b40798037018a007407c87810fd90076016807f003a0092016c441005901fe32f925e803b01e404f81350016197c03f80c5003a09ac18584d5025e018c03980410fba086a016d139005a269c0b3409f813e034603c8037012e03442e9802481a303e406280630082009404094fd0d61027e062800b0b6204d453f80d1022101f601b80c501e101e607b807d06f601e203ec07901ba01f4005838280f301f404f813501ba01e400587b3276a035407c80e2813f161c06e807d020601e421c846f1f2a027a081c1230b0e03745d088e481ef0374005402d805a0cba06ec01701ba01e414691891655037603e828d026a1344088916701ba1a3406840dd80fa13448b380d5026a04442ad8013051a037401d86871185038e936803681a3035401281cd008102c6aa4816705d901f632d84d300f20c8c03e865b09a64c0c4ab92fd09a64c0c03e865b08720a34a27407d89a601f42c3930280fb196c269832300f301e403e808b8b66006203ec13100f3198c045843900f2049492f40798cc6022c21c8019289e4782018c1e3004900ae0088585014a01cc004810d13ee020401d807d00c613f4324868700f200ac34a8f61006100ae004810d13ee00ac01840a5a5da004203ed2b9002207943ed8131002e0d7c0ef800b041100ae1778080802300440db807d005601c401d84ff0d0e025c01881350c8e002409e808080fb0294038842300e600c44fb808105060bbc01d8687026a191c0d2807d00c5029601d84ff084601cc01889f701020a0c1778687026a191c11740798012045c071402b8d2e0024015403180120092008c10d001300dc00480f7036e0044172803b02c6056c95c81e3026a00c499c9369014a055c1c1807100d610dc47c80d1024601e2052c0f70d6a01ca018c1e3026a00240b2803b02b603dc35a92b902f2040c0ab8072802300240b28011020603dc0db87f10023002401d815b01ee1ad495c81e3026a0b9c01b82170aba00440bc80a30faa1e848718070802310c4031400985d203dc00880090aa243a2004c0f7002200c40f18135006e157428e803b2572002417682170446028c40d87d500c61e841258070801303dc0188513076a0022018c5130de1002607b86b503c606dc00881ab007604d40049317006e157427b82ed0222085c05187d100e603f43df9256801303dc0db92b904ae00c400881ab0d6a078c1c180090a7625dc27b85b6802303dc95c86b503c600440588121014a046c12b80310012008a08dc513005a046c004816c814b144c05281892276046c93f40b181ee4ae435a817903c604d407e81e3007604d41768217006e157405187d10f7e3cc2051c15f00e1004617682170c8218fc01d80f70d6a078c09a8191032e004419e843b016204ac2f7807100c616841a880a2825704d401b80fd042e3aca058c0b1026a035c09587bb01fa2992008c0f725720bb4111823d0a2600420cbc3410779064617685130bd6029415e919d2219040e116801881ef078c09a80af0206003c03880f7008a0dd401b855d00760ba40b281e105ce208410b891702be05644b4806a81ef00ec0c8800f00e201cc03381e3026a00dc2ae83b1032e02049f3802703c604d409780f7033e01ac1bb8062832f01c40f181350aba025c17681c1042e1f8c3e7815e832300ec0ad800f00e2078c09a8191006d055e038806301fa055a0c8c3b102f604bc0c8837700c61f748a0419180ce056403584ad1ae9040e081803a831b01141744103806e040c00780708207019c0f1813507620634032804503220e0428b806b076a08b408141918222018c21883c101fa173c174815b200224ea0c6c1350222156c039817b01ae49420bdc0730832019a08bc5cb022e078c3c74179814a14642f583b503c2076c019921f0045057621881b0811f023c00581af00c6002c0d781b7025e043c020408f806a0574047810b25de04bc0bc800b21d6136ca9994a7037210f4ab89105049905e60ae810b001654cca53831d1ca20ba20aec50f0216002c95c80132a6a01e418f415980ce147c0354157886223e204dc38b0135017e1cb805e82ab0e6c02f4149883a017a084c18d26d903d60d391d281d3176c11d40c1867a030201ac08f0471005e2d98016801b00d400640e789fe189a06cc10f025d035601d8501008103461a6805e81771efc7a740a38176028a046c06701022844020404580ca01140ce82910dc50116022806501a206742f2808d061e52340bc80d8811b02340ce85e50032070c073824905560b94a4d86990c4a16ac9ce40d1811a01940df4045811a01940df808d033a019406881c3273e039c01b81db02d20194306865703c6006415681e1276a0e2c2fd803b0a6e0eec02280f50cc648641e38070808b42148448e8f1e46)))) (q (q (ReplayFast.packedGroup 6 0xb041e7800304ca09cc2da8931120e362c62287691bad01060008017019e034c05f800b0d4606a454440259ac6285a011c9bf050e28b2005c01726ad0026000801705ee009435182c1079e0cb407780a100160ebc004803b004601040218267017a4efc02940438002005c01282c1079e1a8c17b80a100160ebc19680ef001200ec01180530082010c05e40539b1626ac2a18c3480874efc30e84090c110106a2c8c3a8047000400b802505821a8c17b832d01de002c004803b0142241c1e7816b015a008c0be8044806f0284581400b8002009435182f7065a00dc005827b09be005c020851b0d3a20c407785b5205d01060008025001609ec35182f7065a0ab494c83a507cd00de00080250d460bdc19680ef002e00dc06981a8806f000401286a305ee0cb4077803705320a8201bc001004a1a8c17b832d055a09144644025800200940968001004a0bdc32e82d505a6000401b8019002e09e426c813f039e3cfc94994dd01a6013c29b8108806f022c0004035802e06fa018c49b019500b62148c008057163c9d4942e804f00042da85ad2392444ca7980ca804b000417b82e9055a000c01284df0665009600080030b66000400185b525720ab417b82e901fe0b9c0e8804f0066538c10b8017019a009434c85ad0ce2122445391cf004e00ac00381f3056a36e401689711282071444084a11b1500b6003804d239a3f0a015c01f16aa250c5ad40278002000c2d682f705ce16d410b8027003e2bfc4a18afc804f000417b82e729c6001c00185b50b5a1224066802700ba0132013d17d0559009617b82e7055a0744027801b25720ba407f80330d3a00440bf8836802f000400b82f7000616cc17482e7055a4ae407f81d1009e2354019801b1a1e20da00ec0c91265005e00e8016803f072c5ab401d8342000200bc01d002e195c18382ac802f000400e801701da007c01284dd000219d474282c920c2055483240259d0a419c02f9062803f000400e80171cda1a8429e84e10b6a16cc55c8673206623fc14f82ad028e02ac687869d003e419c41b833f0a764184831810720d1007600086a122e2138400c4017800239b4350801703c6009c15694b30742007a00bc2ad000200ac00e81db1cda1a84a59801f09ba13847ca90e907a6014c01280168057000400e86a1131643a4156917d004b000405c80430cb216b41629219031500760008e6d2312051400e8025004f262c000903f012a16a44878007017216d47ca4025a22a0a4a00ed15b039e0074003917d017100760008f431cda46240a2898b003e138440c800109c20072011cb410a3e2d4200bc6f320c1000e00080030d020ab433a80170039000e00080030cee030c03c82c91f2a01da001c001055a008c00e80250d3e016401380110b86000ca2e4027930e0a6c87c89bc804b000415680c1257216ec884865905460b22011c587003b00040058019014e0dc405981be802f119416440118a2e000413d850f037d000e00080c30d06078c32c837d0b7500060018001018e00ac00e40018002000c00b8022800700440138025004e00dc06281350aba000c07c80d502c1009e001802c803b000c0df400980ce09a2001c0a10002002c00b80030012002c00080790006199401580171e8644e486b90dd13e5002603285b88007000400580170062002c001803b0002076c01b801300f20564298801d055a14a4004802f077a01c41d880eb1fb100260008009002e04d401b855d002602c410b80a301761f4200ec00100f2056400480d503c24ae40808017026a00dc2ae8013023a265c653809d10420d1410b83af01461f543d0945b00d5000e00080790d52002c26d850f113202bc07580ab000200d4020800b002601c404793ef004a024c00182ab1dc500060318097004e00940008073025e007403589030fc61dfc9ac8086803b009c00e407380fe002c0398027006304d401280310056010417980e280e7000430685a701ad019e0679162806300ac06a402780c6009c038800103c604d430680310a120d440da87c30f0a019c0bd800907ae010403e816f0149019e03f808f01d2012e218803a804f012c03f4001812e01cc0338075004e02340004027810208ac040807f23a6042c5ec8065013e35540488099010610bc09a94df004e113a04fc063010201fc8e9810b00ca009403580831d5204d4a6f80278f061f0449980f5022100060008026810702dc03f407580e6019c063807f00ca00ac8b9406780c601cc041808100ea019a046ca7f00fd01d603f800b0b5604bc06381350222156c03584a700ea167c0384083825e01cc041810f010f00ac020408380fe002c2d5807f025e0b6c0408083004e05d4035408380fe044409780650082009401d8f910f061f0449992ed0269020603f8065003901fe041807300c600ac02080810c9200ac06a808300620bc406c809f011a0a7c06f807f012e2c8c04382ab1be101fe17b82e902b600ac06a806b00fe04ba041c02d010502963ee84548107020c2cf8025018a02045ec803100c6025c32487208107029407c8097004a010404180c7037d020e0388093010209fc0318031026a03f453a94970e6e18cc0414031806204d42e78036811b027c0684031806e174c01840459f1a362a016c03b01e2056c01b809f008a078c09a82e7042e00b404680710b9e) (q (ReplayFast.packedGroup 6 0x46b4402b8002017c1438040804b006404440178032243a002c0190009005600080168027000402f84a700c100460f98050800b0014048400180620154008800108e245f403b400d80fe02ba000c035009a004c1b4835b06ce0d1c01c800100fa4e6404c800b011600340ce806c801b0044235804d00f200ec03e91170016022c39380a5002610f401c81430102023442b800d004a028c008846b0076002c01c84ff085a005403a85db0f4e2992012c0450156007c0158d7f1b26361403081c10bae4d7c49d400d80f200ec03e91170016022c3938169007200340fd804501560094015c0ad03b600a2012cd7f1b2606046c2400d804a3b0c8628f3b218e003485f40018022004c03c806b147a0004015400d878a0032003c529000d02be10e800680d301a4003405580aa001a056c7df0ade21ec4d240ab8672346204bc097068501de003805500ed028e6948d310be234ba04ac095014500fe03f803e81530dd4173822510a5005e00b8ab080df01bc003402380324902004c009004500b6004802c814f002408a40a580124d5a000c29d0001028e00493388143002455e409f801223fa04ecab5000102660048592812f00241b6409580122ae2049c0090fe502460048ab2811f0024540408d80124652045c009252502260048998810f002439740838012126a040c00929c101fe004865680fb00249cf407b9a1e000203ac009292101ce985800080e33b3c000406f8cfa0002035c6a1000101a633b800080cf196c00040658012318a031c009150901860048c7880bf0024636405b801226fa02cc5ad0001015e004829e80ab1a04000405380122e1a028c0091801013e0048c9a8093002464740478012324a021c009191100a60048028804f00240134041802e2ab201fc009217900de0048019100d00160048004806301e40618006803f00dc00480310076145c59d84311316007c5a884b90a322cb4588803f05de2bdc0f18b551d922d6a01fc001003e2d44018898b0a2e2cec001803b086212e43438519165a18442d98b54806300240008b11003e2d444c5803116aa16bc5af803f15ee389c3a687b5006e063c59d8bd90972151c2d98148807f01ec018c03f165a00c4007803680630004004801f007e2cb40188bd916222bdca5a8b5f1c4e1d1ca3a8068807f002400f805100022d6c00f8b510a0a262c001837d16be106401b8187167612e42a3876b0f5d00de00481bf003f40a400f40358556001a00fc003000200245ad8035165a00dc5aa85db0c8e16b40208b3b007e0a74026836f16be007c0824041806a00dc5aa8b5b165a00042d685b50076007c17d4037800216cc01b403f800200d41584037800216945ab85af16be00d4596818316b615844f7803a806b000428886a1000616b434e80091622178c2f58b5f15ee007c16f40318002001c03c801311d900ae00489052461009e39782a4802f022400b8d5b003700042d980028033000416e8006802f2cec0048c6d002e00ec34380b4802f00046b485b50005002e0df800980020b84003c0010056000400580070142036c00c85b30b5a005c0048a25145a26fc50f89fb1451005e0008007003216b42d9800b002e028406d8dbf1b7a36d464493530fc100260008009000e006c06d8035097235a2004c001000e00642d684d901425374027800b01b6002483387e703ee009c01890a8806b000400380190b5a16cc005801b0142002401a8c6d1ab6357c1438e6b283e0c5a01ac001000e00642d6805500361364aaf94dd009e042c2d9800b0142036c00484b920ce1f9c01a8c93191e009c33690a918c6003c14f40358002001c00c84d90012419c005828700c2411a005c0010036001c00c80db0cba00245af800b055a262c08580350b6613642d68b3b0972419c3f382d702522d545ab8e6b02a61be43e14035800200ae003802b055a046400c865d0b5a298a015c007014200d200dc001000e006403c85b30091002e00b8b50800f000400185ad000e000c0158001055a013c26f83330b6619d4176801b1bce4c8c0c28126800f002c01b8006805700040058041000f001c01c802b00122894156803f29663eda01fc0390056001c38c8d8a800f00fc00580390416001c00180010b6a0b0400482a5222a02e201fc03900562d5a01cc0010b5a000a015c0030002002c2c5820b000e002401582c10b6a00e48b0931520d500e6000802b09b20b0432d800b027600e430092b9061e0ab488c81a32276013c44d40398b16014c005820b00b100ae000858b0016002401c803f04f616d4015860912ee102c113402b807e00e4000827b0016162c10580070012005c835860101ca00aa01fc0390016162c10580170086492402c83ab074a011c298800b0b16082c003805b277e0acc202825d0b1e3eec83c906d032a038401f86c300de0834821832100ad0166003800920d500e6021803880a71224026c5b50001010e00085b50b16122201cc0010016162c1058007001216d4835804307560e94023800920d600e483f907900c2481482140398b1e41dc845806100720cc402682fc80870004020c27b006f0674187402b800e032c9df8477215d002e0008041000609cc132800b0582241c015898b00020b042da8b5f0c1e22f401b402b8082099488a9181000e09cc026802b000201048c080070016) (ReplayFast.packedGroup 5 0x3c6988ddd00963b22002c001000a02046eb4005808e007c0038009000a1d1c9d840058036371c00280611a1601ac69440098036001c03480551b8e00140238061144a00641778bed001e37540378d29011215741a88021206d001e00d801f1b8e00140238061144a054400382ef17da003c01d8dd5151634a2003c03b0d0e13f40b940058036000c03080471b8e007c0478ad90a1601346eb85d527620a543a34001810200dc0018059000228940008075004a0004039801f000e006400489b1056a395a000c069003e004c0038025000a14f4008849f097201f4005800d25720ba40b280a9038a05dc01981e10001004e002853d003200fa006c53d00f212e401c400780060134002853d01410016008849f000e001403e802510710016003806d0026001400b80230006006c0138011093e0034026801f00ce38d401a81db03c2385c0e2806f1c76112401592b91119008e001801b000e019c02c8023005e11044f9402780060134014819b004d005e001801b009a0064038852f013a005c014c0291c69009e00d8019002f46240a0401380060134013809f00f500160098003009a0012009c003002600440a68129009a007c00c849f00b2005c01a8e1906860ad4016401382520034008849f0025003600c800c80db000c003804d08e60064008805901361e443758037011201cc0368a2500eb007c00c80851cb602540048e5680db000c00d806d009a007c2398059143e064c51281370272156c15480fb03e619546f4863b0e46002410940738006007c00c8059126238c2003c011000e01d2009c0351221001e001801b010201a402c807300e201bc03f8011006a004c0028007006e007c00c93c1050e020c0438e171c76112401840878006004402c814d08ee279470c4083802239140a68e2c80e7004403980138026016a039c0030036004424f8081006a00140038069003e006402c807f2782152c143827f00e60eb4037911d0bd601ac043809280ff006c00f8a2d143e002451285d500fd0206026800280eb01d46bf84a7142d01fe48c93268023015400f800300320164487800300fe01640238e6500fe0064008407f800601340018059003e020474c8083003209bc732807f03e6313203fc00300b2020474c8083003201fc62180251446390c09980af1b15020e0408e99003e0a1c740801901290206001801f00b2006401b80891cca390c15a8081050e3a04041805d1d81020600c8c4c8003000404b407980020d2a03bc001014d01d60008d5480df0004509406d800224fa035c06f0c51017e000805e80c300046af404580023082020c0011ac900e60008d408063))) (q (ReplayFast.packedGroup 4 0x2c02b801706922dc200bc017002a191c00f801911ce2974012850b064e053c0448df6802f007c00c89b111ce268a005c005003e001c0088019002e007c14385d5002a191c00e800b00421eb41a887c319a200ea00ec01f050e1754323800102a200740058021813a2a8417887430076044c3a3401d802a156c02581b08023005400f855b0032016c02880630856043c02980110972010c04e803b02ba0192008c01f00b60064028842b00a6018c00a870900ca003e04e800a800f006c002801f0032000400380210022007402f80510caa07cc2158053001e019403b85090cda1eb4685814b0f861cec3c288db057500763068055003e0a1c0118057004a0bbc00e4025803e00645b881f3006e401a011c60d003e00640078023008a305468587e300ba21f2011c01b001e007c034805503e600f40208d2f006e0d44037901c8043007c00c805b002f26c401e8a2880230544008801f0032017c022803d0081004600f8019097200440218c3b007a36f2008c01f0ab6006403d804b0362004403280510bd610ac029401180d6007c00c8c15007a34ba003c005003e156c00c8001000e00440408031189a28b4473815117ee003c009c03b02ba34c2008c00d0005001e0018007001b01340274009809a28b2003c005003e0d24040803117ee) (q (ReplayFast.packedGroup 2 0x14000801b003e00646208049009a374401e8dcc8003000c000800d000600040048001000a001c001800b0ab6003c0268ae0801f00540878081001e12e46df809d0025003e00a9037001e34c2005c003003e002c473804d17ed002e0018019009a3132000c007000a007c00c80010c1a175402a8011050e) (ReplayFast.packedGroup 0 0x445400180590006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36628 : (runProg 6 (evenMask 217) (s36628,get4 s36628 0) p36628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36628 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,Z7572,(R u1 Z4 1)⟩,⟨Z943,(R Z4874 u76 76),Z943,Z943⟩,⟨(R u7 Z1995 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6714,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4214,(R (R Z7754 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1195,Z4988,Z1195,Z1195⟩,⟨Z2212,(R (R (R Z5631 u63 63) u109 109) u127 127),Z2212,Z2212⟩,⟨(R u116 Z3117 116),Z6835,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4576 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1580 93),(R Z5100 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 Z2358 62),Z5719,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,Z6965,Z3445,Z3445⟩⟩,⟨⟨Z687,(R (R Z4751 u76 76) u84 84),Z687,Z687⟩,⟨Z1779,(R Z5243 u117 117),Z1779,Z1779⟩,⟨(R u82 Z2596 82),(R Z5803 u117 117),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3710,(R Z7138 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3947,(R (R Z7613 u99 99) u104 104),(R u65 Z25 65)⟩,⟨(R u93 Z1051 93),(R (R Z4894 u76 76) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2049,(R (R Z5472 u63 63) u127 127),Z2049,Z2049⟩,⟨(R u116 Z2917 116),Z6739,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z291,Z4342,Z7804,Z291⟩,⟨(R Z1231 u84 84),(R (R Z5011 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2243,Z5654,Z2243,Z2243⟩,⟨(R u126 Z3302 126),(R Z6858 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z484,(R (R Z4620 u63 63) u127 127),Z484,Z484⟩,⟨(R u80 Z1640 80),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2403,Z5741,Z2403,Z2403⟩,⟨Z3510,(R Z6997 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z742 71),(R Z4782 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1839 u52 52),Z5261,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2665 u99 99),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3739,Z7167,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4030 u76 76),(R Z7689 u28 28),(R u65 Z62 65)⟩,⟨Z1112,(R (R Z4917 u84 84) u117 117),Z1112,Z1112⟩,⟨(R u121 Z2125 121),(R (R Z5498 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),(R Z6759 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4471,(R Z7843 u104 104),(R u71 Z322 71)⟩,⟨Z1374,(R (R Z5032 u109 109) u117 117),Z1374,Z1374⟩,⟨Z2259,Z5674,Z2259,Z2259⟩,⟨Z3352,Z6880,Z3352,Z3352⟩⟩,⟨⟨(R Z540 u76 76),(R Z4680 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1703 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2475 u64 64),(R (R Z5760 u63 63) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,Z7042,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z808 80),(R Z4838 u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1924,Z5278,Z1924,Z1924⟩,⟨(R u116 (R Z2718 u84 84) 116),(R (R Z5852 u63 63) u127 127),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨Z3780,(R Z7254 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4130 u84 84),(R Z7733 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),Z4955,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,Z5606,Z2173,Z2173⟩,⟨(R u121 Z3059 121),Z6812,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4511 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1433 90),(R (R Z5055 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2285,(R Z5702 u117 117),Z2285,Z2285⟩,⟨Z3390,Z6901,Z3390,Z3390⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4726 u63 63) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1749,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1749,Z1749⟩,⟨(R u57 Z2518 57),(R Z5783 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z7106,Z3649,Z3649⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4854 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1968,(R Z5299 u117 117),Z1968,Z1968⟩,⟨(R u126 Z2809 126),(R (R Z5872 u63 63) u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3826,Z7289,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R Z7588 u28 28),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z5447,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2876 u127 127),(R Z6721 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4242,(R (R Z7760 u28 28) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1201,Z4993,Z1201,Z1201⟩,⟨Z2221,(R (R Z5637 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u62 Z3181 62),(R (R Z6841 u28 28) u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4587 u63 63) u127 127),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1585,(R Z5120 u84 84),Z1585,Z1585⟩,⟨(R u62 Z2365 62),(R Z5726 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3452,(R Z6975 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4765 u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1791,Z5247,Z1791,Z1791⟩,⟨(R u82 Z2605 82),Z5808,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3716,(R Z7147 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3990 u76 76),Z7619,(R u65 Z29 65)⟩,⟨Z1076,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z1076,Z1076⟩,⟨Z2054,Z5478,Z2054,Z2054⟩,⟨(R u57 Z2936 57),(R Z6743 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z295,Z4362,Z7814,Z295⟩,⟨(R u57 Z1251 57),Z5016,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2247,Z5658,Z2247,Z2247⟩,⟨(R u126 Z3306 126),(R Z6863 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z493,(R (R (R Z4647 u63 63) u109 109) u127 127),Z493,Z493⟩,⟨(R u80 Z1651 80),(R (R Z5144 u84 84) u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2426 u63 63),(R (R Z5746 u63 63) u127 127),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3519,Z7012,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R Z4807 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1860 116),Z5265,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2697 116),(R (R Z5833 u109 109) u117 117),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3756,Z7223,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7696 u28 28),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),Z4926,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2151,(R (R (R Z5505 u63 63) u117 117) u127 127),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6767,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4478,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1384,Z5036,Z1384,Z1384⟩,⟨Z2264,(R (R Z5679 u63 63) u127 127),Z2264,Z2264⟩,⟨Z3359,Z6888,Z3359,Z3359⟩⟩,⟨⟨Z545,(R (R Z4690 u63 63) u127 127),Z545,Z545⟩,⟨Z1720,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1720,Z1720⟩,⟨Z2481,(R Z5765 u109 109),Z2481,Z2481⟩,⟨Z3616,Z7047,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z823 1),(R Z4842 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1936,(R (R Z5284 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2744,(R Z5857 u117 117),Z2744,Z2744⟩,⟨Z3786,(R Z7265 u99 99),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z156,(R Z4162 u84 84),(R Z7738 u28 28),Z156⟩,⟨(R u71 Z1167 71),Z4959,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2183 u122 122),(R Z5613 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6817,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4534,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5061 u84 84),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2292 u76 76),(R (R Z5706 u63 63) u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3420,(R Z6912 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z652,(R (R Z4730 u63 63) u127 127),Z652,Z652⟩,⟨Z1753,Z5216,Z1753,Z1753⟩,⟨(R u121 Z2541 121),(R (R Z5787 u63 63) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,Z7117,Z3661,Z3661⟩⟩,⟨⟨Z917,(R Z4859 u76 76),Z917,Z917⟩,⟨(R Z1973 u104 104),(R Z5303 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2816 126),Z5979,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3830,Z7335,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R (R Z7592 u28 28) u104 104),(R u1 Z16 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z4885 u76 76) u117 117),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2035,Z5458,Z2035,Z2035⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6726 u104 104),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4250 u63 63) u127 127),(R Z7767 u28 28),Z247⟩,⟨Z1212,Z4999,Z1212,Z1212⟩,⟨Z2234,(R Z5643 u117 117),Z2234,Z2234⟩,⟨(R u62 Z3192 62),(R Z6847 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z455,Z4598,Z455,Z455⟩,⟨Z1606,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1606,Z1606⟩,⟨(R u126 Z2388 126),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,Z6984,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R Z4773 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,Z5252,Z1822,Z1822⟩,⟨Z2633,Z5814,Z2633,Z2633⟩,⟨Z3725,(R Z7154 u99 99),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4004 u76 76),(R Z7633 u28 28),(R u65 Z33 65)⟩,⟨(R Z1099 u18 18),(R Z4904 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u57 Z2089 57),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z6751,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4423,(R (R Z7823 u99 99) u104 104),(R u7 Z304 7)⟩,⟨Z1353,(R (R Z5020 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2251,(R (R Z5662 u63 63) u127 127),Z2251,Z2251⟩,⟨Z3319,(R Z6868 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z500,(R Z4660 u117 117),Z500,Z500⟩,⟨(R u1 Z1663 1),(R Z5150 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5751 u63 63) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3528,(R Z7022 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1879,(R Z5269 u109 109),Z1879,Z1879⟩,⟨(R u116 Z2704 116),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3760,(R Z7241 u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,Z7708,(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z4930,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2160,Z5587,Z2160,Z2160⟩,⟨(R u57 Z3022 57),(R Z6774 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4490,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1388 u89 89),Z5042,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2270,Z5690,Z2270,Z2270⟩,⟨Z3376,Z6892,Z3376,Z3376⟩⟩,⟨⟨Z561,Z4702,Z561,Z561⟩,⟨Z1729,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1729,Z1729⟩,⟨(R u80 Z2490 80),(R Z5770 u117 117),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3620,Z7056,Z3620,Z3620⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4846 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1945,(R Z5289 u109 109),Z1945,Z1945⟩,⟨(R u62 Z2780 62),(R (R Z5861 u63 63) u127 127),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3805,(R (R Z7273 u99 99) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7743 u28 28) u104 104),Z163⟩,⟨(R u71 Z1174 71),Z4979,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2188 u122 122),Z5618,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u116 Z3102 116),(R Z6824 u104 104),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z387,Z4546,Z387,Z387⟩,⟨(R u62 Z1516 62),(R Z5068 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2316,Z5710,Z2316,Z2316⟩,⟨Z3427,Z6921,Z3427,Z3427⟩⟩,⟨⟨(R Z675 u16 16),(R Z4738 u76 76),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1758,(R (R Z5221 u63 63) u127 127),Z1758,Z1758⟩,⟨(R Z2556 u117 117),(R (R Z5792 u109 109) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3675,(R Z7123 u104 104),Z3675,Z3675⟩⟩,⟨⟨Z924,(R (R Z4864 u76 76) u117 117),Z924,Z924⟩,⟨Z1977,(R Z5308 u117 117),Z1977,Z1977⟩,⟨Z2826,Z6127,Z2826,Z2826⟩,⟨Z3839,(R Z7356 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3903 u84 84),(R Z7605 u99 99),(R u65 Z20 65)⟩,⟨(R Z1044 u29 29),(R Z4889 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2044,(R Z5465 u109 109),Z2044,Z2044⟩,⟨Z2908,Z6735,Z2908,Z2908⟩⟩,⟨⟨Z270,Z4326,(R (R Z7777 u99 99) u104 104),Z270⟩,⟨Z1224,Z5006,Z1224,Z1224⟩,⟨(R Z2239 u99 99),Z5650,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3202 126),Z6852,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 Z472 90),Z4610,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5132 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R (R Z5737 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,Z6988,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4777 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1829,(R (R Z5257 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u116 Z2643 116),(R Z5821 u109 109),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3733,Z7159,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4016 u76 76),(R (R Z7668 u99 99) u104 104),(R u1 Z39 1)⟩,⟨(R u82 Z1103 82),(R Z4910 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2112 121),Z5492,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),Z6755,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4466 u63 63) u127 127),(R Z7829 u99 99),(R u71 Z318 71)⟩,⟨Z1361,Z5027,Z1361,Z1361⟩,⟨Z2255,(R Z5668 u117 117),Z2255,Z2255⟩,⟨Z3333,(R Z6874 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z518,(R (R Z4671 u63 63) u127 127),Z518,Z518⟩,⟨(R u1 Z1675 1),(R Z5155 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2452 u127 127),Z5755,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3545,Z7033,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z804 80),(R Z4831 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1920 u117 117),Z5274,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R (R Z5846 u63 63) u127 127),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3764,(R Z7249 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4102,Z7719,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z4934,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z5596,Z2164,Z2164⟩,⟨(R u121 Z3046 121),(R Z6808 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4500 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1393 u89 89),(R (R Z5050 u63 63) u127 127),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2276,(R Z5694 u117 117),Z2276,Z2276⟩,⟨Z3384,(R Z6896 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1739,(R (R Z5187 u84 84) u117 117),Z1739,Z1739⟩,⟨Z2507,Z5777,Z2507,Z2507⟩,⟨Z3642,(R Z7100 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R Z4850 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1955,Z5295,Z1955,Z1955⟩,⟨(R u62 Z2787 62),(R (R Z5868 u63 63) u127 127),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3821,Z7280,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4196,(R (R (R Z7749 u28 28) u99 99) u104 104),(R Z189 u76 76)⟩,⟨Z1183,Z4984,Z1183,Z1183⟩,⟨Z2198,(R (R Z5624 u63 63) u127 127),Z2198,Z2198⟩,⟨Z3107,Z6831,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z401 1),Z4562,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1558,(R Z5092 u84 84),Z1558,Z1558⟩,⟨Z2348,Z5714,Z2348,Z2348⟩,⟨Z3437,Z6928,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z680 80),(R Z4742 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1762,Z5238,Z1762,Z1762⟩,⟨(R (R Z2584 u18 18) u52 52),Z5796,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3691,(R (R Z7130 u28 28) u99 99),Z3691,Z3691⟩⟩,⟨⟨Z938,(R Z4869 u76 76),Z938,Z938⟩,⟨(R u7 Z1987 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,(R Z6493 u28 28),Z2848,Z2848⟩,⟨Z3860,(R (R Z7378 u99 99) u104 104),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z7574,(R u1 Z5 1)⟩,⟨Z958,(R (R (R Z4875 u63 63) u76 76) u127 127),Z958,Z958⟩,⟨(R u7 Z1996 7),Z5443,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6715,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4218,(R Z7755 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,Z4989,Z1197,Z1197⟩,⟨Z2213,Z5632,Z2213,Z2213⟩,⟨(R Z3120 u122 122),Z6838,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4578,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1581 93),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 Z2360 62),(R Z5721 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,Z6967,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4755 u76 76) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1787,Z5244,Z1787,Z1787⟩,⟨(R u116 Z2598 116),Z5804,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3712,Z7141,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3978 u76 76) u84 84),(R Z7614 u99 99),(R u65 Z26 65)⟩,⟨(R u93 Z1054 93),(R Z4895 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2050,(R Z5473 u109 109),Z2050,Z2050⟩,⟨(R u116 Z2922 116),Z6740,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z292,Z4346,(R Z7808 u104 104),Z292⟩,⟨Z1232,(R Z5013 u109 109),Z1232,Z1232⟩,⟨Z2244,(R Z5655 u109 109),Z2244,Z2244⟩,⟨(R u126 Z3303 126),Z6859,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4635 u109 109) u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u80 Z1642 80),(R Z5138 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2405,(R (R Z5742 u63 63) u127 127),Z2405,Z2405⟩,⟨Z3512,(R Z6998 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1844 u52 52),Z5262,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2693 116),(R (R Z5828 u109 109) u117 117),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3741,Z7169,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4034 u76 76) u117 117),(R (R Z7690 u28 28) u99 99),(R u65 Z63 65)⟩,⟨(R u82 Z1114 82),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2131 u109 109),Z5500,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z6760,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4472,(R Z7845 u104 104),(R u71 Z324 71)⟩,⟨Z1375,(R Z5033 u109 109),Z1375,Z1375⟩,⟨Z2260,(R Z5676 u117 117),Z2260,Z2260⟩,⟨Z3353,Z6882,Z3353,Z3353⟩⟩,⟨⟨(R Z541 u76 76),Z4682,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5165 u84 84) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5761 u109 109),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3611,(R Z7043 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4839 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1925,Z5279,Z1925,Z1925⟩,⟨Z2735,(R Z5853 u117 117),Z2735,Z2735⟩,⟨Z3782,(R Z7256 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4142 u84 84),(R (R Z7734 u28 28) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),Z4956,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,(R (R Z5607 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u121 Z3060 121),(R Z6813 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4512 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5056 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2289,(R Z5703 u117 117),Z2289,Z2289⟩,⟨Z3412,(R Z6907 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4727 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1750,Z5210,Z1750,Z1750⟩,⟨(R u57 Z2521 57),(R Z5784 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3651,Z7107,Z3651,Z3651⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z4855 u76 76) u117 117),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1969,Z5300,Z1969,Z1969⟩,⟨(R u126 Z2812 126),Z5957,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3827,Z7291,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R Z7589 u28 28),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R (R Z4881 u76 76) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),Z5452,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6723,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4244,(R (R Z7762 u28 28) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R Z4994 u109 109),Z1203,Z1203⟩,⟨Z2222,Z5638,Z2222,Z2222⟩,⟨(R u62 Z3182 62),(R (R Z6843 u28 28) u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z440,(R (R Z4588 u63 63) u127 127),Z440,Z440⟩,⟨(R u93 Z1590 93),(R Z5121 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 Z2367 62),(R (R Z5728 u109 109) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3454,Z6976,Z3454,Z3454⟩⟩,⟨⟨Z705,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z705,Z705⟩,⟨Z1818,Z5248,Z1818,Z1818⟩,⟨Z2613,(R (R Z5810 u63 63) u127 127),Z2613,Z2613⟩,⟨Z3718,Z7148,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3991 u76 76),(R Z7623 u104 104),(R u65 Z30 65)⟩,⟨Z1078,(R Z4901 u76 76),Z1078,Z1078⟩,⟨Z2055,Z5479,Z2055,Z2055⟩,⟨(R u57 Z2938 57),Z6744,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z296,(R (R Z4366 u63 63) u127 127),(R (R Z7818 u99 99) u104 104),Z296⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5017 u117 117),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2248,(R Z5659 u117 117),Z2248,Z2248⟩,⟨(R Z3315 u127 127),(R (R Z6864 u99 99) u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z496,(R (R (R Z4648 u63 63) u109 109) u127 127),Z496,Z496⟩,⟨(R u80 Z1652 80),(R Z5146 u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2427 u63 63),(R Z5747 u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3521,(R Z7016 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R Z4808 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1864 116),Z5266,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2698 116),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3757,Z7224,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7698 u99 99),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1129,Z4927,Z1129,Z1129⟩,⟨Z2154,Z5506,Z2154,Z2154⟩,⟨Z3018,Z6771,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),Z4480,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1385,(R Z5038 u117 117),Z1385,Z1385⟩,⟨Z2267,(R Z5680 u109 109),Z2267,Z2267⟩,⟨Z3372,Z6889,Z3372,Z3372⟩⟩,⟨⟨Z548,(R (R Z4691 u63 63) u127 127),Z548,Z548⟩,⟨Z1723,(R (R Z5174 u84 84) u117 117),Z1723,Z1723⟩,⟨(R u80 Z2484 80),(R Z5766 u109 109),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3617,(R Z7048 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z825 1),(R Z4843 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1937,(R Z5285 u109 109),Z1937,Z1937⟩,⟨Z2772,(R Z5858 u117 117),Z2772,Z2772⟩,⟨Z3789,Z7266,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z158,(R Z4166 u84 84),(R Z7740 u28 28),Z158⟩,⟨(R u71 Z1169 71),Z4960,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2185 u122 122),Z5614,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6818,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4537 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5063 u84 84),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2293 u76 76),(R (R Z5707 u63 63) u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3422,Z6913,Z3422,Z3422⟩⟩,⟨⟨Z657,(R (R Z4731 u63 63) u127 127),Z657,Z657⟩,⟨Z1755,Z5217,Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R (R Z5788 u63 63) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7118 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z919,(R (R Z4860 u76 76) u109 109),Z919,Z919⟩,⟨(R Z1974 u104 104),Z5304,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2818 126),Z6005,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3832,Z7339,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R Z7593 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4886 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2038,Z5462,Z2038,Z2038⟩,⟨(R (R Z2900 u52 52) u64 64),Z6727,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z267,(R (R Z4251 u63 63) u127 127),(R Z7769 u99 99),Z267⟩,⟨Z1217,Z5000,Z1217,Z1217⟩,⟨(R Z2236 u99 99),(R (R Z5646 u63 63) u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u62 Z3193 62),Z6848,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z462,Z4602,Z462,Z462⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5127 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z5732,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,(R Z6985 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4774 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1823,(R Z5254 u117 117),Z1823,Z1823⟩,⟨(R Z2635 u52 52),(R (R Z5815 u63 63) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3727,(R Z7155 u99 99),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4006 u76 76),Z7639,(R u65 Z34 65)⟩,⟨Z1100,(R Z4906 u84 84),Z1100,Z1100⟩,⟨(R u57 Z2091 57),Z5488,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2942 57),Z6752,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4434,(R (R Z7824 u99 99) u104 104),(R u7 Z308 7)⟩,⟨Z1355,Z5022,Z1355,Z1355⟩,⟨Z2252,Z5663,Z2252,Z2252⟩,⟨Z3321,(R Z6869 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z503,Z4662,Z503,Z503⟩,⟨(R u1 Z1666 1),(R Z5151 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u109 109),(R (R Z5752 u63 63) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3530,Z7023,Z3530,Z3530⟩⟩,⟨⟨(R u80 Z798 80),(R Z4826 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1885,Z5270,Z1885,Z1885⟩,⟨(R u116 Z2706 116),(R Z5839 u117 117),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3761,Z7244,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4086,(R (R Z7713 u99 99) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1139 7),Z4931,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,Z5589,Z2161,Z2161⟩,⟨(R u57 Z3032 57),Z6775,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4491,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1389 u89 89),(R Z5043 u117 117),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2271,Z5691,Z2271,Z2271⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4706 u63 63) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1732,(R (R Z5179 u84 84) u117 117),Z1732,Z1732⟩,⟨(R u80 Z2493 80),Z5772,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3632,Z7062,Z3632,Z3632⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4847 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1948,(R Z5290 u109 109),Z1948,Z1948⟩,⟨(R u62 Z2781 62),(R (R Z5862 u63 63) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3806,(R Z7274 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7744 u28 28),Z164⟩,⟨(R u71 Z1175 71),Z4980,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨Z3104,Z6825,Z3104,Z3104⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4550 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1520 62),(R Z5070 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2318,Z5711,Z2318,Z2318⟩,⟨Z3428,Z6924,Z3428,Z3428⟩⟩,⟨⟨(R Z676 u16 16),(R Z4739 u76 76),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1759,Z5235,Z1759,Z1759⟩,⟨Z2560,(R Z5793 u109 109),Z2560,Z2560⟩,⟨Z3677,Z7124,Z3677,Z3677⟩⟩,⟨⟨Z926,(R Z4866 u76 76),Z926,Z926⟩,⟨(R u7 Z1981 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2829,(R Z6149 u104 104),Z2829,Z2829⟩,⟨Z3854,(R Z7358 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,(R Z7607 u104 104),(R u65 Z21 65)⟩,⟨Z1046,(R (R Z4890 u76 76) u117 117),Z1046,Z1046⟩,⟨Z2046,Z5467,Z2046,Z2046⟩,⟨(R u116 Z2909 116),Z6736,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z287,Z4330,(R (R Z7798 u99 99) u104 104),Z287⟩,⟨Z1228,Z5007,Z1228,Z1228⟩,⟨(R Z2240 u99 99),(R (R Z5651 u63 63) u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3207 126),Z6853,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z473,Z4614,Z473,Z473⟩,⟨Z1637,(R (R Z5134 u84 84) u117 117),Z1637,Z1637⟩,⟨(R Z2396 u109 109),Z5738,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3506,(R Z6993 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4778 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1831,Z5258,Z1831,Z1831⟩,⟨(R u116 Z2644 116),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3735,(R Z7163 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4022 u76 76),(R Z7669 u99 99),(R u1 Z40 1)⟩,⟨Z1106,(R (R Z4913 u84 84) u109 109),Z1106,Z1106⟩,⟨(R u121 Z2117 121),(R (R Z5493 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2948 57),Z6756,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4467 u63 63) u127 127),(R Z7831 u99 99),(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),(R (R Z5028 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2256,Z5670,Z2256,Z2256⟩,⟨Z3335,(R Z6875 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z519,Z4674,Z519,Z519⟩,⟨(R u65 Z1692 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5757 u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3574,Z7035,Z3574,Z3574⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4832 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5275,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z5847 u117 117),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨Z3775,(R (R Z7250 u28 28) u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R Z7723 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z4935,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,(R (R Z5597 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u121 Z3047 121),Z6809,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4502,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1421 90),(R Z5051 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2279,Z5696,Z2279,Z2279⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩,⟨⟨Z599,(R (R (R Z4719 u63 63) u117 117) u127 127),Z599,Z599⟩,⟨Z1740,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1740,Z1740⟩,⟨(R u57 Z2509 57),(R (R Z5778 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7101,Z3644,Z3644⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z4851 u76 76) u109 109),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1956,Z5296,Z1956,Z1956⟩,⟨(R u62 Z2789 62),(R Z5869 u117 117),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3823,(R Z7283 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4204,(R (R Z7750 u28 28) u99 99),(R Z190 u84 84)⟩,⟨Z1187,Z4985,Z1187,Z1187⟩,⟨Z2207,(R Z5625 u109 109),Z2207,Z2207⟩,⟨(R u116 Z3114 116),(R Z6832 u99 99),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4566,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1559,(R Z5095 u84 84),Z1559,Z1559⟩,⟨(R u62 Z2351 62),Z5715,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3439,Z6959,Z3439,Z3439⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4743 u76 76) u109 109),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1763,Z5240,Z1763,Z1763⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z5798 u117 117),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3696,(R (R Z7132 u28 28) u104 104),Z3696,Z3696⟩⟩,⟨⟨Z940,(R Z4870 u76 76),Z940,Z940⟩,⟨(R u7 Z1990 7),Z5431,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2849 u63 63),(R Z6495 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z3861,Z7384,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R Z7578 u28 28),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R (R Z4876 u76 76) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z5444,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2874 u117 117),Z6719,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4237 u117 117),(R Z7756 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1199,(R (R Z4990 u63 63) u127 127),Z1199,Z1199⟩,⟨Z2216,(R Z5634 u117 117),Z2216,Z2216⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1582 93),(R Z5115 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 Z2362 62),(R (R Z5724 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,Z6970,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4756 u76 76) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1788,Z5245,Z1788,Z1788⟩,⟨(R u116 (R u82 Z2599 82) 116),(R (R Z5806 u63 63) u127 127),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,⟨Z3713,(R Z7145 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3979 u76 76) u84 84),(R Z7615 u99 99),(R u65 Z27 65)⟩,⟨(R u93 Z1060 93),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2052,Z5474,Z2052,Z2052⟩,⟨(R Z2928 u104 104),(R Z6741 u99 99),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z293,Z4350,(R Z7809 u104 104),Z293⟩,⟨(R Z1233 u84 84),Z5014,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2245,Z5656,Z2245,Z2245⟩,⟨(R u126 Z3304 126),Z6860,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4642 u109 109),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u80 Z1649 80),(R (R Z5140 u84 84) u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2408,(R Z5743 u117 117),Z2408,Z2408⟩,⟨Z3515,(R Z7000 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z746 71),(R Z4803 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1858 116),Z5263,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2694 116),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3750,Z7171,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4038 u76 76),(R (R Z7692 u28 28) u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1115 82),Z4922,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2136,(R (R Z5502 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6761,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4474,(R Z7847 u104 104),(R u71 Z325 71)⟩,⟨Z1376,(R Z5034 u109 109),Z1376,Z1376⟩,⟨Z2261,Z5677,Z2261,Z2261⟩,⟨Z3355,Z6884,Z3355,Z3355⟩⟩,⟨⟨(R Z543 u76 76),Z4686,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1706 u99 99),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5762 u109 109),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3613,Z7044,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4840 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1928,(R Z5281 u117 117),Z1928,Z1928⟩,⟨Z2740,Z5854,Z2740,Z2740⟩,⟨Z3783,(R Z7258 u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z153,(R Z4150 u84 84),(R (R Z7736 u28 28) u104 104),Z153⟩,⟨(R u71 Z1163 71),Z4957,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z5610,Z2177,Z2177⟩,⟨(R Z3069 u127 127),Z6814,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4514,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1487 93),(R Z5058 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2290 u76 76),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3413,Z6909,Z3413,Z3413⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4728 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1751,Z5211,Z1751,Z1751⟩,⟨(R u57 Z2522 57),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3653,(R Z7111 u99 99),Z3653,Z3653⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z4856 u76 76),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1971 u104 104),Z5301,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2813 126),Z5959,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3828,(R Z7322 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R (R Z7590 u28 28) u99 99),(R u1 Z14 1)⟩,⟨Z976,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),Z976,Z976⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5453 u63 63) u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2878,(R Z6724 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4246,(R Z7763 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1206,Z4995,Z1206,Z1206⟩,⟨Z2225,Z5640,Z2225,Z2225⟩,⟨(R u62 Z3183 62),(R Z6844 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z444,(R Z4590 u109 109),Z444,Z444⟩,⟨(R u93 Z1591 93),(R Z5124 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 Z2368 62),(R Z5729 u109 109),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3456,(R Z6977 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R Z4771 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z5249,Z1819,Z1819⟩,⟨Z2629,(R Z5811 u117 117),Z2629,Z2629⟩,⟨Z3719,(R Z7152 u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3999 u76 76),Z7627,(R u65 Z31 65)⟩,⟨Z1079,(R (R (R Z4902 u63 63) u76 76) u127 127),Z1079,Z1079⟩,⟨Z2083,(R (R Z5480 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z6745,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z298,(R (R Z4367 u63 63) u127 127),(R Z7820 u99 99),Z298⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5018,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2249,Z5660,Z2249,Z2249⟩,⟨Z3317,(R Z6865 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z497,Z4650,Z497,Z497⟩,⟨(R Z1654 u94 94),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2432,(R Z5748 u117 117),Z2432,Z2432⟩,⟨Z3524,(R Z7018 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z787 80),(R Z4810 u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5267 u63 63) u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u116 Z2700 116),(R Z5835 u109 109),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3758,Z7234,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4051 u84 84),(R Z7705 u99 99),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z4928,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2157,(R (R Z5507 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u57 Z3020 57),(R Z6772 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4482 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1386,Z5040,Z1386,Z1386⟩,⟨Z2268,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2268,Z2268⟩,⟨Z3373,Z6890,Z3373,Z3373⟩⟩,⟨⟨Z550,(R (R Z4692 u63 63) u127 127),Z550,Z550⟩,⟨Z1724,(R Z5175 u84 84),Z1724,Z1724⟩,⟨Z2486,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2486,Z2486⟩,⟨Z3618,Z7049,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z827 1),(R Z4844 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1940,(R Z5286 u109 109),Z1940,Z1940⟩,⟨(R u62 Z2774 62),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3801,(R Z7267 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z161,(R Z4170 u84 84),(R (R Z7741 u28 28) u99 99),Z161⟩,⟨(R u71 Z1171 71),Z4964,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2186 u122 122),(R (R Z5616 u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6822 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4539 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5064 u84 84),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2294 u76 76),Z5708,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3424,Z6919,Z3424,Z3424⟩⟩,⟨⟨Z660,(R (R Z4732 u63 63) u127 127),Z660,Z660⟩,⟨Z1756,(R Z5218 u117 117),Z1756,Z1756⟩,⟨(R u121 Z2547 121),(R Z5789 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,(R Z7121 u99 99),Z3671,Z3671⟩⟩,⟨⟨Z921,(R Z4861 u76 76),Z921,Z921⟩,⟨Z1975,(R (R Z5306 u63 63) u127 127),Z1975,Z1975⟩,⟨(R Z2821 u117 117),Z6029,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3833,Z7349,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R Z7594 u28 28),(R u1 Z18 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z4887 u76 76),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2041,(R (R Z5463 u63 63) u127 127),Z2041,Z2041⟩,⟨(R (R Z2904 u52 52) u64 64),Z6730,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z268,(R (R Z4252 u63 63) u127 127),(R Z7771 u104 104),Z268⟩,⟨Z1222,(R (R Z5001 u63 63) u127 127),Z1222,Z1222⟩,⟨(R Z2237 u99 99),(R Z5648 u117 117),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6849 u99 99),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4606 u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5128 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2391 126),(R Z5734 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,Z6986,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z4775 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,Z5255,Z1825,Z1825⟩,⟨(R Z2637 u52 52),(R (R Z5816 u63 63) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3729,(R Z7157 u99 99),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4010 u76 76),(R (R Z7645 u28 28) u99 99),(R u1 Z36 1)⟩,⟨(R Z1101 u18 18),(R Z4908 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u57 Z2093 57),Z5489,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2943 57),Z6753,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4442,(R (R Z7826 u99 99) u104 104),(R u7 Z310 7)⟩,⟨Z1358,Z5023,Z1358,Z1358⟩,⟨Z2253,Z5665,Z2253,Z2253⟩,⟨Z3326,Z6870,Z3326,Z3326⟩⟩,⟨⟨Z514,Z4666,Z514,Z514⟩,⟨(R u1 Z1672 1),(R (R Z5153 u84 84) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5753 u109 109),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3531,Z7026,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z799 80),(R Z4828 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1888,Z5271,Z1888,Z1888⟩,⟨(R u116 Z2709 116),(R (R Z5842 u63 63) u127 127),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3762,Z7245,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,Z4088,(R Z7714 u99 99),Z88⟩,⟨(R u7 Z1141 7),Z4932,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2162,Z5591,Z2162,Z2162⟩,⟨(R u57 Z3033 57),Z6806,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4494,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1390 u89 89),(R (R Z5046 u63 63) u127 127),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2273,(R (R Z5692 u63 63) u127 127),Z2273,Z2273⟩,⟨Z3380,(R Z6894 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4707 u63 63) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1734,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1734,Z1734⟩,⟨(R u80 Z2499 80),(R (R Z5773 u63 63) u127 127),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3633,Z7096,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1949,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1949,Z1949⟩,⟨(R u62 Z2783 62),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3808,(R Z7278 u104 104),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z166,(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7745 u28 28),Z166⟩,⟨Z1177,Z4982,Z1177,Z1177⟩,⟨Z2194,Z5620,Z2194,Z2194⟩,⟨(R u116 Z3105 116),Z6828,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4551 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1521 u26 26) u29 29),(R Z5071 u84 84),(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2319,Z5712,Z2319,Z2319⟩,⟨Z3430,(R Z6925 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z677,(R Z4740 u76 76),Z677,Z677⟩,⟨Z1760,Z5236,Z1760,Z1760⟩,⟨(R Z2581 u52 52),(R Z5794 u109 109),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3689,Z7127,Z3689,Z3689⟩⟩,⟨⟨Z932,(R (R (R Z4867 u63 63) u76 76) u127 127),Z932,Z932⟩,⟨(R u7 Z1984 7),Z5310,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,(R Z6151 u104 104),Z2838,Z2838⟩,⟨Z3858,(R Z7370 u99 99),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3927,Z7608,(R u65 Z22 65)⟩,⟨(R Z1047 u29 29),(R Z4891 u76 76),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2047,(R Z5469 u117 117),Z2047,Z2047⟩,⟨(R u116 Z2911 116),Z6737,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z288,Z4334,(R Z7799 u99 99),Z288⟩,⟨(R Z1229 u84 84),(R Z5008 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2241 u99 99),(R (R Z5652 u63 63) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z6856 u99 99),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4618 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u80 Z1638 80),(R Z5135 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2401,(R Z5739 u117 117),Z2401,Z2401⟩,⟨Z3508,(R Z6995 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4780 u76 76) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1833,Z5259,Z1833,Z1833⟩,⟨(R u116 Z2646 116),(R (R Z5824 u109 109) u117 117),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3737,(R Z7164 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4024 u76 76),Z7684,(R u1 Z42 1)⟩,⟨(R u82 Z1108 82),(R Z4914 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2119 121),Z5494,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),(R Z6757 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4468 u63 63) u127 127),(R Z7834 u104 104),(R u71 Z320 71)⟩,⟨Z1372,(R Z5029 u109 109),Z1372,Z1372⟩,⟨Z2257,(R (R Z5671 u63 63) u127 127),Z2257,Z2257⟩,⟨Z3337,(R Z6877 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z535,(R Z4677 u117 117),Z535,Z535⟩,⟨(R u65 Z1694 65),(R Z5162 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z5758,Z2454,Z2454⟩,⟨Z3599,Z7040,Z3599,Z3599⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4835 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5276 u63 63) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3776,(R (R Z7252 u28 28) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4118 u63 63) u127 127),Z7727,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z4936 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2167,Z5601,Z2167,Z2167⟩,⟨(R u121 Z3048 121),Z6810,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4506,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1424 90),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2280,(R (R Z5697 u63 63) u127 127),Z2280,Z2280⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1743,(R Z5190 u84 84),Z1743,Z1743⟩,⟨(R u57 Z2512 57),(R Z5779 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7102 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u82 Z897 82),(R Z4852 u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1957,(R (R Z5297 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u62 Z2790 62),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3824,(R Z7284 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4206,(R (R Z7751 u28 28) u99 99),(R (R Z191 u76 76) u84 84)⟩,⟨Z1189,Z4986,Z1189,Z1189⟩,⟨Z2209,(R Z5626 u109 109),Z2209,Z2209⟩,⟨(R u116 Z3115 116),Z6833,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4570,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u29 29),(R Z5096 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2354 62),(R (R Z5716 u63 63) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,(R Z6961 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z683,(R Z4745 u76 76),Z683,Z683⟩,⟨Z1764,Z5241,Z1764,Z1764⟩,⟨(R u116 Z2589 116),Z5800,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3707,(R Z7133 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z941,(R Z4871 u76 76),Z941,Z941⟩,⟨(R u7 Z1992 7),Z5434,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2850 u63 63),Z6529,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3862,(R Z7568 u28 28),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,Z7584,(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z4877 u76 76) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),Z5445,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6720,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4239 u117 117),(R (R Z7759 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,Z4991,Z1200,Z1200⟩,⟨Z2219,Z5635,Z2219,Z2219⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6840 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4586 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1584,(R (R Z5119 u84 84) u109 109),Z1584,Z1584⟩,⟨(R u62 Z2364 62),(R Z5725 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3451,Z6974,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4763 u76 76) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1790,(R (R Z5246 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u116 (R u82 Z2602 82) 116),(R Z5807 u117 117),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,⟨Z3715,Z7146,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3983 u76 76),(R Z7617 u99 99),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R (R Z4898 u76 76) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2053,Z5475,Z2053,Z2053⟩,⟨(R u57 Z2935 57),Z6742,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z294,Z4358,Z7812,Z294⟩,⟨(R Z1234 u84 84),Z5015,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2246,Z5657,Z2246,Z2246⟩,⟨(R u126 Z3305 126),Z6862,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1650,(R Z5142 u84 84),Z1650,Z1650⟩,⟨Z2423,Z5744,Z2423,Z2423⟩,⟨Z3517,Z7010,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),(R Z4804 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1859,(R Z5264 u117 117),Z1859,Z1859⟩,⟨(R u116 Z2695 116),(R (R Z5832 u109 109) u117 117),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3753,(R Z7217 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4042 u76 76),(R Z7693 u28 28),(R u65 Z65 65)⟩,⟨(R u82 Z1121 82),Z4925,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2147,(R Z5503 u117 117),Z2147,Z2147⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6763,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4475,Z7850,(R u71 Z326 71)⟩,⟨Z1377,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1377,Z1377⟩,⟨Z2262,Z5678,Z2262,Z2262⟩,⟨Z3357,Z6885,Z3357,Z3357⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4689 u63 63) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1712,(R (R Z5169 u84 84) u109 109),Z1712,Z1712⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z5764 u109 109) u117 117),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3615,(R Z7046 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z811,(R (R Z4841 u76 76) u109 109),Z811,Z811⟩,⟨Z1931,Z5282,Z1931,Z1931⟩,⟨Z2741,(R (R Z5856 u63 63) u127 127),Z2741,Z2741⟩,⟨Z3784,Z7261,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z155,(R Z4154 u84 84),(R Z7737 u28 28),Z155⟩,⟨(R u71 Z1165 71),(R Z4958 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z5611,Z2180,Z2180⟩,⟨Z3071,Z6815,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4518,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5060 u84 84),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2291 u76 76),Z5705,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3415,Z6911,Z3415,Z3415⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4729 u63 63) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1752,Z5215,Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z5786,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3658,Z7114,Z3658,Z3658⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z4858 u63 63) u76 76) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z1972 u104 104),(R (R Z5302 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2815 126),Z5963,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3829,Z7328,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R Z7591 u28 28),(R u1 Z15 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z4883 u76 76),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2033,Z5457,Z2033,Z2033⟩,⟨Z2888,Z6725,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4249 u63 63) u127 127),(R Z7765 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,Z4997,Z1210,Z1210⟩,⟨Z2228,(R (R Z5642 u63 63) u127 127),Z2228,Z2228⟩,⟨(R u62 Z3191 62),(R Z6845 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z453,Z4594,Z453,Z453⟩,⟨(R Z1604 u127 127),(R Z5125 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2386 126),(R Z5730 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z6978,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),(R Z4772 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,Z5251,Z1820,Z1820⟩,⟨Z2632,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2632,Z2632⟩,⟨Z3722,(R (R Z7153 u99 99) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u76 76),Z7629,(R u65 Z32 65)⟩,⟨(R Z1098 u18 18),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u57 Z2086 57),(R Z5482 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),Z6747,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4368 u63 63) u127 127),(R Z7822 u99 99),(R u7 Z302 7)⟩,⟨Z1341,Z5019,Z1341,Z1341⟩,⟨Z2250,Z5661,Z2250,Z2250⟩,⟨Z3318,(R Z6866 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z499,Z4654,Z499,Z499⟩,⟨Z1659,(R Z5148 u84 84),Z1659,Z1659⟩,⟨Z2434,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2434,Z2434⟩,⟨Z3525,(R Z7021 u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u80 Z788 80),(R Z4811 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1871,Z5268,Z1871,Z1871⟩,⟨(R u116 Z2703 116),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3759,(R Z7238 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4062,(R Z7707 u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1135 7),(R Z4929 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2159,(R (R Z5508 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u57 Z3021 57),Z6773,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4486,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1387,(R (R Z5041 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2269,(R Z5689 u117 117),Z2269,Z2269⟩,⟨Z3375,(R Z6891 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z555,Z4698,Z555,Z555⟩,⟨Z1726,(R Z5176 u84 84),Z1726,Z1726⟩,⟨(R u80 Z2487 80),Z5768,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3619,Z7052,Z3619,Z3619⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4845 u76 76) u117 117),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1943,(R (R Z5288 u109 109) u117 117),Z1943,Z1943⟩,⟨(R u62 Z2777 62),Z5860,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3803,Z7268,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z162,(R Z4178 u84 84),(R Z7742 u28 28),Z162⟩,⟨(R u71 Z1172 71),(R (R Z4965 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2187 u122 122),(R Z5617 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6823,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4542,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u62 Z1515 62),(R Z5066 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2310,(R Z5709 u109 109),Z2310,Z2310⟩,⟨Z3425,Z6920,Z3425,Z3425⟩⟩,⟨⟨Z669,(R Z4734 u76 76),Z669,Z669⟩,⟨Z1757,Z5219,Z1757,Z1757⟩,⟨(R u121 Z2548 121),(R Z5790 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3674,Z7122,Z3674,Z3674⟩⟩,⟨⟨Z922,(R Z4862 u76 76),Z922,Z922⟩,⟨(R Z1976 u104 104),(R Z5307 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2825,Z6031,Z2825,Z2825⟩,⟨Z3835,(R Z7354 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3895 u76 76),(R Z7596 u28 28),(R u65 Z19 65)⟩,⟨Z1023,(R (R (R Z4888 u63 63) u76 76) u127 127),Z1023,Z1023⟩,⟨Z2042,Z5464,Z2042,Z2042⟩,⟨(R u116 Z2905 116),Z6731,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z269,Z4322,Z7772,Z269⟩,⟨Z1223,Z5002,Z1223,Z1223⟩,⟨Z2238,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2238,Z2238⟩,⟨(R u126 Z3201 126),(R Z6851 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4607 u117 117),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5130 u84 84) u109 109),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2393 126),Z5736,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R Z6987 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4776 u76 76) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,Z5256,Z1827,Z1827⟩,⟨(R u116 Z2640 116),(R Z5820 u109 109),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3732,(R Z7158 u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4014 u76 76),(R Z7651 u28 28),(R u1 Z37 1)⟩,⟨(R Z1102 u18 18),(R Z4909 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u57 Z2095 57),(R Z5490 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),(R Z6754 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4452,(R Z7827 u99 99),(R u7 Z317 7)⟩,⟨Z1360,Z5026,Z1360,Z1360⟩,⟨Z2254,Z5667,Z2254,Z2254⟩,⟨Z3328,Z6873,Z3328,Z3328⟩⟩,⟨⟨Z515,(R (R Z4670 u63 63) u127 127),Z515,Z515⟩,⟨(R u1 Z1674 1),(R Z5154 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5754,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3534,(R Z7027 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4830 u76 76) u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1893,(R Z5273 u117 117),Z1893,Z1893⟩,⟨(R u116 Z2713 116),(R Z5843 u117 117),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3763,(R Z7248 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4090 u109 109),(R Z7715 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4933 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2163,Z5595,Z2163,Z2163⟩,⟨(R u57 Z3034 57),Z6807,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R Z4498 u117 117),Z334,Z334⟩,⟨(R Z1391 u89 89),Z5048,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2274,Z5693,Z2274,Z2274⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4710 u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1735,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1735,Z1735⟩,⟨(R Z2501 u104 104),(R Z5775 u117 117),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3635,(R Z7097 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z853 65),(R Z4849 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1950,(R Z5294 u117 117),Z1950,Z1950⟩,⟨(R u62 Z2786 62),(R (R Z5867 u63 63) u127 127),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3818,Z7279,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4194,(R Z7747 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1182,(R Z4983 u109 109),Z1182,Z1182⟩,⟨Z2196,Z5622,Z2196,Z2196⟩,⟨(R u116 Z3106 116),(R Z6829 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4554,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1553,Z1553⟩,⟨Z2320,(R Z5713 u117 117),Z2320,Z2320⟩,⟨Z3434,Z6926,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z679 80),(R Z4741 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1761,Z5237,Z1761,Z1761⟩,⟨(R (R Z2582 u18 18) u52 52),(R (R (R Z5795 u63 63) u109 109) u127 127),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3690,(R Z7128 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z935,(R (R Z4868 u76 76) u109 109),Z935,Z935⟩,⟨(R u7 Z1986 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2847 u63 63),Z6191,(R Z2847 u63 63),(R Z2847 u63 63)⟩,⟨Z3859,Z7371,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R Z7612 u99 99),(R u65 Z23 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2048,Z5471,Z2048,Z2048⟩,⟨Z2913,(R Z6738 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z289,(R Z4338 u109 109),(R Z7800 u99 99),Z289⟩,⟨(R Z1230 u84 84),Z5009,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2242,Z5653,Z2242,Z2242⟩,⟨(R u126 Z3301 126),Z6857,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4619 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1639,(R Z5136 u84 84),Z1639,Z1639⟩,⟨Z2402,Z5740,Z2402,Z2402⟩,⟨Z3509,(R (R Z6996 u28 28) u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4781 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1836,(R Z5260 u109 109),Z1836,Z1836⟩,⟨(R u116 Z2648 116),(R Z5826 u109 109),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3738,(R Z7166 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4026 u76 76),(R Z7688 u28 28),(R u1 Z44 1)⟩,⟨(R u82 Z1109 82),(R Z4915 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u121 Z2123 121),(R Z5495 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),Z6758,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4470,Z7841,(R u71 Z321 71)⟩,⟨Z1373,(R Z5030 u109 109),Z1373,Z1373⟩,⟨Z2258,Z5673,Z2258,Z2258⟩,⟨Z3351,Z6878,Z3351,Z3351⟩⟩,⟨⟨Z538,(R Z4679 u117 117),Z538,Z538⟩,⟨(R u65 Z1695 65),(R Z5163 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z5759,Z2459,Z2459⟩,⟨Z3603,Z7041,Z3603,Z3603⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5277 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R (R Z5851 u63 63) u127 127),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨Z3778,(R Z7253 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4119 u63 63) u127 127),Z7729,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),Z4954,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z5602,Z2171,Z2171⟩,⟨(R u121 Z3058 121),(R Z6811 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4510 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1427,Z5054,Z1427,Z1427⟩,⟨Z2282,(R (R Z5701 u63 63) u127 127),Z2282,Z2282⟩,⟨Z3388,Z6900,Z3388,Z3388⟩⟩,⟨⟨Z621,Z4722,Z621,Z621⟩,⟨Z1746,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1746,Z1746⟩,⟨(R u57 Z2515 57),(R (R Z5782 u63 63) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,Z7103,Z3647,Z3647⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z4853 u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1960,Z5298,Z1960,Z1960⟩,⟨(R u62 Z2792 62),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3825,Z7287,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z194,Z4207,(R (R Z7753 u28 28) u99 99),Z194⟩,⟨Z1193,(R Z4987 u117 117),Z1193,Z1193⟩,⟨Z2210,(R Z5630 u109 109),Z2210,Z2210⟩,⟨Z3116,(R Z6834 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z418 65),(R Z4575 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5098 u84 84) u117 117),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u62 Z2356 62),Z5718,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,Z6963,Z3443,Z3443⟩⟩,⟨⟨Z685,(R (R (R Z4750 u63 63) u76 76) u127 127),Z685,Z685⟩,⟨Z1773,Z5242,Z1773,Z1773⟩,⟨(R u116 (R u82 Z2590 82) 116),(R (R Z5801 u63 63) u127 127),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3708,(R Z7134 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z942,(R (R Z4872 u76 76) u117 117),Z942,Z942⟩,⟨(R u7 Z1993 7),Z5436,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2851 u63 63),Z6713,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3863,(R Z7571 u99 99),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36628 ok36628)
