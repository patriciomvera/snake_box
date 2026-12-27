import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34890 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 127555698114586) (lf 90117)) (node (lf 88859811120685952419553286) (lf 8412535038512355262492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1958095) (lf 7822320307239519846454) (lf 1958095) (lf 1958095)) (node (lf 7584194667) (lf 8412697199984778100822) (lf 7584194667) (lf 7584194667))) (node (node (lf 702640716170477700) (lf 3539327) (lf 1071971072872398928) (lf 702640716170477700)) (node (lf 62126769446957) (lf 8634085118581622439964) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577650839) (lf 14227767354) (lf 16577650839) (lf 16577650839)) (node (lf 974965) (lf 1130514567211335702) (lf 974965) (lf 974965))) (node (node (lf 1286293) (lf 109960491499578) (lf 1286293) (lf 1286293)) (node (lf 1414163272302936090) (lf 1053958868151468072) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6510321693) (lf 8043744292016778559552) (lf 6510321693) (lf 6510321693)) (node (lf 2056413) (lf 138004280361054) (lf 2056413) (lf 2056413))) (node (node (lf 85837127663780156267462668) (lf 1053959967663112203) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430052547) (lf 8633977040986658373676) (lf 14430052547) (lf 14430052547)) (node (lf 59930162520133) (lf 9150639012831959007304) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522845) (lf 855766401967898636) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3506533) (lf 999903582021730342) (lf 1335443)) (node (lf 129204361732267) (lf 8043645193033766928412) (lf 129204361732267) (lf 129204361732267)) (node (lf 1008921229322158224) (lf 131953610063926) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584211047) (lf 8634085152666482901082) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433739) (lf 1053928081825431563) (lf 1044949475913236548) (lf 1433739)) (node (lf 1080961229026328720) (lf 1035922479140667432) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709622509781) (lf 981902372551442490) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056371) (lf 101166210785318) (lf 2056371) (lf 2056371))) (node (node (lf 10256777044239291965446) (lf 954868679756480523) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015575691422) (lf 1053968763756265512) (lf 105015575691422) (lf 105015575691422)) (node (lf 6376087631) (lf 8855464081656258527296) (lf 6376087631) (lf 6376087631)) (node (lf 3162371) (lf 7231871349203642138632) (lf 3162371) (lf 3162371))) (node (node (lf 1826975) (lf 1117015860944044043) (lf 1826975) (lf 1826975)) (node (lf 44535120437257) (lf 8486457131592242069548) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 136353804124246) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 7674638245168773726220) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1155205) (lf 3375473) (lf 999903582290165802) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 9150485866255372320796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698569923) (lf 8486484158687564480566) (lf 14698569923) (lf 14698569923)) (node (lf 8855513644349823500462) (lf 8855491120846208843872) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940557) (lf 128652189450280) (lf 14026940557) (lf 14026940557)) (node (lf 30239992635415) (lf 126450682773544) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930377) (lf 1053968763756265530) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798679) (lf 101166881873968) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139159) (lf 1117002668079775816) (lf 14564139159) (lf 14564139159)) (node (lf 5033730115) (lf 8855256905078282829868) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051153) (lf 8043735289215570313288) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 936849886690279432) (lf 3227913) (lf 3227913))) (node (node (lf 15100780689) (lf 864776894657396764) (lf 15100780689) (lf 15100780689)) (node (lf 128106595131529) (lf 8486511174787770613804) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 128658296356966) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 6124994653782087483412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109960827576452) (lf 3539321) (lf 107764891713604) (lf 109960827576452)) (node (lf 7449468967) (lf 8855392004271011168284) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573102740) (lf 1008911876090232890) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507192074417) (lf 1130525561388253192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 1116987273641295883) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1008916274136809512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733439179) (lf 117660629778496) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 130854232694894) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87421711769747) (lf 16643981323) (lf 87421711769747) (lf 87421711769747)) (node (lf 11953868501719538221060) (lf 7822284272944942678060) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913040483) (lf 8634058121173113978952) (lf 6913040483) (lf 6913040483)) (node (lf 3195157) (lf 1044953869933281288) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 7895981168451274506268) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 981884780365168694) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164705535475754) (lf 8855419056655101018196) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3178833) (lf 1071957876451164182) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 828755801064947750) (lf 155659)) (node (lf 127005875364007) (lf 954848888547131420) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396644407632502259728) (lf 8412616117599299239990) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7584194605) (lf 8412724221582542372950) (lf 7584194605) (lf 7584194605))) (node (node (lf 139275) (lf 85765799510027) (lf 127558248497246) (lf 139275)) (node (lf 91882494582086001678942224) (lf 8855464061865049227292) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106603593) (lf 15301640250) (lf 48934106603593) (lf 48934106603593)) (node (lf 974931) (lf 1130496975293464602) (lf 974931) (lf 974931))) (node (node (lf 1745045) (lf 119856096297018) (lf 1745045) (lf 1745045)) (node (lf 4094124077) (lf 1026938369496236072) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 8634040102376557953088) (lf 14832853149) (lf 14832853149)) (node (lf 140754267504860) (lf 828739306377019400) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 86322065875085) (lf 1117010364661170262) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503909065) (lf 117659287601196) (lf 15503909065) (lf 15503909065)) (node (lf 1603345246266892356) (lf 123159530176596) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3260711) (lf 7453178237092054122508) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3457383) (lf 8191237165519779430438) (lf 1089541)) (node (lf 8633859947400709554314) (lf 8633941003393546321948) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069898621072) (lf 8412670160794827784246) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7449960527) (lf 8634103167064992415834) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695919) (lf 1116978478823964700) (lf 1044953874765119568) (lf 1695919)) (node (lf 3959873587) (lf 864791188308672552) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509769) (lf 1117010363385823290) (lf 123709622509769) (lf 123709622509769)) (node (lf 1126035161941164210) (lf 1130517866820010022) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12282224791) (lf 1008911876090232843) (lf 12282224791) (lf 12282224791)) (node (lf 21475369020) (lf 1117021358502264872) (lf 21475369020) (lf 21475369020)) (node (lf 123710025195727) (lf 9150639008433912496192) (lf 123710025195727) (lf 123710025195727)) (node (lf 3252619) (lf 855777396815904776) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 1053967666459263076) (lf 12819095703) (lf 12819095703)) (node (lf 14564270277) (lf 8043744281021662281772) (lf 14564270277) (lf 14564270277)) (node (lf 15638257831) (lf 128657491050586) (lf 15638257831) (lf 15638257831)) (node (lf 3244337) (lf 936849886958714892) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1613957) (lf 3482023) (lf 936849889374634032) (lf 1613957)) (node (lf 97318390292621) (lf 123155772080156) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133264076869) (lf 8412724203990356328502) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974385) (lf 9150621013826612281444) (lf 1974385) (lf 1974385))) (node (node (lf 1712273) (lf 819749693805658119) (lf 1712273) (lf 1712273)) (node (lf 1396180759362289686) (lf 900825483422728232) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9150593986187843240136) (lf 1117021358502264890) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16712130775) (lf 1130514568956166192) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416360585) (lf 14362435670) (lf 12416360585) (lf 12416360585)) (node (lf 13624713411) (lf 11543199788) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348688) (lf 8634031099575349706824) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178765) (lf 1071957875511640072) (lf 3178765) (lf 3178765))) (node (node (lf 1843393) (lf 981870486713860124) (lf 1843393) (lf 1843393)) (node (lf 1663051) (lf 8486529189186280128556) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 136355146301546) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473729) (lf 104465953882132) (lf 3473729) (lf 3473729)))) (node (node (node (lf 352267) (lf 3391869) (lf 122058542874718) (lf 352267)) (node (lf 16040468655) (lf 8412679153700431380508) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856315822162) (lf 1080969471201902650) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 132507057856721) (lf 1130496974353940492) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7748434236364146507923) (lf 12214255627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 14362001448) (lf 1515703) (lf 1515703)) (node (lf 122610245001371) (lf 126456722931776) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531562716496056) (lf 138002669486160) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 711654513434574986) (lf 1008922874092453972) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182403) (lf 8412580083304722071596) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 8486511190180933402696) (lf 7181492323) (lf 7181492323)) (node (lf 3162391) (lf 6124985642184786214924) (lf 3162391) (lf 3162391))) (node (node (lf 1876131) (lf 8486276978811053899804) (lf 1876131) (lf 1876131)) (node (lf 7449747535) (lf 1080963973643714614) (lf 7449747535) (lf 7449747535)) (node (lf 131407546245347) (lf 8855446078252865290324) (lf 131407546245347) (lf 131407546245347)) (node (lf 3375445) (lf 7674755344256643710998) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 882806693175001126) (lf 77978150488493595035746308)) (node (lf 126456052433063) (lf 1026906483658801180) (lf 126456052433063) (lf 126456052433063)) (node (lf 123709085573321) (lf 9150485880549023481910) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906726117) (lf 8634103164865969160278) (lf 15906726117) (lf 15906726117))) (node (node (lf 647199) (lf 954848888546885643) (lf 999906882167226436) (lf 647199)) (node (lf 132503030849709) (lf 864785690750451752) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882121) (lf 16643981370) (lf 66526426882121) (lf 66526426882121)) (node (lf 679987) (lf 1130514567479771162) (lf 679987) (lf 679987))) (node (node (lf 14295408773) (lf 136347495383051) (lf 14295408773) (lf 14295408773)) (node (lf 4094009373) (lf 1035947767908483112) (lf 4094009373) (lf 4094009373)) (node (lf 1008927827197329564) (lf 8486484164185122619456) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 25636487262) (lf 7969624018563054534664) (lf 25636487262) (lf 25636487262))) (node (node (lf 990878240020267148) (lf 1026940571136852058) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503909071) (lf 126455380754476) (lf 15503909071) (lf 15503909071)) (node (lf 15638241477) (lf 131955623329876) (lf 15638241477) (lf 15638241477)) (node (lf 3424553) (lf 7231871351402665394188) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3441003) (lf 855780697632538666) (lf 1409392645)) (node (lf 1417261) (lf 7822320292945868685340) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 9150539923744552026166) (lf 6107619411) (lf 6107619411)) (node (lf 132507192090855) (lf 9150639022727563657306) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473613) (lf 3892641803) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 1035927976698888232) (lf 1466515) (lf 1466515)) (node (lf 14564384969) (lf 1080983764853276730) (lf 14564384969) (lf 14564384969)) (node (lf 2023543) (lf 138001058709546) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851410) (lf 1116998268757737483) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115691389105) (lf 7379517379178834346028) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708973774) (lf 119860189937736) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3318163) (lf 828759097586614280) (lf 3318163) (lf 3318163))) (node (node (lf 15100797085) (lf 1053968765970890854) (lf 15100797085) (lf 15100797085)) (node (lf 15638077641) (lf 8634040091381441675308) (lf 15638077641) (lf 15638077641)) (node (lf 16040911015) (lf 126458870415456) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 909831587729326092) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3424627) (lf 1071957878195994672) (lf 1122313)) (node (lf 15906250925) (lf 131951865233436) (lf 15906250925) (lf 15906250925)) (node (lf 102762974726248130400632852) (lf 9150611981338590085174) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171728) (lf 1130480481410842632) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1812111379) (lf 900814492802809900) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1008911876090232872) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 8043681241621995257920) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577650871) (lf 138004279984176) (lf 16577650871) (lf 16577650871))) (node (node (lf 1777801) (lf 15033524320) (lf 1777801) (lf 1777801)) (node (lf 1728707) (lf 1008900880973905964) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 8265105225299742343240) (lf 15101321425) (lf 15101321425)) (node (lf 3326221) (lf 127556100620296) (lf 3326221) (lf 3326221))) (node (node (lf 2886000675) (lf 1080949679992406044) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 9150620983040286703660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465800) (lf 8412679184486756958292) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178821) (lf 828753600967917590) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1400971) (lf 3506557) (lf 972885284000301124) (lf 1400971)) (node (lf 12819226791) (lf 8265123215508996046876) (lf 12819226791) (lf 12819226791)) (node (lf 14967054551) (lf 963880277192015930) (lf 14967054551) (lf 14967054551)) (node (lf 132506789224625) (lf 1130496974890811412) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1243039678052057092) (lf 1026920777309929483) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622839) (lf 15704342568) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 7896161332227578953792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 958573) (lf 15570813045) (lf 958573) (lf 958573))) (node (node (lf 981871590588432522) (lf 1053958870366240852) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 9150449846254446313516) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 8486529204579442917448) (lf 15369789603) (lf 15369789603)) (node (lf 3293463) (lf 855765302456254476) (lf 3293463) (lf 3293463))) (node (node (lf 1876101) (lf 819740897981153308) (lf 1876101) (lf 1876101)) (node (lf 14027448523) (lf 7896071254737473241142) (lf 14027448523) (lf 14027448523)) (node (lf 131407411765419) (lf 8855464092651374805076) (lf 131407411765419) (lf 131407411765419)) (node (lf 3490133) (lf 7674611231267590848538) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 999900283486847014) (lf 1597573)) (node (lf 162730942472200) (lf 7379562406379015110684) (lf 162730942472200) (lf 162730942472200)) (node (lf 123709085524113) (lf 123157516910646) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906676909) (lf 8855491115348650704982) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 981870490002604060) (lf 127557309022288) (lf 1302673)) (node (lf 132503030833297) (lf 963864884028997672) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769417) (lf 1026937269984591930) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023635) (lf 138004279803930) (lf 2023635) (lf 2023635))) (node (node (lf 47832447049751) (lf 900825487919087680) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565935550638) (lf 1035951066443415592) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338135) (lf 8486511185782886891584) (lf 6510338135) (lf 6510338135)) (node (lf 17248952545) (lf 7231799291609604079624) (lf 17248952545) (lf 17248952545))) (node (node (lf 6375596055) (lf 1117012562409111563) (lf 6375596055) (lf 6375596055)) (node (lf 126458200178888) (lf 7896161321232462676012) (lf 126458200178888) (lf 126458200178888)) (node (lf 13208400242012121219110) (lf 125358687682646) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195179) (lf 855777397084340236) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3342701) (lf 999900283755282474) (lf 10000343173)) (node (lf 59926672416781) (lf 8412616103305648078876) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 8634040096878999814198) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994831) (lf 9150612004428334268512) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5436219409) (lf 123151745089547) (lf 5436219409) (lf 5436219409)) (node (lf 1466517) (lf 475176) (lf 1466517) (lf 1466517)) (node (lf 15101272277) (lf 1117015860944044090) (lf 15101272277) (lf 15101272277)) (node (lf 8121147447) (lf 1130522265135022122) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237129) (lf 981894679258415176) (lf 1237129) (lf 1237129)) (node (lf 12953526449) (lf 8043600165833586163756) (lf 12953526449) (lf 12953526449)) (node (lf 1008928926440472734) (lf 128656283091016) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3514795) (lf 7969786148149640167432) (lf 3514795) (lf 3514795))) (node (node (lf 1286289) (lf 1117021359777448042) (lf 1286289) (lf 1286289)) (node (lf 15638012041) (lf 8412697176895033917484) (lf 15638012041) (lf 15638012041)) (node (lf 136904835916005) (lf 126459138850916) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440955) (lf 1044946173620207628) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 7674728336952530599984) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 8265096193911231774748) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217476) (lf 12885426234) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192107241) (lf 138001058430984) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 1026915279751708683) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1116998268757737512) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765561280206010400794) (lf 8633977051981774651456) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 206716307161204) (lf 138002266783818) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 32437539397651) (lf 15704342535) (lf 32437539397651) (lf 32437539397651)) (node (lf 1613893) (lf 1080958476085575724) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 9150548940839411433544) (lf 15101272273) (lf 15101272273)) (node (lf 3260687) (lf 7969903241739952013320) (lf 3260687) (lf 3260687))) (node (node (lf 1859747) (lf 7084324429206577840156) (lf 1859747) (lf 1859747)) (node (lf 981897982089117834) (lf 864791188308705334) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 59930565173291) (lf 9150548947436481200212) (lf 59930565173291) (lf 59930565173291)) (node (lf 3342661) (lf 855780696290361366) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9887580933094851559428) (lf 3408255) (lf 127556906319946) (lf 9887580933094851559428)) (node (lf 1450033) (lf 8855419025868775440412) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 1035937872303685690) (lf 14967038163) (lf 14967038163)) (node (lf 8892402629997261095088) (lf 1130496975025029142) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10537312403) (lf 1080963973643681803) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 981901273039798312) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 8486457142587358347328) (lf 6510321755) (lf 6510321755)) (node (lf 761917) (lf 1130525565817438282) (lf 761917) (lf 761917))) (node (node (lf 33537050976269) (lf 1008923970718318603) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670170696942895236) (lf 8043681230626878980140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 8634112164368642523208) (lf 15772442819) (lf 15772442819)) (node (lf 3293467) (lf 7969660049559096819724) (lf 3293467) (lf 3293467))) (node (node (lf 56628003282983) (lf 7822239228152575868956) (lf 56628003282983) (lf 56628003282983)) (node (lf 1695947) (lf 8486367065097252634678) (lf 1695947) (lf 1695947)) (node (lf 9224444023324234301610) (lf 9150621005030519259220) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178841) (lf 104465953931290) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 909831588668850202) (lf 286725)) (node (lf 88859811120685952352403462) (lf 864776894657544220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 7896107283534492270646) (lf 16040845519) (lf 16040845519)) (node (lf 7315742821) (lf 8634058128869695373398) (lf 7315742821) (lf 7315742821))) (node (node (lf 774698310208405636) (lf 85764591550475) (lf 999917876880851032) (lf 774698310208405636)) (node (lf 35737416572945) (lf 9150593952646429409308) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076798002144061571222) (lf 14362001466) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958547) (lf 1130517865746268182) (lf 958547) (lf 958547))) (node (node (lf 14295474325) (lf 475147) (lf 14295474325) (lf 14295474325)) (node (lf 11584825526706189451290) (lf 1117009263874179112) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241820701) (lf 8265105220901695832128) (lf 6241820701) (lf 6241820701)) (node (lf 2105581) (lf 1130534363252768862) (lf 2105581) (lf 2105581))) (node (node (lf 10537361557) (lf 1053959969877868630) (lf 10537361557) (lf 10537361557)) (node (lf 15503794371) (lf 8855337969871575646252) (lf 15503794371) (lf 15503794371)) (node (lf 13134604257418382426180) (lf 9150666034429723279432) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162407) (lf 6272586616372495335436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3539301) (lf 127556100866086) (lf 1597587)) (node (lf 129204227498147) (lf 8265006121918684200988) (lf 129204227498147) (lf 129204227498147)) (node (lf 1080978823360086160) (lf 136351656640566) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7584211023) (lf 8855446081551400173658) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695883) (lf 1053928084040663068) (lf 1044953873959813188) (lf 1695883)) (node (lf 8855301943827497320592) (lf 1053936877918584872) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441764553) (lf 1026938369496236090) (lf 119311441764553) (lf 119311441764553)) (node (lf 1859795) (lf 138001058676774) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 963875879145439243) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 1080990361923141672) (lf 1581121) (lf 1581121)) (node (lf 6376087583) (lf 9150611986836148224064) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 7674593206973476683784) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 1117015862219309152) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 8634031084182186917932) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407277777063) (lf 123159932829786) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391789) (lf 1044931879968833548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 1044957170749915178) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 116558702215196) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14698569875) (lf 8634058111277509328950) (lf 14698569875) (lf 14698569875)) (node (lf 1080995317913600174) (lf 9150639026026098540640) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187977) (lf 131950724382760) (lf 1187977) (lf 1187977)) (node (lf 65424633159703) (lf 128649974464552) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272265) (lf 1080990361923141690) (lf 15101272265) (lf 15101272265)) (node (lf 7986798647) (lf 138001058758704) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220745) (lf 14227767307) (lf 1220745) (lf 1220745)) (node (lf 5570650179) (lf 9150404810258172526636) (lf 5570650179) (lf 5570650179)) (node (lf 53332690018385) (lf 8265096218100487585864) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260681) (lf 972878683709308936) (lf 3260681) (lf 3260681))) (node (node (lf 15101075613) (lf 900805692213231644) (lf 15101075613) (lf 15101075613)) (node (lf 128107668971721) (lf 8634085127377715462188) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803301) (lf 131956831289446) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375425) (lf 855766402504769556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3187075) (lf 111063426596938) (lf 1138699)) (node (lf 11879702699) (lf 9150539909450900865052) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 1026926274868150330) (lf 1761367) (lf 1761367)) (node (lf 141303419363537) (lf 1130484879725854732) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1053952271081603112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 119859653066816) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315186392) (lf 138004682702958) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120407194837147) (lf 16644137080) (lf 120407194837147) (lf 120407194837147)) (node (lf 11953940559313576148996) (lf 7896071249239915102252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181475939) (lf 8855419050058031251528) (lf 7181475939) (lf 7181475939)) (node (lf 3227925) (lf 8781623031379431981064) (lf 3227925) (lf 3227925))) (node (node (lf 15235113123) (lf 8043555121041219354652) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 1008906378532044854) (lf 1695823) (lf 1695823)) (node (lf 13355938164705535279146) (lf 9150566961834990714964) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3211601) (lf 936853186164686870) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 1044928583178731558) (lf 286731)) (node (lf 100067236438178) (lf 963856087936090140) (lf 100067236438178) (lf 100067236438178)) (node (lf 12396716465226540187664) (lf 8486403093894271664182) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7315693613) (lf 8634085150467459645526) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 864776894657298443) (lf 1071978769453793374) (lf 253969)) (node (lf 91882494649641645491191824) (lf 9150666010240467468316) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 15435874362) (lf 66526426882133) (lf 66526426882133)) (node (lf 974899) (lf 1130500273828397082) (lf 974899) (lf 974899))) (node (node (lf 10537312389) (lf 125351036928011) (lf 10537312389) (lf 10537312389)) (node (lf 4094124061) (lf 1117010363385823272) (lf 4094124061) (lf 4094124061)) (node (lf 15101305045) (lf 9150548936441364922432) (lf 15101305045) (lf 15101305045)) (node (lf 210014640652382) (lf 855760904141242376) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10537312397) (lf 1008926169741606923) (lf 10537312397) (lf 10537312397)) (node (lf 14430101699) (lf 119858310889516) (lf 14430101699) (lf 14430101699)) (node (lf 15638241507) (lf 125358553464916) (lf 15638241507) (lf 15638241507)) (node (lf 3309863) (lf 8191048000041778364428) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3539303) (lf 7969930279830390702118) (lf 872488965)) (node (lf 1053937981860438154) (lf 8855301932278463594524) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1728595) (lf 8486457137089800208438) (lf 1728595) (lf 1728595)) (node (lf 7449927759) (lf 8855473103149164445786) (lf 7449927759) (lf 7449927759))) (node (node (lf 927837191354318986) (lf 94560953106439) (lf 1071984269562069086) (lf 927837191354318986)) (node (lf 3691405331) (lf 12214255656) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930391) (lf 1026940568519524410) (lf 136904298930391) (lf 136904298930391)) (node (lf 991349) (lf 1130525563401519142) (lf 991349) (lf 991349))) (node (node (lf 14429708439) (lf 1026926274868150283) (lf 14429708439) (lf 14429708439)) (node (lf 175926223011888) (lf 1117024657037197352) (lf 175926223011888) (lf 175926223011888)) (node (lf 123710025195679) (lf 9150666030031676768320) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260675) (lf 7231889363602151653384) (lf 3260675) (lf 3260675))) (node (node (lf 14966841503) (lf 1080989262411497483) (lf 14966841503) (lf 14966841503)) (node (lf 15638012101) (lf 8265105209906579554348) (lf 15638012101) (lf 15638012101)) (node (lf 16040911075) (lf 131956025983066) (lf 16040911075) (lf 16040911075)) (node (lf 3309873) (lf 972878683977744396) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3539313) (lf 972878686393663536) (lf 73735)) (node (lf 11611234445) (lf 125354795368476) (lf 11611234445) (lf 11611234445)) (node (lf 51133264076821) (lf 8486511180285328752694) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856946257) (lf 9150666049822886068324) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14027202705) (lf 819749693805658123) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 12885426216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 109964048269376) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 1130517867491098672) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563844233) (lf 14630469643) (lf 14563844233) (lf 14563844233)) (node (lf 14161584323) (lf 954857684640153644) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401323098192) (lf 8855392028460266979400) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195149) (lf 936853185225162760) (lf 3195149) (lf 3195149))) (node (node (lf 15101075601) (lf 1008892084880736284) (lf 15101075601) (lf 15101075601)) (node (lf 12175256455500754599946) (lf 8634103141776224976940) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621465828) (lf 136355548954736) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506497) (lf 936849887495585812) (lf 3506497) (lf 3506497)))) (node (node (node (lf 614411) (lf 3416479) (lf 15570813112) (lf 614411)) (node (lf 11745452199) (lf 8486466129995403804700) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1116998268757737530) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057660081) (lf 1130500272888872972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220629) (lf 12214951990) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 14630469672) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 128655746220096) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058409375531192) (lf 118760007442520) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8043492070650799079562) (lf 1026937269984591883) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 8486367059599694495788) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 8634085142770878251080) (lf 15504023779) (lf 15504023779)) (node (lf 3211543) (lf 6272559594774731063308) (lf 3211543) (lf 3211543))) (node (node (lf 1417349) (lf 8633850931400998748188) (lf 1417349) (lf 1417349)) (node (lf 6375989323) (lf 1116992771199549494) (lf 6375989323) (lf 6375989323)) (node (lf 130307900137643) (lf 9150593983432754987092) (lf 130307900137643) (lf 130307900137643)) (node (lf 3391829) (lf 828753601236353050) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 909828290939273254) (lf 1138821)) (node (lf 26940786663433) (lf 1053928081825677340) (lf 26940786663433) (lf 26940786663433)) (node (lf 132505178595529) (lf 116560447045686) (lf 132505178595529) (lf 132505178595529)) (node (lf 15906726061) (lf 9150611998930776129622) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 963856087935844363) (lf 127556503715908) (lf 647215)) (node (lf 132504104607919) (lf 900814488306286632) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332425) (lf 963886874261880890) (lf 53332287332425) (lf 53332287332425)) (node (lf 13651122103079349665842) (lf 1130517866014703642) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1237015) (lf 136348770959418) (lf 1237015) (lf 1237015)) (node (lf 106115691372719) (lf 1053962166686400552) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 8634058116775067467840) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 828743704423596040) (lf 17249018097) (lf 17249018097))) (node (node (lf 1302559) (lf 1053962166686400523) (lf 1302559) (lf 1302559)) (node (lf 117661570236610) (lf 128654404042796) (lf 117661570236610) (lf 117661570236610)) (node (lf 1062977070778040516) (lf 136353669906516) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457321) (lf 7674593209172499939340) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3457387) (lf 104465954062378) (lf 4630618117)) (node (lf 33538393350187) (lf 7896107269240841109532) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430150867) (lf 8043744286519220420662) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090831) (lf 8486529217773582450784) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957261) (lf 105562444922920) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 1053942375476805672) (lf 12282388643) (lf 12282388643)) (node (lf 16711885015) (lf 1117012562409111610) (lf 16711885015) (lf 16711885015)) (node (lf 991351) (lf 138001461362730) (lf 991351) (lf 991351))) (node (node (lf 1237141) (lf 1116998270033264704) (lf 1237141) (lf 1237141)) (node (lf 12953575609) (lf 100067101294636) (lf 12953575609) (lf 12953575609)) (node (lf 8265145767599913156766) (lf 123158724870216) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3350935) (lf 855780695350837256) (lf 3350935) (lf 3350935))) (node (node (lf 1581215) (lf 1080990363735162982) (lf 1581215) (lf 1581215)) (node (lf 14027399305) (lf 8855401020266358947884) (lf 14027399305) (lf 14027399305)) (node (lf 16577781927) (lf 128657893703776) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 936853185493598220) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 972881984928546864) (lf 40134926016521)) (node (lf 1062946280693907596) (lf 136349911810076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 8855473083357955145782) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657386792662171696) (lf 1130494775062216712) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1812127763) (lf 11543085067) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 1026926274868150312) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625001034) (lf 8265042170506912530496) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1117028512710705334) (lf 1130534360165761072) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1777849) (lf 15301640203) (lf 1777849) (lf 1777849)) (node (lf 1859779) (lf 1026915279751823404) (lf 1859779) (lf 1859779)) (node (lf 17248821471) (lf 8412679177889687191624) (lf 17248821471) (lf 17248821471)) (node (lf 3162383) (lf 7969876220142187741192) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 1116978477548240924) (lf 1368227) (lf 1368227)) (node (lf 129206509461699) (lf 8855491092258906521644) (lf 129206509461699) (lf 129206509461699)) (node (lf 1117024664621449416) (lf 8486466160781729382484) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3195205) (lf 7231871356900223533078) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1663115) (lf 3539325) (lf 127556503666756) (lf 1663115)) (node (lf 16040452263) (lf 8412697168098940895260) (lf 16040452263) (lf 16040452263)) (node (lf 135804653084887) (lf 981894675969933370) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303419117745) (lf 138001461182484) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1243039678521843716) (lf 1026920779927552054) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1581241) (lf 16107044904) (lf 1581241) (lf 1581241)) (node (lf 9224362949183415074970) (lf 8043735284817523802176) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 958525) (lf 16846225598) (lf 958525) (lf 958525))) (node (node (lf 1286173) (lf 1117009263874179083) (lf 1286173) (lf 1286173)) (node (lf 1026937276696404162) (lf 109962706092076) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15772475619) (lf 8634103157169387765832) (lf 15772475619) (lf 15772475619)) (node (lf 3162395) (lf 7231790286609372577804) (lf 3162395) (lf 3162395))) (node (node (lf 125355869618308) (lf 7084369465202851627036) (lf 125355869618308) (lf 125355869618308)) (node (lf 1712335) (lf 8043645207327418089526) (lf 1712335) (lf 1712335)) (node (lf 129207851638955) (lf 9150611997831264501844) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359063) (lf 1044928582373425178) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3391845) (lf 127555698212902) (lf 1204363)) (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 132505178546321) (lf 125356540198966) (lf 132505178546321) (lf 132505178546321)) (node (lf 1957999) (lf 9150639020528540401750) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1008892084880637963) (lf 999917877283504216) (lf 1433745)) (node (lf 132504104607889) (lf 981879282806915112) (lf 132504104607889) (lf 132504104607889)) (node (lf 12691792317210438565960) (lf 1035944469373550650) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023603) (lf 1130534358689366042) (lf 2023603) (lf 2023603))) (node (node (lf 10256632915856606773254) (lf 12885426183) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935550622) (lf 1053965465221333032) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338127) (lf 8634085138372831739968) (lf 6510338127) (lf 6510338127)) (node (lf 17248952513) (lf 828747002958528520) (lf 17248952513) (lf 17248952513))) (node (node (lf 1302683) (lf 1026943867054456843) (lf 1302683) (lf 1302683)) (node (lf 126458200178882) (lf 8043735273822407524396) (lf 126458200178882) (lf 126458200178882)) (node (lf 1612353544697692198) (lf 126458199326806) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3244331) (lf 7231889365801174908940) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122437) (lf 3285391) (lf 127555698245674) (lf 1122437)) (node (lf 11068316686594672508940) (lf 8486403079600620503068) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14698602707) (lf 8855401025763917086774) (lf 14698602707) (lf 14698602707)) (node (lf 131407411994799) (lf 8634112177562782056544) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9731940489) (lf 125351036780555) (lf 9731940489) (lf 9731940489)) (node (lf 1515669) (lf 119852807700520) (lf 1515669) (lf 1515669)) (node (lf 136903762026697) (lf 1035953265466703930) (lf 136903762026697) (lf 136903762026697)) (node (lf 974951) (lf 1130525563669954602) (lf 974951) (lf 974951))) (node (node (lf 1515671) (lf 1008916277022687304) (lf 1515671) (lf 1515671)) (node (lf 17248559281) (lf 8264961094718503436332) (lf 17248559281) (lf 17248559281)) (node (lf 1004422578034032798) (lf 131954818023496) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3547567) (lf 104465953783816) (lf 3547567) (lf 3547567))) (node (node (lf 1581213) (lf 1117024657037197323) (lf 1581213) (lf 1581213)) (node (lf 119311039013061) (lf 8855419034664868462636) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608659657) (lf 128658162139236) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473723) (lf 8781587004781436207116) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 7969876242132420296752) (lf 9740205152082650513412)) (node (lf 7449485359) (lf 8412670146501176623132) (lf 7449485359) (lf 7449485359)) (node (lf 990910679573217428) (lf 954868679756480570) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107185) (lf 138001461084168) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 1035922481624170540) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 13422362664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 8855337980866691924032) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1693419988264583256) (lf 138002669437008) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738724379) (lf 15704342539) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 1116987273641410604) (lf 55531042021443) (lf 55531042021443)) (node (lf 17248821457) (lf 8265123239698251857992) (lf 17248821457) (lf 17248821457)) (node (lf 3293455) (lf 7969930263337716285448) (lf 3293455) (lf 3293455))) (node (node (lf 11476983971) (lf 7379472334386467536924) (lf 11476983971) (lf 11476983971)) (node (lf 1053955576127045770) (lf 900819985864540214) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 61030076801067) (lf 8265123246295321624660) (lf 61030076801067) (lf 61030076801067)) (node (lf 3162443) (lf 104465953898518) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9887652990688889487364) (lf 3441023) (lf 1071967774337515594) (lf 9887652990688889487364)) (node (lf 35737416622121) (lf 9150566931048665137180) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134423) (lf 1053952271081603130) (lf 14430134423) (lf 14430134423)) (node (lf 9445818464107209818288) (lf 1130500273559961622) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117108525670547) (lf 1080963975456096310) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487979) (lf 1008922871206674472) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869909) (lf 8634031095177303195712) (lf 6241869909) (lf 6241869909)) (node (lf 1711431637323710524) (lf 138004280197194) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10478020865789331144716) (lf 1008923973604081750) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026937276495052932) (lf 8265042159511796252716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442787) (lf 8855473093253559795784) (lf 15772442787) (lf 15772442787)) (node (lf 3375389) (lf 8191020978444014092300) (lf 3375389) (lf 3375389))) (node (node (lf 56628540153895) (lf 7896026204447548293148) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 8633941017687197483062) (lf 14966972619) (lf 14966972619)) (node (lf 9224435015574619766954) (lf 8855491114249139077204) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3277145) (lf 909828290133966874) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 8191291202118238208026) (lf 548869)) (node (lf 100617059360931) (lf 900805692213379100) (lf 100617059360931) (lf 100617059360931)) (node (lf 1712209) (lf 8043681236124437119030) (lf 1712209) (lf 1712209)) (node (lf 7315742765) (lf 8855419057754612645974) (lf 7315742765) (lf 7315742765))) (node (node (lf 774704907479523466) (lf 774704900767711243) (lf 127557845844056) (lf 774704907479523466)) (node (lf 62126769446953) (lf 8486529180390187106332) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 14630469690) (lf 1777753) (lf 1777753)) (node (lf 958515) (lf 1130525562327777302) (lf 958515) (lf 958515))) (node (node (lf 1220741) (lf 1138746) (lf 1220741) (lf 1220741)) (node (lf 1414162721943142426) (lf 981902372551442472) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305051) (lf 8412679173491640680512) (lf 15101305051) (lf 15101305051)) (node (lf 2105565) (lf 5460866824533992112136) (lf 2105565) (lf 2105565))) (node (node (lf 10537361549) (lf 1080981565829988363) (lf 10537361549) (lf 10537361549)) (node (lf 14430101705) (lf 9150485875051465343020) (lf 14430101705) (lf 14430101705)) (node (lf 1603345246266892386) (lf 117661971955796) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3211559) (lf 828747003226963980) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3359079) (lf 7674728331454972461094) (lf 1597603)) (node (lf 129204361715875) (lf 8412580074508629049372) (lf 129204361715875) (lf 129204361715875)) (node (lf 1080987069898670224) (lf 8043735279319965663286) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584210991) (lf 9150593986731289870426) (lf 7584210991) (lf 7584210991))) (node (node (lf 1433759) (lf 1080949679992307723) (lf 8781587038866296668234) (lf 1433759)) (node (lf 1080969475564880016) (lf 1080958476085461032) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136903762043093) (lf 1053959967663112250) (lf 136903762043093) (lf 136903762043093)) (node (lf 1859763) (lf 138001461329958) (lf 1859763) (lf 1859763))) (node (node (lf 12282159251) (lf 981890277923356683) (lf 12282159251) (lf 12282159251)) (node (lf 175926223011888) (lf 1117019159478976552) (lf 175926223011888) (lf 175926223011888)) (node (lf 105784551419033653416149022) (lf 8634112159970596012096) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195139) (lf 7969741112153366380552) (lf 3195139) (lf 3195139))) (node (node (lf 12819095707) (lf 1035953267949748324) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 8855392013067104190508) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 125358956118106) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 104465953816588) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1220741) (lf 3441009) (lf 104465954111536) (lf 1220741)) (node (lf 11068532865974057410572) (lf 117658213859356) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8043744303020015894674) (lf 8855419040162426601526) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1080995317645164718) (lf 9150666047623862812768) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14026940553) (lf 136347495235595) (lf 14026940553) (lf 14026940553)) (node (lf 1396146124410372118) (lf 131948912001064) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 16711950553) (lf 1117019159478976570) (lf 16711950553) (lf 16711950553)) (node (lf 7986667575) (lf 104465416757296) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515669) (lf 14228217940) (lf 1515669) (lf 1515669)) (node (lf 6644392003) (lf 864785690750566444) (lf 6644392003) (lf 6644392003)) (node (lf 12986944728738600517712) (lf 8412670170690432434248) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 999900281473581064) (lf 3293449) (lf 3293449))) (node (node (lf 1581201) (lf 10469310492) (lf 1581201) (lf 1581201)) (node (lf 128107132035209) (lf 8855446056262632734764) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 136354877866086) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408193) (lf 828753600833699860) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106507) (lf 3219847) (lf 114361961480272) (lf 106507)) (node (lf 11879702695) (lf 8043744272225569259548) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 1035933474257109050) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419363505) (lf 1130488178260787212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013756563) (lf 100059450884107) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1117002666804314152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 123158187999296) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153058410315186360) (lf 138001864179780) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120407060603027) (lf 963886877818667092) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853827) (lf 8043645201829859950636) (lf 117111478853827) (lf 117111478853827)) (node (lf 6778806339) (lf 9150566955237920948296) (lf 6778806339) (lf 6778806339)) (node (lf 3277077) (lf 5534689831825006821388) (lf 3277077) (lf 3277077))) (node (node (lf 1417379) (lf 8264916049926136627228) (lf 1417379) (lf 1417379)) (node (lf 5436465227) (lf 1026920777309962294) (lf 5436465227) (lf 5436465227)) (node (lf 13355929156955920744490) (lf 8412724220483030745172) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3244369) (lf 972881983183716374) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 828759099599880230) (lf 548883)) (node (lf 126455515504802) (lf 981870486714007580) (lf 126455515504802) (lf 126455515504802)) (node (lf 12396716473473078771728) (lf 8633977046484216512566) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13429734148749317144620) (lf 8855446079352376918102) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 647185) (lf 900805696709787676) (lf 130857454469230) (lf 647185)) (node (lf 91882494649641645491159056) (lf 819749693805658152) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287348809) (lf 15704342586) (lf 53332287348809) (lf 53332287348809)) (node (lf 811091) (lf 138001058578458) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 128649974464523) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 1008926169741606952) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 8265123235300205346880) (lf 15101304989) (lf 15101304989)) (node (lf 25636552814) (lf 7231754255613330292744) (lf 25636552814) (lf 25636552814))) (node (node (lf 14832345237) (lf 1008926172627337306) (lf 14832345237) (lf 14832345237)) (node (lf 15503843523) (lf 123156845821996) (lf 15503843523) (lf 15503843523)) (node (lf 15369789637) (lf 126458065109076) (lf 15369789637) (lf 15369789637)) (node (lf 3326247) (lf 1044919785340747788) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 8191291208715307974694) (lf 1409359877)) (node (lf 1053936882281627786) (lf 9150449837458353291292) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5839167571) (lf 8634031089679745056822) (lf 5839167571) (lf 5839167571)) (node (lf 7449927727) (lf 9150621008329054142554) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 94560953106443) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 981884780365135912) (lf 1499315) (lf 1499315)) (node (lf 15101272279) (lf 1035947767908483130) (lf 15101272279) (lf 15101272279)) (node (lf 958565) (lf 138004279902246) (lf 958565) (lf 958565))) (node (node (lf 14429905047) (lf 1053947873035026443) (lf 14429905047) (lf 14429905047)) (node (lf 21475369008) (lf 819749694074175532) (lf 21475369008) (lf 21475369008)) (node (lf 122610245099727) (lf 116561655005256) (lf 122610245099727) (lf 122610245099727)) (node (lf 3285391) (lf 7674611221371986198536) (lf 3285391) (lf 3285391))) (node (node (lf 1302685) (lf 1117018059967332363) (lf 1302685) (lf 1302685)) (node (lf 13490495625) (lf 8412679162496524402732) (lf 13490495625) (lf 13490495625)) (node (lf 15504007335) (lf 136354072559706) (lf 15504007335) (lf 15504007335)) (node (lf 3359031) (lf 127555697999884) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3359091) (lf 999900284157935664) (lf 188423)) (node (lf 130303739125901) (lf 126454307012636) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 9150593966940080570422) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 9150666053121420951658) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 94561892663307) (lf 1204243) (lf 1204243)) (node (lf 1396180759362191382) (lf 954868679756480552) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 52233044189211) (lf 7822320312737077985344) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781975) (lf 972874284387729456) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139157) (lf 14630871130) (lf 14564139157) (lf 14564139157)) (node (lf 15235326147) (lf 963864884029112364) (lf 15235326147) (lf 15235326147)) (node (lf 15101321437) (lf 9150539933640156676168) (lf 15101321437) (lf 15101321437)) (node (lf 3244301) (lf 972881982244192264) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880251736208) (lf 1026906483658653724) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12175328513094792527882) (lf 8634112148975479734316) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080992019110461640) (lf 8043744303011894837332) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522881) (lf 882809990501924884) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155211) (lf 3441021) (lf 130854635896942) (lf 1155211)) (node (lf 12819226795) (lf 8634040082585348653084) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419557713788950) (lf 13422362682) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303419314385) (lf 138001461116940) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1243008891726479364) (lf 981884780365135883) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953526455) (lf 15033172008) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 131954281152576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056427) (lf 138003206357080) (lf 2056427) (lf 2056427))) (node (node (lf 981871590655615114) (lf 1026937272601968724) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111478853765) (lf 8633941012189639344172) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772459235) (lf 8855446071655795523656) (lf 15772459235) (lf 15772459235)) (node (lf 3227927) (lf 6493920523659648335884) (lf 3227927) (lf 3227927))) (node (node (lf 1876141) (lf 8855211860285916020764) (lf 1876141) (lf 1876141)) (node (lf 7449731147) (lf 7379562420672666271798) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962059) (lf 8486529211176512684116) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424597) (lf 828755800259641370) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 936849888703545382) (lf 1204357)) (node (lf 162730942472230) (lf 1080949679992553500) (lf 162730942472230) (lf 162730942472230)) (node (lf 132506252353743) (lf 117659958689846) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177957) (lf 8634112172065223917654) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590002182) (lf 963856091493089308) (lf 972891881472720976) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 11543085096) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 981901273039798330) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056439) (lf 999883787524096026) (lf 2056439) (lf 2056439))) (node (node (lf 30238650327059) (lf 900825483422728199) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115691372703) (lf 1080983764853276712) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034775) (lf 8855419045659984740416) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018081) (lf 7969660047360073564168) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 1053962168901124186) (lf 2080595991) (lf 2080595991)) (node (lf 126457663258818) (lf 131952938975276) (lf 126457663258818) (lf 126457663258818)) (node (lf 1892455) (lf 119861129461846) (lf 1892455) (lf 1892455)) (node (lf 3522857) (lf 1044926382410612748) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630683653) (lf 3506539) (lf 936849888971980842) (lf 4630683653)) (node (lf 26941055131661) (lf 8043681221830785957916) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 8265105215404137693238) (lf 14698586323) (lf 14698586323)) (node (lf 132507192090799) (lf 8634103170363527299168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473609) (lf 116553870016523) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 1116992771199516712) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 1026943867054456890) (lf 123709622493385) (lf 123709622493385)) (node (lf 8121147495) (lf 1130514568553513002) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659209) (lf 13422362635) (lf 10134659209) (lf 10134659209)) (node (lf 12953575601) (lf 7822239236948668891180) (lf 12953575601) (lf 12953575601)) (node (lf 1008928926708973726) (lf 125357748158536) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3449251) (lf 7231916385199915925512) (lf 3449251) (lf 3449251))) (node (node (lf 1843359) (lf 1117019160754192486) (lf 1843359) (lf 1843359)) (node (lf 15638143177) (lf 9150548925446248644652) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394278) (lf 131956428636256) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 972881982512627724) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 999903582692818992) (lf 9740061023700435124228)) (node (lf 1433647) (lf 7896161312436369653788) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 9150639002936354357302) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792661942320) (lf 1130496974085505032) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5570224147) (lf 11543863340) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669463) (lf 1035933474257109032) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625000986) (lf 8412616123096857378880) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2039929) (lf 12752191605) (lf 2039929) (lf 2039929))) (node (node (lf 972878684649324680) (lf 15301959780) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161633475) (lf 1035922479140782124) (lf 14161633475) (lf 14161633475)) (node (lf 15101305049) (lf 8634040106774604464200) (lf 15101305049) (lf 15101305049)) (node (lf 3211535) (lf 8191237149027105013768) (lf 3211535) (lf 3211535))) (node (node (lf 1400995) (lf 6715389547731715719196) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 9150638997438796218412) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 8634040113371674230868) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 7674593214670058078230) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155085) (lf 3359103) (lf 1071964475802632260) (lf 1155085)) (node (lf 16040583343) (lf 8486484144393913319452) (lf 16040583343) (lf 16040583343)) (node (lf 16577667287) (lf 1008916274136809530) (lf 16577667287) (lf 16577667287)) (node (lf 9445818464107210014928) (lf 1130488178931875862) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220755) (lf 1035927979182309430) (lf 1220755) (lf 1220755)) (node (lf 16711688377) (lf 16643981352) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956382669815962) (lf 8265096213702441074752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 893021) (lf 138004682752110) (lf 893021) (lf 893021))) (node (node (lf 15944730714125) (lf 1117009265149542484) (lf 15944730714125) (lf 15944730714125)) (node (lf 954873085387358340) (lf 7822320301741961707564) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007363) (lf 8855464086054305038408) (lf 15504007363) (lf 15504007363)) (node (lf 3195163) (lf 7453151215494289850380) (lf 3195163) (lf 3195163))) (node (node (lf 1368103) (lf 7379517370382741323804) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 8265006136212335362102) (lf 14966989007) (lf 14966989007)) (node (lf 9224444023324234498250) (lf 8634112170965712289876) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3424599) (lf 8781415875692177211418) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3424613) (lf 1071957877524906022) (lf 1335435)) (node (lf 58827831877675) (lf 7822284264148849655836) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353681) (lf 126456051843126) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856929895) (lf 9150666042126304673878) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 1026906483658555403) (lf 127557845893208) (lf 1695889)) (node (lf 864788446912544912) (lf 1008900880973791272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900403601495457864) (lf 1080980466318344250) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056419) (lf 1130496976098770982) (lf 2056419) (lf 2056419))) (node (node (lf 10256777031044682629126) (lf 12885426187) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105565935485086) (lf 1117015860944044072) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338079) (lf 9150593972437638709312) (lf 6510338079) (lf 6510338079)) (node (lf 17248821441) (lf 7969687068957837836296) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302679) (lf 1053965465221333003) (lf 1302679) (lf 1302679)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 15638257891) (lf 128657222615126) (lf 15638257891) (lf 15638257891)) (node (lf 3260715) (lf 7453250294686092181516) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 1071957877793341482) (lf 13221568645)) (node (lf 11068532865974057410602) (lf 8633977032190565351452) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14430134467) (lf 9150548930943806783542) (lf 14430134467) (lf 14430134467)) (node (lf 1080995317913796814) (lf 8855473106447699329120) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187981) (lf 125353654517800) (lf 1187981) (lf 1187981)) (node (lf 12349489300) (lf 123151745237032) (lf 12349489300) (lf 12349489300)) (node (lf 14564368585) (lf 1080989262411497530) (lf 14564368585) (lf 14564368585)) (node (lf 974935) (lf 138004279935018) (lf 974935) (lf 974935))) (node (node (lf 1777815) (lf 1026930675532202056) (lf 1777815) (lf 1777815)) (node (lf 1153027620231119024) (lf 8486322023603420708908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843297) (lf 136352864600136) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 882806691161735176) (lf 3178761) (lf 3178761))) (node (node (lf 1843357) (lf 774704900767809564) (lf 1843357) (lf 1843357)) (node (lf 128107132035269) (lf 9150566939844758159404) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 131956697071716) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 8781623033578455236620) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205152083120300038) (lf 3473785) (lf 7969930285327948841008) (lf 9740205152083120300038)) (node (lf 3154468903) (lf 8486457122796149047324) (lf 3154468903) (lf 3154468903)) (node (lf 972894631594852500) (lf 963875879145439290) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363561) (lf 1130514566271811592) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161191059) (lf 1053936877918584843) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 954873077803057192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 9150485886046581620800) (lf 122610379350219) (lf 122610379350219)) (node (lf 206716307144792) (lf 138003608961118) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 50031738740763) (lf 15704612970) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 7379562415175108132908) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005191888) (lf 8412697192288196706376) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326223) (lf 1044949471886704648) (lf 3326223) (lf 3326223))) (node (node (lf 12013854883) (lf 94568469331996) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173398212746) (lf 12214288438) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 61030076604459) (lf 8412697198885266473044) (lf 61030076604459) (lf 61030076604459)) (node (lf 3195211) (lf 936849887629803542) (lf 3195211) (lf 3195211)))) (node (node (node (lf 95118293049477) (lf 3473791) (lf 972891881070067792) (lf 95118293049477)) (node (lf 35737416605737) (lf 8412724189696705167388) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577716439) (lf 1080973869248479290) (lf 16577716439) (lf 16577716439)) (node (lf 9445818464106941382832) (lf 138001058545686) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295408787) (lf 1116992772475125814) (lf 14295408787) (lf 14295408787)) (node (lf 1414163272303001642) (lf 1026937269984591912) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6241869853) (lf 8855392024062220468288) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 1130534361910591562) (lf 2105595) (lf 2105595))) (node (node (lf 10478164998020038606868) (lf 1026938369496236043) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1026937276696404100) (lf 8412616112101741101100) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8634112179769926238370) (lf 9150620998433449492552) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391773) (lf 1044916486805815308) (lf 3391773) (lf 3391773))) (node (node (lf 88858040197222780681601030) (lf 8043600157037493141532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 9150449851752004452406) (lf 16040714443) (lf 16040714443)) (node (lf 9224444022773874507946) (lf 9150639019429028773972) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3342681) (lf 936849887898239002) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286727) (lf 3539291) (lf 8781650062872800903194) (lf 286727)) (node (lf 127005875298467) (lf 10469457948) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192777) (lf 8265042165009354391606) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194661) (lf 9150566962934502342742) (lf 7584194661) (lf 7584194661))) (node (node (lf 774704907278172292) (lf 819740903416971292) (lf 1071975470918910040) (lf 774704907278172292)) (node (lf 91880723694654925561987088) (lf 8634103132980131954716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 15033172026) (lf 53332287348821) (lf 53332287348821)) (node (lf 974947) (lf 1130494776270176282) (lf 974947) (lf 974947))) (node (node (lf 14295408773) (lf 119852807700491) (lf 14295408773) (lf 14295408773)) (node (lf 4362575931) (lf 1008923970718318632) (lf 4362575931) (lf 4362575931)) (node (lf 14832853205) (lf 8486466149786613104704) (lf 14832853205) (lf 14832853205)) (node (lf 1941725) (lf 6272523563778688778248) (lf 1941725) (lf 1941725))) (node (node (lf 14832345243) (lf 1117010363385823243) (lf 14832345243) (lf 14832345243)) (node (lf 15503843529) (lf 116559775957036) (lf 15503843529) (lf 15503843529)) (node (lf 1603345245797105732) (lf 119860995244116) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3227943) (lf 855768600991186956) (lf 3227943) (lf 3227943)))) (node (node (node (lf 873787397950750852) (lf 3424615) (lf 7969876236634862157862) (lf 873787397950750852)) (node (lf 783720904639398026) (lf 8486367050803601473564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8855446076609906933904) (lf 8265096208204882935862) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7449960551) (lf 8486529214475047567450) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695903) (lf 1116978477548142603) (lf 1044957172897398858) (lf 1695903)) (node (lf 1080969475564863632) (lf 1116987273641295912) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14564384981) (lf 1080981565829988410) (lf 14564384981) (lf 14564384981)) (node (lf 1728691) (lf 1130514568285077542) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 981890281211904064) (lf 14429642899) (lf 14429642899)) (node (lf 175926223011888) (lf 1080992560946429992) (lf 175926223011888) (lf 175926223011888)) (node (lf 123710025195735) (lf 8855473088855513284672) (lf 123710025195735) (lf 123710025195735)) (node (lf 3219847) (lf 8191102041038283653128) (lf 3219847) (lf 3219847))) (node (node (lf 14966579355) (lf 1053967664244621323) (lf 14966579355) (lf 14966579355)) (node (lf 14027399365) (lf 9150539918246993887276) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288167) (lf 126458467762266) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178801) (lf 909828289194442764) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 882806693846089776) (lf 13221666949)) (node (lf 11879686315) (lf 119857237147676) (lf 11879686315) (lf 11879686315)) (node (lf 1744981) (lf 9150566945342316298294) (lf 1744981) (lf 1744981)) (node (lf 1076488969238724782) (lf 8855473108646722584676) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1450129) (lf 136348770959400) (lf 1450129) (lf 1450129)) (node (lf 1396180759362289702) (lf 136347495383080) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16711885001) (lf 1080992560946430010) (lf 16711885001) (lf 16711885001)) (node (lf 16712130791) (lf 138001461411888) (lf 16712130791) (lf 16712130791))) (node (node (lf 1777813) (lf 14362001419) (lf 1777813) (lf 1777813)) (node (lf 1614019) (lf 900814488306401324) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 8486457146985404858440) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 127555697967112) (lf 3326217) (lf 3326217))) (node (node (lf 1843345) (lf 954848888546983964) (lf 1843345) (lf 1843345)) (node (lf 8560262142083443753096) (lf 9150593961442522431532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 131957099724906) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440961) (lf 1044926382947483668) (lf 3440961) (lf 3440961)))) (node (node (node (lf 221195) (lf 3375485) (lf 118760007991384) (lf 221195)) (node (lf 12819243183) (lf 8265105201110486532124) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470487) (lf 1053947873035026490) (lf 52232641470487) (lf 52232641470487)) (node (lf 132507191877809) (lf 1130494775330652172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 864791188308672523) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 14227767336) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 125357211287616) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153058410315055288) (lf 138002266832970) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120407194820755) (lf 981901276328181844) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907571876035) (lf 8265006130714777223212) (lf 125907571876035) (lf 125907571876035)) (node (lf 6778806307) (lf 8412724213885960978504) (lf 6778806307) (lf 6778806307)) (node (lf 3326229) (lf 5682263784414951669772) (lf 3326229) (lf 3326229))) (node (node (lf 15369347235) (lf 8412490002516081475612) (lf 15369347235) (lf 15369347235)) (node (lf 6376005711) (lf 1053942375476838454) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164155175485482) (lf 8634085149367948017748) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342673) (lf 7453367393773962166294) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 104465954029606) (lf 548899)) (node (lf 126456052375714) (lf 1008892084880883740) (lf 126456052375714) (lf 126456052375714)) (node (lf 101553901350691461298454544) (lf 8855337975369133785142) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177963) (lf 9150593984532266614870) (lf 16175177963) (lf 16175177963))) (node (node (lf 385055) (lf 10470121500) (lf 972885284402954308) (lf 385055)) (node (lf 106114751783085) (lf 94561892663336) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 16107044922) (lf 66526963769431) (lf 66526963769431)) (node (lf 811059) (lf 138001461231642) (lf 811059) (lf 811059))) (node (node (lf 14295474325) (lf 131948912001035) (lf 14295474325) (lf 14295474325)) (node (lf 4362575901) (lf 1026940568519524392) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 8412697187890150195264) (lf 14832803997) (lf 14832803997)) (node (lf 25636552798) (lf 7674476113383164837896) (lf 25636552798) (lf 25636552798))) (node (node (lf 14832345229) (lf 1026940568519524363) (lf 14832345229) (lf 14832345229)) (node (lf 15503909059) (lf 125355869110316) (lf 15503909059) (lf 15503909059)) (node (lf 15906709733) (lf 128657088397396) (lf 15906709733) (lf 15906709733)) (node (lf 3408169) (lf 828753600296828940) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 1044953871946547238) (lf 4630585349)) (node (lf 1053937981793255562) (lf 109961632350236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107603027) (lf 8855392018564662329398) (lf 6107603027) (lf 6107603027)) (node (lf 110620845065368920025317422) (lf 8855491117547673960538) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 94567328481320) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 1026920777309929512) (lf 1466531) (lf 1466531)) (node (lf 136903762043081) (lf 1053962166686400570) (lf 136903762043081) (lf 136903762043081)) (node (lf 958549) (lf 1130500274902138922) (lf 958549) (lf 958549))) (node (node (lf 118209782145171) (lf 1080969471201902603) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223011888) (lf 7084369473998944649260) (lf 175926223011888) (lf 175926223011888)) (node (lf 122610245099679) (lf 117661166649416) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293443) (lf 7969759126551875895304) (lf 3293443) (lf 3293443))) (node (node (lf 12953313437) (lf 1117018061242564708) (lf 12953313437) (lf 12953313437)) (node (lf 14564335817) (lf 8486466138791496826924) (lf 14564335817) (lf 14564335817)) (node (lf 16577847527) (lf 125359358771296) (lf 16577847527) (lf 16577847527)) (node (lf 3408183) (lf 1071957875780075532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3391859) (lf 127555698294832) (lf 319495)) (node (lf 11879686285) (lf 128653330300956) (lf 11879686285) (lf 11879686285)) (node (lf 102762974726248130400632900) (lf 8855464076158700388406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 16845881461) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1543675923) (lf 864785690750451723) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 981890277923356712) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905947) (lf 7896107289032050409536) (lf 52232909905947) (lf 52232909905947)) (node (lf 16577781943) (lf 1130525564072607792) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515657) (lf 15033171979) (lf 1515657) (lf 1515657)) (node (lf 1663171) (lf 981879282807029804) (lf 1663171) (lf 1663171)) (node (lf 15101321433) (lf 8043744296414825070664) (lf 15101321433) (lf 15101321433)) (node (lf 3260685) (lf 999903580008464392) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 1053928081825529884) (lf 1335331) (lf 1335331)) (node (lf 12175328519692063694858) (lf 8855473077860397006892) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1117020816129425608) (lf 8265105231896812109908) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3547567) (lf 6125012669280108625942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1269899) (lf 3473789) (lf 936856486981271620) (lf 1269899)) (node (lf 16040452267) (lf 9150548916650155622428) (lf 16040452267) (lf 16040452267)) (node (lf 14564384979) (lf 954873077803057210) (lf 14564384979) (lf 14564384979)) (node (lf 141303419314353) (lf 1130514566540247052) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10182981046450943836164) (lf 1008906378532012043) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 15301640232) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 136352327729216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056411) (lf 138003609010270) (lf 2056411) (lf 2056411))) (node (node (lf 981870491076804746) (lf 1053958868151468043) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907571875973) (lf 8855301941074556616748) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 9150593976835685220424) (lf 15369789635) (lf 15369789635)) (node (lf 3277079) (lf 828743704692031500) (lf 3277079) (lf 3277079))) (node (node (lf 15369347205) (lf 9150359765465805717532) (lf 15369347205) (lf 15369347205)) (node (lf 7449862223) (lf 105565330604086) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962027) (lf 8634103163766457532500) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473749) (lf 855777398023864346) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 972878685722574886) (lf 1335429)) (node (lf 162730472685576) (lf 1116978477548388380) (lf 162730472685576) (lf 162730472685576)) (node (lf 132506252353737) (lf 119858981978166) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177901) (lf 9150621006130030886998) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 981870486713761803) (lf 999913479236993104) (lf 1187979)) (node (lf 132504104607917) (lf 954857684640038952) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 1008922871206674490) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023651) (lf 1130525562596212762) (lf 2023651) (lf 2023651))) (node (node (lf 47832446984211) (lf 900825483422728203) (lf 47832446984211) (lf 47832446984211)) (node (lf 864796144030826654) (lf 1026943867054456872) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338139) (lf 8412724209487914467392) (lf 6510338139) (lf 6510338139)) (node (lf 17249018049) (lf 855766401699463176) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596059) (lf 1080983764853276683) (lf 6375596059) (lf 6375596059)) (node (lf 126458200129730) (lf 136350985551916) (lf 126458200129730) (lf 126458200129730)) (node (lf 1612353545167495266) (lf 123159664394326) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3162411) (lf 828755799320117260) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3539307) (lf 972878685991010346) (lf 9463472261)) (node (lf 59926672416811) (lf 8265042150715703230492) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916739) (lf 8412679167994082541622) (lf 14295916739) (lf 14295916739)) (node (lf 132507192058031) (lf 8855464099248444571744) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957257) (lf 119852807553035) (lf 5435957257) (lf 5435957257)) (node (lf 1515699) (lf 105557411708968) (lf 1515699) (lf 1515699)) (node (lf 136904298930389) (lf 1053965465221333050) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147479) (lf 1130517867088445482) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860629) (lf 954873081494143048) (lf 14563860629) (lf 14563860629)) (node (lf 17248559295) (lf 7896026213243641315372) (lf 17248559295) (lf 17248559295)) (node (lf 1008928926708908190) (lf 126457259802696) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3482023) (lf 7674638242969750470664) (lf 3482023) (lf 3482023))) (node (node (lf 15101075615) (lf 1080992560946429963) (lf 15101075615) (lf 15101075615)) (node (lf 14564270217) (lf 8265123224305089069100) (lf 14564270217) (lf 14564270217)) (node (lf 132506789404901) (lf 136354475212896) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391803) (lf 999903580276899852) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 127556100948016) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 8043735265026314502172) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 900825483422728250) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792527724592) (lf 1130500272620437512) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10134659219) (lf 1008900880973791243) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 1053947873035026472) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287955624935450) (lf 8486403099391829803072) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1693419988264583256) (lf 16845881528) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269787) (lf 15435874315) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1053936877918699564) (lf 15235375299) (lf 15235375299)) (node (lf 15101305041) (lf 8855401035659521736776) (lf 15101305041) (lf 15101305041)) (node (lf 3244303) (lf 1044942874816839688) (lf 3244303) (lf 3244303))) (node (node (lf 1466531) (lf 774704901707366428) (lf 1466531) (lf 1466531)) (node (lf 129207314768067) (lf 9150666019036560490540) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030211084331) (lf 8855401042256591503444) (lf 61030211084331) (lf 61030211084331)) (node (lf 3293509) (lf 828759098526138390) (lf 3293509) (lf 3293509)))) (node (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 999910180299456586) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 8634058096983858167836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384919) (lf 1026930672914726970) (lf 14564384919) (lf 14564384919)) (node (lf 9445818464107210014896) (lf 1130494776001740822) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14295408787) (lf 1053942377691824182) (lf 14295408787) (lf 14295408787)) (node (lf 2039993) (lf 963886874261880872) (lf 2039993) (lf 2039993)) (node (lf 1810525) (lf 8412670166292385923136) (lf 1810525) (lf 1810525)) (node (lf 892989) (lf 1130517869235929162) (lf 892989) (lf 892989))) (node (node (lf 33537051025429) (lf 981902375839809622) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026930679425286276) (lf 7896107278036934131756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007331) (lf 9150611991234194735176) (lf 15504007331) (lf 15504007331)) (node (lf 3277083) (lf 7674512144379207122956) (lf 3277083) (lf 3277083))) (node (node (lf 30239321546787) (lf 100066027552796) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040730831) (lf 8412580088802280210486) (lf 16040730831) (lf 16040730831)) (node (lf 9224444023324234498218) (lf 8855473099850629562452) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3490135) (lf 8191147086930162090010) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597579) (lf 3457381) (lf 972881984257458214) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 7896071240443822080028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670280) (lf 128655075131446) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584211051) (lf 8412724223781565628506) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302667) (lf 1026906486276390940) (lf 127558248546398) (lf 1302667)) (node (lf 1080969475564880044) (lf 1026915279751708712) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12691900407449987498056) (lf 1117009263874179130) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056403) (lf 1130500274633703462) (lf 2056403) (lf 2056403))) (node (node (lf 10256777044238822162438) (lf 12886040640) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864796144030826654) (lf 1035953265466703912) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087639) (lf 8486529200181396406336) (lf 6376087639) (lf 6376087639)) (node (lf 1157561459784024256) (lf 828753600028393480) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1564831) (lf 1080987063388209163) (lf 1564831) (lf 1564831)) (node (lf 48933703852101) (lf 8412670155297269645356) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608643239) (lf 131955757547606) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309867) (lf 7969759128750899150860) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 972881984525893674) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 8855337961075482624028) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14430134419) (lf 8412697182392592056374) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 9150621011627589025888) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11879456909) (lf 126453166161960) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 125351036928040) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 1117018059967332410) (lf 16711885013) (lf 16711885013)) (node (lf 974903) (lf 1130534359763107882) (lf 974903) (lf 974903))) (node (node (lf 14563860617) (lf 1053952273296474184) (lf 14563860617) (lf 14563860617)) (node (lf 1597507) (lf 8633895976193365557292) (lf 1597507) (lf 1597507)) (node (lf 53332690051161) (lf 7896161336625625464904) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 909828288926007304) (lf 3211529) (lf 3211529))) (node (node (lf 12953297041) (lf 85765799608348) (lf 12953297041) (lf 12953297041)) (node (lf 128107668906181) (lf 8412724198492798189612) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 136354743648356) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522875) (lf 1071984264059142156) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490069641) (lf 3506553) (lf 1044949474571059248) (lf 13490069641)) (node (lf 7449468971) (lf 8634031075386093895708) (lf 7449468971) (lf 7449468971)) (node (lf 990909030104334484) (lf 981890277923356730) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074449) (lf 1130522262853320712) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403111059) (lf 1053936880133685292) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 963880277192015912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 116561118134336) (lf 122610379350171) (lf 122610379350171)) (node (lf 141303956185305) (lf 16846225592) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85232590831888008332066826) (lf 16107044875) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021381) (lf 105564659515436) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859683) (lf 8486484168583169130568) (lf 1859683) (lf 1859683)) (node (lf 3178773) (lf 8191327221019652587528) (lf 3178773) (lf 3178773))) (node (node (lf 15235080355) (lf 7822194192156302082076) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173196812426) (lf 963870381587251254) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13355938164705535475786) (lf 8486484175180238897236) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3244363) (lf 127555698081814) (lf 3244363) (lf 3244363)))) (node (node (node (lf 6346382602072256233604) (lf 3506559) (lf 127557308973136) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 8486511165991677591580) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967038103) (lf 1117002666804314170) (lf 14967038103) (lf 14967038103)) (node (lf 9445818463007429755056) (lf 138001461198870) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10537312389) (lf 105557411708939) (lf 10537312389) (lf 10537312389)) (node (lf 1414163272303001626) (lf 1035944469373550632) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6510321749) (lf 9150539929242110165056) (lf 6510321749) (lf 6510321749)) (node (lf 2056429) (lf 1130525566220091472) (lf 2056429) (lf 2056429))) (node (node (lf 10478164998020038606860) (lf 1026938372113596502) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13893181635) (lf 8486403088396713525292) (lf 13893181635) (lf 13893181635)) (node (lf 1876069) (lf 8855491107652069310536) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 8781316788803793485836) (lf 3490077) (lf 3490077))) (node (node (lf 88859811084653856798556166) (lf 8264961085922410414108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1827023) (lf 109963377180726) (lf 1827023) (lf 1827023)) (node (lf 1941613) (lf 9150666041026793046100) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 999900282681540634) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p34890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46e4037918323aa439c054826d0046472c733867b1d523a741f082350c9a3a9c2ee8bd2a3f31bb4031806700d23a1c74e81a523f1489e3d58e77244e0134771922d04b602543ab87290eda0ccc18c82bf023548b637786ed07da48ae8948ea68247013404a8e750245394e05a814f1ca5489e06680d3244d48a643b87b4a44f46dc7435225814e0c82911c6ef0dda488603983dca43f1194701521d805a015290dc6a10d2a067c8dc82e106414866432874aa42f466c1445215857e4682909d0dd0e1d4846355917721bb1bec86e8874a41f433440c520da3f63bfa8d7c5850d2646bc40c520b808201fa904c1a923f63aec268819700d6013c3938095016a04e472a472780d6013c3aa87570e4e1ca43ee878703fe003c1e5520780d2013c0e891ff043e1e163c288650f31481602791fea3f70ffc8fd4e5d9d4e39748ff80b5224547f61f891fc8e670254399875ca4071d5c04a52018352467c18e832106460afc14687a70e461d4c3c180950402057474351ff83a207fa8fec06d0dde1bb41ee51fb8dde47ca8fcd18304da47de010822ea3eb09b411751f1857e47c418c51f388fe14ea8f8c3331d8547be37786ed07da44a4764519f80de467a003c069046a02c400350ff807643fa145c28b012947b603991e187e202aa3d5c27103a647843d5472d8e5a025273cc8530ed939d63b688530ead1cb639687588f5709c40e9820d0b523b7a145c75b05161cc639887aa850f0a1c74b81991ce90a1e0ca81971d09001e12d86ef0dda0a1c8ce87a7000e01343918e790f2e44a410f85dd1d0147ae03380691d1147a674581951cf5479e74481951cf14796036818b232d478e4318768a33302548cc873ca3c30b3c10551df8dda2a8c3138aa0a3bb0e9c1bb51db857e0c8c8e8472d8e5a1dbc08d51d984b2013c04a919d0eae0c8c39483190f0e0afc0fe51d7832a046a8eac185237d474e0a182bca3a30a1c89081fca39f218c3c151cd90ca1dd28e5c6ff0dda094c8e4c07104da471e0ea822ea38b21943aa51c3833e099c8e0c335063946fe37791bd80de05b28ddc099053946e60cf8333063946de0d29182a36b1dbc41d8788a3671da4431873ca36321943b04ee3a3620bcc77151b186320ba477151af90ee21328d6c6ed225546ae398878a905f21ac41751a98f160254398875aa33f1bbc8cf51a785a246961998318a3471d34394876301d946860e881fca33f037c0b8519d850e466e04a87a72333218c3a95197807e01fa8cac6ef0dda0fac8c9d1291df946462568482a31f026404d8320a31b09c48c5c1d30415462617586e4a30f09c48c2c1d30419211e43e86530e6f1cdc42350cf8d661c3486786d6a3071bbc8c0c06f02e143461ff853a86371acc86843198636029418c47b3814e0c7239dc73b0f6545fe0ee81df0d5145f62e086e28e731ce442f517b8f860ca28bcc12d05c105f60ad817ca2ef1acc3875143a2861ed239ac8590e6a1f1c19351758cf609e41935173855a0af28b8c1ab22be0c728b7c6cb05d61b9a177c6cb0e2e0bbc373516d8f960ca28a0c713228145ae8868026a2d3075402081f2a2cf1afc38751658866455a8b1c329059245863e187ad90ee1eb28afc0a90a7145760d5831ea2b70bdc15e51598866129c8abc50f22ab040c22d51538e6a1f1a8a8c2f3229f042415e514d8d9212cc8a5c71722930bd4373485190a21a4a3f6c85b0fd9451e02281f2a28b201440b87bc8fff21dc3ff514390ee21528a0c5bd0dc544fe063829ca27b172437147f390ee1fca149c29b052602aa32cc6590e1144ee1368226a27309ac11451378e16194443a8877108144d62a2842990b2216c409441f883e027421451338b261c1c22c51318d7e0b1a897c6af091210b4227512d802a008c1ba512b80e207541368228a1df0d3c877512980e60fe41a783e0a24f1c5437551258e2a1c642e95123851244863c188630f4d447e1ca86cd0725447641d876ea2370fe488cc395222f16742d286a8a22b068429b51138146009a888c6ad0b12443e37d881d10b621b2886c1d703b21aa2885c6cd07f20e52884c3f90725441e20180aaa20b1a5c3518482a2071c5c37551018d8e1ba2730c4cb21ce398287fc3c500c143f626086eaa1f70fd421350f9814a073287bc5d30b9a1b1c37386fd0d510f061e08060a1eb03d4879c1e5004d43c61348644a1df01cc1fc83d8a1db1a5424190ec8ab7156c2ab87089cc339742688e60a1db1bb465250eb89061b3487450e580e60d2487250e987e60e9c29ac347072914c629a80a70a61439e0d0855107ea14da872c3f107b1438e21e843f21bd438637d832710d221ac3e250df83e207a401350dd90ee219a86dc26f045543660ed8226a1af1aac36c858521ab215c40dc86b1035434e35386990346069416f441989f21352208c411083202aa868c6d90e1a433e42a90cd90ee21d2865c71505e2432626286e6a18f039c0b550c5a18a37a42458e0ca18b123c24a8dd6a1871aac35c86da98d331a4183830f142931a6515830b18d14306187831116dd42fe515830d13d942f621b8439004d42ee15490b9860e0bf285bc43109a542d685a848f0922334a85acccf0932340a859d0b31806126461a50b3891e12446034d0b9a1634742468cdca1630a04304823ca15f07ec10a46d78d561b5a856c4071b6d) (ReplayFast.packedGroup 6 0x1a014d1a903fd001e00380a5243639fa003d27f0226066c05281a125064a1c7478067000e084c76b8ec706720b0a003c19b250e3a3c93f8113014a068494180291dae001c0d742e58bba3aca0d7c6ef0dda44a477384d1159d001e0cd8e8f00ce48dc0c98099014a027c02586ed035e0ce476380b504b20b9477a83ef233a08c41158eb3000e482c73642e584b2029c05286ed0c8e190c2ca864903fe448414640298226066c05281a10052486c747402980ce0c8c93f8113014a4a0c014821324360b0e0c98099014a012c91b8ec71de60a7415292612492198493882311d6639b477a825d015e0fbc90e4029814a044c941927f014e027c37786a10d2a1bb494382e500520974759822f004a0f849428ee6805348dc06980670326029c02586ef0dda0b0c77480b707ce02543a987550eae218c43288530e7a1c943ba878703fe16548948ee709a2057c0b98029067e00141ca839d00b100a604c809f009600a400842c395563b5c16182c1246e034c025834503fe1e2c406872f1dce0fac26883248e5f1bbc3769128868b029c2ca8ef3076221641cc4343821e117a192ce4f00ce064c025875b0e5e1de404a815f016a05cc187927d064a00443e28343068a213e435884f0d254a1e08980a524354a162688aeaa507486c77752818ce20a9293fc113014a486c75247a98e821ea28ccd19900b949f604c809f005300a401580811cd948de052809f0dda073c0e89236a4f7095c763527985d20b7a93bc0a7014a1bb41f68f0324eb16c432352278dde1bb49135273a2523b9a8cac3ef232949c69308eb3014e0264052809f0dde1bb415286611dea17741ee8ee6a3cb099c8f251c5802202548e287248f3f20343cf526f8dda3abc8e3c071238d49860ea92608fab214c3ea526d80da1bb4124822aa4d71d5404a526984d219d2933c76101d949960388cb6a4c702fc14e52618dda01c4123822ca4bf012c057807700ae49763a0874ca4b7034c08d525989f210c428a84d4a4af069492ac267063948e668482150f262172684c6ab1a11454e18686db84fa0cba0b6d23900de1b6c37786a1033605b40c182e905791e468a98790a4a70c1c1934cb78dda32da928c8790f6f21ac3db479d90761e72927c2710639492e3f387c10ea1492605f824f053948e636d82e91d19464603680bf049e482a876d1c31d15386e92387c68e671ccc3f34cb783b609ac1174c5584ca082a5fdc6d910eb1bec42b886b10d11e4e424879290b31a5434f813b02a6120a0a2c1450679199e33386428e731ce43f847b584ca462a214c4290a8d1b6e3da86ef0dda1b6c657869f234a490c727811305ee3324684885510ee21d48bb85130a3e145c65290ed095a32da36dc6ed0db6315442c8bfa9a131acc36c4c558db6216418c8ed72486044c72786bf0dda0bdc6948c550a2645dc925887498ab1bbc3768d130d2a1a7c777851f0a2e34248c88d1a97a72f4c74f4c3990f22006435880090b30bcc3dac6a124723b5a36dc323060e0c649218e4f02263b5c36d82a905fe1ed43df88770f9e2154440885905ee30e2621c285064d30e68b386ed0dde38c434a869f0a26147c28b8e1b2322390a42cc6b90db11b6e37686ef18860c8c18c92430226393c18386950d3e492462a86b306521f1c3e6885b0f9e216444086db22ee1214289851f090630e2926ce790f35492e43b88550db14926191831905ee3b5a8bdcaa50f6a21dc8bd524790b62162922c75b0129490e74790ff1cfd490607582bc9cfb39f491fd0ff1d1948f63fb881710fd1fae43587eaa477040415e5239857a47647465237845e3aca91ac3311d1948ce35e85190e1d48be77383ed1de9477e03786ed23bd47960d28320a3bf08b41158021014a460a8dbc1cf0459467e0cd91d4a1ff068c8cf4e6180de1bbc015802d1cda39cc06c818902dd2a9615482fe954702f48f248ad8dda09d41fb865f0c8522ae43b887522ed1d863b088650e7d0a1e8d682790dde1a8434e86950dfa1bfc37691a5050e3b8c3d5825b236e2a3c54d8aa3115a22ac8ef861f0c5216d455291290cf643fc730920123b20af2730c15d242e02d473052019d12177474850ff818643fa8dbc7ab234a3a8c1098e591dbe030c457c03b0a430ee40304287a34a1a8434a8275033e0c8414382e10a423a8c10981391cb114868d6819f0d2a1a8413a8321234a0a1c170919f23d648bc18e83230dde1bb45478a9b115e22ac8db86470c8602ac2ca8649015a06fc0e59201137a14dc290815b1d2d46de1f183fd07ee100c758919d01723bfc77b84d11d253ac60ae85231d2d0a1e13a819f064246948d686ed05b248cc31f8647041a19241f183f7080600848db91eb050e0c8416c831d064639f40268eb11db6095c05c828aa467168c76f523187ee02aa917c25704b23a72915c4030a6d489e1f5922aa3b303648db51978132027c8cb512384ea096402786ed03a247641f186470c861654324912323fd487610f8095238a1e623cbc8630f2d469617491a4a3f3174c2da47298dde1bb48948eb48e47013c12d80950eae1ca43c387530e461e9c8ff91a1057e0c6419186210519469e038826d0dda08ac1178231039e4762733c8530f0d1d0642987409ca7013c109921c97a7469c3d591f91ca63b8c37f86fd0dde1bb473b9227032606540cc8e871d56)) (q (ReplayFast.packedGroup 6 0x1de600386ef08021de48ccc1951cf647cc73f47799df21004161806700961bb475282d90426096475981d10ef2191c31e80a10136192490b8231046a39b402080829d3f193474f4eff8dfa1bfc37691b89df30b0c7634ef79dce17747174eb98c9a102a74fc6ef0dda38bc3138e2a8e470c9474f8ee28587057400386ef0dda0b0c132872307c63ae4905924907da3bdc06580ab0c52265277bd2231ded3ae61f183e907ca47ac8c94e8388060fdc77f47238e460b0c132815d000e1bbc063894d01551c8e8e187229c43388428c8e028e471c8c1ff8e7a8e470b0c932872324ea0574033804b0dde1bb404a875510ca1f7493d4e7b832e3bba391ced7013a0b0c13283390e460a9218dc6ab06350b0e8e182c29cd709748d042c38dde1bb41618ee91cd60f8c333922e9cd70b0c735925b1ddd39ae1618ee901960574033800700961bbc37681971cf6199c1929249012a1d5443287dd22523b9c17280ab04c639aa172c6ef0dda01c417289948ccf1bb413486669cf70b0c73bc3f31dd10b0e16183e307d20f94936919285870b0c033800700961bbc1ff853b24da118c1929276964f21943ee47e180e2098c05542c382ba019c02586ef0dda2c9c1618eef032e44a47738e77064a02543aa88650fba1f841e54e778dda09a4391864285871bbc37683e707ca0b0a593c15d00ce012c37786ed014602a41f18eef032e44a42008ee7064a492404a87530eaa218c43287490fba0f2c0028b271cd706bc7594b278dda39ac1158e6d046201ea3f0c6ed0dde44a4773833f06823b9477983ab0b2201241bb47238cc23bca0c9ce6d1cd63aca0aec19302ba02d405b925b238648320aec15d0f561f820aec15d0dde064c2898e771cf62c9c8738067000e1bbc3768ea91d963a0c1099129032a3bdc1f68723234e3ada593ce7b0dde064c0038b270a761a8434a8267063a0c8419891789cf739dc30d86ef0dda48bc9424e7782ba064c5939249246e1f8493f8ac58dde439a3f0c19324b60576593815d23d649241f487e10f563b1c12d92828fc3057413291c3164e05748f5924907d249f4941415d880a1bbc0c98007164e14dc29e853b08c61bf437f919924920fa494291c30cf63a7c8fd8471243609b473d864d0fc206540ae8e7704262b123f0c64d07d2019c02580950ea61d5c43188530fc21db42078ef9074a084c3918eb89cf7019c0ab91e91cf6034c8f88122a50b0c94941c1930dde001c593853b08c6019c0259277a3f639fc06981951ceb025473a811ca333101459386fd0dfe1bb4936919904aa49da8cccb2724da101437786ed24fe466489483e51dcd49fe37e86ff0dda09d493bc6430c8e168433f519983261bbc0038b270a76019c0258ea51d8e084c8fd84711cfe3bb40ca83a5233149b637682690c8619848e18ef2a4b71bbc8738ee8a46f1bbc87391c31dd1487e37786ed07c301cc1f04b2787fe064a591cb230c4e2c9a74fc25b04c23a7a906c6ef21ce3b2a8dcc2732372190a900c3a1081147ae139920a9d07483474147798096165401482130ef1472629e840ea373191c2d1867e9e0721e43854ef9800e012c37791fb07fe39dc91b853a9d63031c05542d984de0f720c9c6ef0dda44a416c8193016a3b3c8e18eee9cd7098c936419383260b647818ef907da3bbc8ca8ebb0bba39ac3d58eaa9cd7064c16c8f03232a3aec03381570dda39ac76782130e463ac45614e6b800e099c735831ca32b1bb48e44efd813a0a925e9cbd31d450b6637686ef22520b6277ac57f03e53b66015807a85b313440c99195032e019c77e82d91db23ad4773827104ce2aac8dc4ed985b2134477a4aab816a2aaa16cc19309a23bf41ee8eb504be46540cb806700960b6404a80b51d92470c77342d98326134477e83dd1d6a097c0cb800700961d5c429876d0f0e3b9c190831d057e3b6416c8ea6a3733a9c764912184261c8a77ac26d1dcd3b6602591a104263b641988ec89dbb1d043cd4e8587fa488a740c213051a44848d04e6b86623b7216cc2d924b63a02732c0b5015e39aa555d1c31d910f7637691c68327064c1ee82751ddd0f7677791b91db9064e37786ed03261344773827523723b620c9c07307fa0f72003c6ed014a029c0cd8193016a02bc05b80071d16399474991fd0cce4802003c19f03423bbc8f580a5014e001c9058aab244606840cf819d0dde1a54376869f1cfe3bd477385dd1d0a120c90f8eec9d0b067c0538193016e3a1477451eb800e067c8d44e8581320ebc2ac8420955706840cf8193016e02bc7778ee91cda13445554193800e029c05286ef0dda064c894920b2401064e0cd800724ca47ac0c980a7014a012c742819f034249f493b80950eaa21943ee920b0dda1bbc93dd1291d663bd40d78ee6a45f44a4917475d8eba0252742c19f034249ea740ce8509a23a0293ed1a904be482c77a4ebf8e520fb475f5277814e029437786ed2416465493b82c2a3271bbc3769192a4f71bbc3768eef2252134477352759d66097c77a527180960472900c00724ca066c74dc16d24023a6a1e8c5dd07a1498615f820aa4933b8c77a523788c6034c08e521d8e821f92905c6ed24e946a69328eb29c9f1d4c04a4aaba3fa3b9a42cd27b1d651de62d08ed0868b1bbc37683eb24e50c9677a82611d490b0e8948ef8835f17741e74007833a) (q (ReplayFast.packedGroup 6 0x8c418e8321039e476a04ac00f0126022c0478053000e1bb40c98e8904ea0c741908323057e1c8c32484010c85024e397805301260c948e181ae8127014c172800704e20c749328093012a06ec8df409580a6003c744825721d9024e02982e5000e09c418e804b0dde0f4403791bf02e203340df80ab07c60f7404a806900d6024a1eec053000e09c419082bf00961d5c429876d0236014c003827106420b3c0078e7c87a3014c172800704e20c84167800f1d190b9602986a10d2a0b9419290ff035e495c8f2833105c10c9605a8053001e43b2172c05305ca095419290ff24350c96029800704aa0c740078e8704b248d474542e5864a014c007816d05ca18a477142e585ca0d1602990ff04ea486a192c2e500a60c94136834500d201ac75a4345801e05b416c805305ca0c94136827505863b8c02580950ea6218c39e815d0bba44847534325a1fe486c02942e585b2003c7458e911d0e0b941f583e51d2e2b1474942e58426003c748806b00a6001c0258095234e1d5c0c98e8910a609d43c3921506410b66029800f000e1a8434a8267063a0c84198923f05c1014e00780070dde1bb4747806f02e2008c02983df1dcd014e00792431d1e1bbc037800702e203340108053035e05b403582d91d4a499475988590bba4924139832505ca0664777840321ce3bfa172c04b05ca0252192c3e323d50b96025875710a61db4930811a85b301ac0078e8f0dde01bc003817101b239cc8df817300a606bc7308ec71ca61cfc432874b23aa01e473642c39d923abc2ee8ed2835f001c8ea8e6482bb1bbc037800702e203647578e711ca63a72029c00f02da1bbc376815d2492014c2ee927280a7014c1318eb28327003c74d415d801e001c1348e8f00de10047584053801e001c37786ed1d1e3acc03780528127003c00386ef0dda3a4475a8053a3ee05c2007c0070dde1bb40ae800f015a02d405b809303263994765806d23fa2aac1618ee3232a3abc2ee8b1300a606bc6b042c384ea48c20c9d1c30127064c0ae800f015e02dc0498ee90dde1bb4736924923fa3b9c2ee8b130326024c924815d001e02bc05b8ee91cda47f477385dd0dde1bb40298d6107623bca0c9c00f016a3b1c00780af0325024e00780b501260fdc3338ec6835f0ec47684093801e02dc774400f82ba0b0c0078093068a06bc77187ab07a248b48ca8ebf04260f720d7c345001e0f8c0d782c3000e1bb413a831d0642190c19182bf0c920b6417288ad1d0a1d540498ac5064a1c8c9138eaa8e47012c74043259d920fac76742e5858606bc007834505b21bb41f1809102ba019c3778ecb1dfe3aa410991231576087458942d9864a0b641728e851d6a0fac5628eba868b003c1a286ef0dda48ba1a2c00f07c647ac77b8ef90e46003c048809307c6001c02586ef068a3a9477782130a7611fc2318e7f01a649c43b4876f10c620ec39e878900aa47fc01785950eb11c8e00786ef0dda464c91743d1a3de3b4a192c2d91d5d003e161815d1d3e003c1928ee30f561c8c1e88bd307bb012c02886ef0dda2aec5898627043a177430f91291cb90f46161800f064a1eac3918ee31d3e0574033815700961bbc37691951d3a084c58986270e5248248f3872701290b9675b826d05c90c9600781af0586001c13a8321064a0f4445683dd0eab0b3c76f43dd801e0b0c0d7832507a222b475643d1a3723aa2192ce9f064a095c003800f04ea0c8415f831d064606bc033804b0dda084c8d0878b0f062034431875b0f4e025414681970c923a0c3214325801e09d474f81af05ca22b48ca8ebc85cb001c19082bf063a0c8c02586ed1d6e01c465b91ad045e3aa411881cf042609648e8400f9d3e06bc161815d00ce012c37786ed1cf60c949328859012a1d5443287750f321f741ee87791dd249248948ee705ca17741e8800d001e057c10f8173046208d473680c101091de68d4832487bb06bc19286ed04e63ba41fb86470b463bca192c1af1cf63a7c0ae806700961bbc3768779064a02543aa875710ca214c3ee878707ba3ba475292492252084c77391ff07a216541a08759a1d23b921eec1af1cf6019c0258779064a02543ac883b10161d4c431873d1d3e05747748e771d4a3acc1ee8213013646648748ee5005e01641ce83a307323bb4210846308e214f42928eeea33301c434e86950dda16542da80290762073c1168231242e1924211519385b23aca73dd25b1cf53bde0d78ee89d3f0b0c77c91a51d8506be16186ef0dda10140d783e307d20f948c9927f24e506be20282c302ba1bbc37e86ff23e219ec74f87ab1dc606bc3268b1517a7084c5e941af858647c474f87ab1dc61c8c0338157000e012c0d78095032e47a48fd8ece835f1d5443287dd035e3abc136926e835f1bb437791291d92057403381ae9d3f101416186fd0dfe47c433d815d1df2482c8f980070dde46648f883251df2101416186fd0dfe19ec0ae806700961bb49248ea51dee193474f821300e2165490b8029046246da8f9cef9080a0b0c37e86ff23e219ec0ae91f32417499477bc6ef0dda4924759864d22523bda8f9c3ff1cf61bb4377815d23e2101416186fd0dfe19ec77c9129064a02a40518067009649247528ee70c9a084c71792170bba08c41158eb2a3e310148f882c3080249fa8f8c40505861de48dcc4011dfd) (ReplayFast.packedGroup 6 0x15b42fa513386d644ca860c51709ad204e8608812a3271acc3f3885f0dad45863f68450a2831acc36b913d90aa4334387513b84da0c7289cc3630eee1f8a891c71b0e1144861428656a237043422f510b8ae215bc01350c78a02431a884c43509d93bfe27d8efe9c37386c19441c1838206c405551078502090287fc6290f7543d62ff8708a1db1e0437d50db90ea1b5a86cc4bb0ead42c60358069216120c69238830a18f019c032830f02fd430692386d6a17f0fd420e80aaa163158c2f2507b8e3a1c227d0c2a906093bfe21784d89df301b405e80aa9def0d1c1d483929de7010c0404eef83323f623a9c0b7015e02d47d044e787fe066c23c875309ce07042994eed8ae617d2757c26706623aba774c52d087613b2773c1a301be05a23a9c4e70ea53b9607281689dc7440c89381cc907b02d4109825d03a220f276ec43b0a0a149c2764ed981b2066c0c181689da707cc15782bc9cef184473b4667835614e22d7c57b0ccd16ae2d585af0d513b3e03681909d97143c3844ec986a60d443544ec7831e0202435c03f10d53afe1a683748ce7063c339833b86761c22339c18f0e12156c33982a51d7702a42124eb787e60e52754c267018e3aa275ac42f09a53ace13388769d0f02fc7434eaf81964a02756c3e920f61684755c3ab07293aa619a829c9d2f00ac1d08e969d4f1d1c3c5840e9d4b45841934e678ada164a439c25d03a201a402792031cce21ca74fc26905393a76134866105413a6e01b80809d2f399402b466b8ce619ac3844e9384be480a747c29d1d1b02a42104e8780823a1a745c03f01013a2612885fb0d4a0af2743c24f010539ee0d58e7a9d0b19143218e838ae617ea740c633015539fe1a683789cfb100c5624e7b84ea441a73bc56d0bf539ce30785fa9ce348742044e6d835e057a735c6690ab5399639f921900f1398632485cc9cbf00ac02a4e5d87e60e4a72cc11d236a080a72bce571cb1396e1f984209cb302f42114e578cda19a43844e558136026418e4e53a4521dba728c34706e9393e01283769a170e9402e4cb7a21a07ca5e9c44d01dd2b1613a864495570d1c1cd4877833e0c5a439c1fd10e30afc18b483d846a00ac41e486f88f64462436c74100b114d6200853490d7062c05e8080907302d41d2883890d30fcc1cd48678f9a1bea432c4170cfd218e303877290b70d1c1d5837890b300dc429c0bd010521463af80ec909b468c03b48498e82017241fc0c1010520f610f8edd00a920ee37d87cd06510d361a6834b0d5120e632683e9081520ce3ba87fb0a890b8e064842085b70b6c34d82e28053013c014482da216120a414c34f2235209e08290f4904b02dc900481f80ca497a40ed0b51a15205e0328ed8902b097490340598096016202ac04b00a9016e025805a80af012c02b405d809601722c3c6ad0b0d07f602781fc80f7019403d421f80d2087a0afc06702bd01de0328076879b01ac1e64203809e080a0ffc04f03fd08060278200823b013408e411f809a047a090c04d0241046e026811a879701ac1e543cf80d60f3a03cc06500f1114635784508db31aac36c46dd8d561b72227c6af089d203e86090be901b0c3485845898d5a16222c1c6ad0b05161635685849017216c428480590b6209a3fac85b0fe91ec642d87b08ffb216c40e477390d61dca3d1c86b0f451df6435877c8ec7214c3b147db90c6393a390c8630e411f3e43187da8f9b1f3c3e647bf8f9e1efa3cac7cf0f291e063e787808ff7205c40a47f7902e20123f8c8170fed1f9e40b87f08eff205c3bf47dd909220ca3ecc84910511f4e424881e8d2721dc34947c190ee20b23d5c877104918363e0860c8f4b1f0441f479d8f82203a3ccc7c10ff91e2e3e087e68f0f1f043ec4783901a20f23bcc83b0ff51c9643287248eef21943e946fb90e61bea3bac8710df51dce43486fa8edf219c37d476d90de1bea395c86d0df51a4e42686928c1b20e430640118e560042392c72500211c8639080108ed3013c735476581a601348eb475b80e244e23acc07122751d5e389913c878301241e043d980e60f62043c06d010d020e036808287b701cc1ed43df80e60f7a2fbc6ed0bed08be038822e844f01c4113422980e208a2115c07104551d5603890d8845b01c411644ef8dde13ba2fdc6ed0bf513c637784f089e71bbc27944ed8dde13b2040c06d010101fe036807e810b01b404245f98dda17e22fec6ed0bf917d637685f48ea701bc863416b80de05aa0b4c06f02d105be037816e89eb1bbc27a474b8d8e4502397c34f2211001e0038e5e8e53001c72b4727800e3952391c0071ca1199e2bc80268c5321243d243dd816a394a1e8c6c90dc50d160d0853a864b14dc29c843b09e50b96309825285b31e743bb42c38e0a0cf20e7d1c3012506fe3a481af90c61dca049ced7000e024a0c9c0071cb105c60ce80aa82db074c0f9415d80e2436a049c14f1cb5023e137864680a700ec030400f8b7e0182003c0070f56014a003c6ed0dde44a402980070dde1bb4047806f02e200848fa808f000e0b64029800f02da0d1477182c323aa472c14380930bba08d473740938dde01bc0038171019a46fc0b9805323b20b64049808b1ce205740169266812b20ec3b2408f85b2024c045808f00a6003c003804b0dda3a1c7458213012a01c48d6826d045e)))) (q (q (ReplayFast.packedGroup 6 0x140495549a98a02235418486ab00e601c424a92f1258e1ae436b885710aa1dcc86685ff0c0a182c4d485f925f3186c38652c7892a140435592c6a5ef18c433b52f1892a140418486ab25e24b1e96392f58ee64bce42b86dca5e301cc0388e7706121aac86188570ee618144ae52ef8962120a976c07300de03ac15e85470d4e144c27a52d3a5a61bea975c4b508b14ba60368071052e4b82973c70704a54b96036806f0a1e043c0c852e38a1612848d348f58d721ad447a52c98146027c039806f259214e42784bfb8d562fea96cc5630b094ade96c88a2a2c701cc03886050c164b6a7d2c42f08a122a6039806f0a0e10d42794887a5c6028404f9163110e0c84454411382260b22454c01b013e04c409d92b7115204cc7d252e3910e458c00d809f026204ec4b1809f012e12cc961871503994b8630b8252a5bf1db43e98582a5af094c05080970549221e8b1890502264b5c44386b905520b2496786d89d0b3a142fc52dda1ba1c32955c30925554b5e04f80a106424b5a96dc95d1cee255296cc15b13294b5e099813b1f4b01b40378fa4a5a31ae496852d58f6e1eba969c7bf15494b4616486d7259f1cec43052cd83a21c82729c15b1ca60bfa963c07300e2181430592c711ed48462899210a597145c26a52c980e601bc962c43b09e54976015805724ba205a8b1c9050226458c96252c79cee23ca4b3c967092a26328b1c1bb11d6247c18386b90552458a962c01b013e04f4098806d00de04cc09d81910e0a4b0c4b147398e721142961c6c90dcd4b06405887aa57f028404b82a0a57b1cdc3b65161a2c21caa95dd1f3089d4ae635590daa56f1b2425987170dcd3e967fc8fa502ea3f2295ac26b03b6083262ac0c72562074c62a86cf04ca0a7419a92b3855a0af409982dea56309948c252af8086020a956c6050c4e1dcc43c92a2a557181410e876f24520bf20f0c1e103c61aa22a7c54f0a713aae1a38eaaa553031c19c829ca54f034c73a52a580d60fac3ed52a38d761c32950c0c7253f067c055529d818e4a6e0d080aaa0e341c41d0907ca53310041cc52978ce20fcc211529584c6091c949c1d5044d4a463039260915722ac42a528f8ac6435a946c5892517435436c5289861a0ca2943c381004d455628684a108664552942c6ab10eb430c1868874a5070c3414090e0a503194c93fc73710b949f661c84d4859b0f642fe42c5858a1a2c166527b805601e293bc4d1079549d63d287a08e9f1d3c03c527384ce0a72938c267063d49be3fd8774a4db02dc1f28e7497a700d45e9526780e209b405547618746113402b876101dd39d60268e74a4cb15d492fc6cf0d51490e04e809b0c8547f6326828c8347068c06f8130a27b0ffc1cc4ca587f247f2153c1a504da0c5a14fc2a701360a7a650d13d21851bce34d86f322b52ade243906694d71be492d85190fd2283e866870a912b131489346f394d61b2c36486c70d621a6c91f8109112a283c183830b061228744f98a1f13b20aa421681ed0de62892507c31905ee283c50189f1061a275c0f289bf041e07ec8074a0f8dee0c3c1888bd9168a07b455b8a0f18c529fe504830f18b522560848a6b01d61b2437c889506220c2c53f924319421fb45a64ca18d9229ac17b81090e2e2254188830b14fe490c29e80eb0d961be40f6925f067a06cc76c8321014202a441385390fda1b2437b86b10d32328c9308819219a1c3c38685170c4e328465283d709e9497e07586f704f20a5c4f28ca324be49862b08584a4bf1be437b882110361f9c421925b194e1884329525b885a121c22852438dee324c5a581ed193215842c291af90322f8e866923294ff1ac43658a6b112a0c2c18891af14fe07245f151af83922d4253fc6f703da072455e8cb5141f07ec2b0858510321eac2cd49ff8c4240724fdc5990f5620624f2c6f90fd92256084869b247e29ac07586c90df2072476c88951416282450787ed885a1fb244ac69b021248fc36486f70612225452a89df14b207b49198a5b10f2158440d8584912b0c2434d923f0d961b2437b86b10d32279444a89fb13c2209c15481ed14d215843798585085e206453290cd0e1e1c34289862709ea0f5c53649e593ca29fc4ff49e5885a0c241548a7f0de627940f68a7c8de71bdc3798561235d29fe37c925a94d71b2436386f90d36490c183830b247e04245138a6b14ba072453f925b890e146491992578a8e49263fd887e8fdb121c91984510fda21ea921c6c7191548fe17b923aa46f1c5c38452358a161c22917c50b08b148b636585c30e261b92913c43b09dd488e06c8168a437187c38652178d36456a90ac4590d46164a906c43508b1482e25b91e4a4130c1c18052078c1e1c22900c4030c8947fe1f880c1084947f61a78394a3f71c4c384437d8c2a19fa1b9c37300320df28fbc76d0e6e195a8fac34906e947ce3f38774a3e31c5438451ef85ee1b9a8f5c6c9229147a643f870ea3cf145c27c8546a3cb141c21a845aa3b7215c68450b18c0642c28ecc7eb1036160c346844ea3af147c26d45e38c02178a8eac43508bd47462e28592a37f1b4416f51b986d646de219845ca36b14642478546a3530dac23045e58eda1f742f2434b8d46164c024834b06e9469e219845aa34b1b4409682dea347144c27751a1a48e1b622f1c61f0bc5466638c8708a32b) (ReplayFast.packedGroup 6 0x237e17c88dea3d713fc92d5129896647aa763c0bd1d8d205e0578816a1fb1c5487e4e9180ce1bb4377806b22523a429d4c6ef237a069404951958c224652255c71509554e9e08092ec8eab09ac3aa424d8bd609349d38083002e006411480a907b54e9e04d809d04524e9601283daa74709bc05553a187fe11c477b48dda742236430888dca743186430989a6a73f12d42ae539d8c1649829cdc26504214e6622680f0a72f074c10753958d4e0b82101c1d1040529fe53f8307061628729c6c4fb27194e4e83c908d0bba40ea9c8d3912726181c6dd53939b8e4e4630086031b794e3e5d186091bf511b6245842d08d94e362818a46a717142c22d53898da21b3c1cb53878c0e4a442c285631b814e16310861f1af143461ae8ada9d3711e486849b5936a194a05dc0bb1d354e0e0ea81f2a70310d4277537f834e488a0bec4fd02f94df6354834d26f715dc0134a0f8d66283a9bcc3471cb94dde38d867aa6eb0d041e553738b424c5a9b8c5f107b51d6e0ed875aa6df039c2759180a67b0fec99e536d8e260bdc372536b853a185c15253698a1a18fe38c9342863f06a418f463d8c7a02a431f53678c421c3443d87b1100a4d96163868f0b3127ee2b092910c4227ea9b1c4fb085e113a9b0c7350db949be937854aa6bf13a40b5535d8a264d129adc32921171f1c83bd2471a1140e684590770bba40e29acd1e506e94d5e140830d065d1c9603481d10e494d560c2816a837f00d40df53538ad6164a9a8c7370f9a194c9a7c6f7064d4d3610e90ba8b2f18842cb534b8c424a8a9a4c6b70dad00a60e88028a40b09749025347843642ea9a2c8ab1a114d0e30b87089f4b13ec7d24a0f8dae283c42a53418ac6180c2c2533f8d661c2a99ec4e90a6d4cee25383748687143c1a152a7832a4a9a99cc5070e114cde30783daa66b13fc2a353338c2a164a3bbc3630eee1cfa998c60b0b114cbe27c9212a65b0d7c392532b8c321c22994c42d089d4c9e3bb836091d723ac34d814722b54c968b39323864e4c863e68880a63f091c14e530f8a121c220dfc0b3032e05d42688079037e4c3a98ec40910db21b43f2531b87ca0f2c1b087d58faa1f7a98cd11307294c5e2008394a62b16a48c25313813a026c323531186920f62987c0d102ea057a986d17f04154c2e026819924894c261ab86a88cfb13a4877420384ba080a33cc6790e0619f2983c1892445104625484110ab917b61fe85ed06ae0f6a982c15705fd4c0e106801d01554c0621992ff8da21aa2434c869078d4bf61ae92f18ac6160a976c2e922e547d60cf92668fdb13fc3f651f38ad647ca741c593009247d24d9c56d044217da4d8c4f90a2e134a4d2c36706de009a47ec4b923c923ee021808691ef01cc0388e82917f14cc0f682f30a6622fc47b80a3117e007c364839a91ef4ba438b88eb0dce23d626385cc91e7189c2cc48bf8a664ba445f81ed0b95230e80490130bba407245fc0a1003a082c29992e905e622fc47d88c325b626ca45fc53325d20bcc039806d00e223f447988bf1cee184c2fd88bd04a617e42af860704f2186c32989b50b0922fe45f80a301422304320861d211923ce47a853325d20bcc05180a100e601c4479903b20f21b6442b881b11ee19044d885dd211923de03980711cee184c2fd89a50abe181c2c248f381420074105853325d20bcc051807300e24b6c47b86411cee4bb430388f291ef028400e820b25b623dc84652ed91ee01cc03680711cee184c479825304f23ffe3299291136b1ff442248f780e601c430d861d1ffe23da47ec0a1003a082c17989b511fa231c96dc1fb20353ffe30985f893071b1c475c7170dc9237e38b84bf0dcd236e35584990a02436a451d03b1f5a08d48274533920a0bcc299871d11d6228c26286e725f6237c2ea80a30142027c36388db0c8e0c84313906c91470bcc38e81c30142027c038898325fa228c10e92da93070bcc38e84ab0146027c03792ed0996056c26286e725f614ec7ff92f1043a147c4c152f180e201bc7f652ed85e61c74976821d25e24bf686492fb8146028403980710d2e1b1c95b52f180e601bc4ca850509e61a6486452ed8142027c03892db864240ca475c8eb12c547ce2dd8592929313fc35792da8a6723ac4b18533229a25224c6c4af25851dd636386e48a67118c17980a30142027c3ba8533064241a428c851f13191dd6179807300de22a43ba84f30d4e23544a291630612254427f91f28eeb254446a82f30e2e118c97d86e7090a1dd28f9c6af23e64bc23bad163061213dc45489450d5e1dd43f392ed24b54bee051809f00e601bc34c853909e94bb618484f70d5e458c3ba87fb25d94bc6920925aa58f1a9c15e44ab89564b0a908c6b70916436a4d4c8570db123ae47581c912a125de866870c92e31f9c22749678c2a1c22475c8eb0376223a475c8eb1352140429e88d506121aac963860b0df61dcc3df885712e2430c247896512ee259c0ad8aa492ef01cc037843b242213d24b8c88711aa26a44b886ab0a020c24963860b0ede433437d87bf05521ae417f815b11524bc49198976a5e322a429e80a3013e01cc03884a70a6e4414386861b0bf94ade2fd85fd0c1e19124b8c6ab0a020c24963860b0df61efc154817312e222a496d92b705fd4b6e15492aa92e34aac4b852c78d5601cc03892db0552)) (q (ReplayFast.packedGroup 6 0x1e54857497792ee2102a2ec61f28b954be35e84310a3e49f4387552d80e602aaa2ac7130d960baca2a552b861a219c94447578d9212bc3ab5529808a05b2a93c2850ca5549625786e89c0b145c28c8e04aa47040c25f845a8bc3158c2f0510fa21e4bc2a89d513064d54862b486c30c3a547e0fd8598aa3b00942225445869a0ddaa21d4432889546e764839aa8531ab4a1453ffa7fe1622a8cc0eb090a1142a8bc48307fe14daa8ac09d0a71544e39b87c8aa23029c210550f887a437a212c0a7084954361428b5ca9af1824a6b550baa0e346aa6bc62129ad5426140827f159d541e179923aaa0b171ca7d550384fe194aa80c43d0d5153fe1759172a9fb1ffc26a54fb898e0be488154f98a324fba894c717090e124c8948d56a9ef0a1454d54f580860642a79c285154153c64d28592a9df187ca0454ed85e21ba2a75c2810ca5539e14094e6a9d309f499254e784fe2b42781c7731e0553961fd83daa3a318548e854e384e6082aa6ed46b29b953866c78605170d537e4298190a9bb362427c8d86a4bf15ac92f54db9b5218145c552cb885e4b2aa6ccdb30c0a2e329c7d38f0c0218145d254d784fe4a02a6ac27f0479534662684931821533e09990eaa99b13fc27d8e24a7cf33d424c8ccc984f309c24b8c06a75f0fec29c4d519aa24ebc9f394cc9aa353446a894cea9a713e46f154d19b9e37ac2488d429aa3122c24b8d50a99f35bc2448e0ea99b37642468d4ca99706e495781909d9f01bc767526d80d649b25f8c6d70d721adc5f854c98152027415054c789f2305aa62c2630451530e35b86b9186953061a483daa95752ac30286011729393672686050c022f5aa5fcdc90c0a2e5aa5ec50f020612f423054bb8c2a47ea991d3230e1952e62b8856b26314a069408d08a96f16d4a5ac401072552ce28c848f141d52c62639100a95f0d5c2c94e4d9c9a18245ea54aba956371aa56c501149d52ae3048b92807f00fc03f54a989f236a2a53c61b0ced529624784991aa9506e28b941aa9471b3c2bb86a8a943147c28b8e0ea93f339427c8ce2a93b13e44e4549b944213e451154998a3e3822a4bc3592515525686a86d6a927141c21a845923ca0d240238376a92318542b585b70b25523e36686a8a2db1dfc8b6548d94a614046db548b897a116aa44d3cd290f14fca42c3292642459aa41cdaf0a02292aa40cce50a02286aa3fc6cf26f951f628384350092011422f547b84fa4382a27c615289d51e63018d8aa793185c9e447358e6a1b62a3bd36b0cf151d630d82790cf544d689a86dca517180c94592f0a8e7182c3b9497186ba4bf44b88820a8e30d7469c546f89260d74227546d8c4e1aec385546b89f613fc6d154698e2617243755467892a3122a32c3fd0ce9518e2e484c70dd5518628c870aa8bf158435a90d6a8a3186ca285269a4d219faa2ed3232811516e216851908d1516636782e087a312cc1e852bb8d5e4aeaa2bc6d1025a120aa2ac5bd0dc94bbe368812d25dd514e35a86d8810f0104043545184f219e2984c3552611513e38985c30ce9513624584951c11510e30194428bbf15a431385dea897032c14e5449882e19d2a23c279080a19faa22cdbb0c162e4aa21c605171d5106a208a430a023622a20c4ff0a062922a1fc041010150f63018ce6a877180c6d754398c0636faa1bd0d50db950d63018a4aa5e74764979543382ae489aa18c3f107fa19ea71cc3f107b5384e71c84871c2550be1a783f907b550b62458a66a857122c70554298ac6180ca13d10f0b09509613a867aa847056c51c54218d7a147c909541fa4921512a0ec6890e1d204e4098546a837146470054198932124470550db8d6e436a1f0c021004608bc05483e0a7f7029405393faa82f09b4a0ac1a50639504e0628060a823181c97a540f80424602a06c43d004d502e39a86d6a8131afc3865407835a02aaa02c1570321500e2b486b5109e26a2a00d1451dfd4ffe3f38820a7fb0d5c1a48592a7f708bc01283e0a7f341dc43d53f7892a125c6b653f58c42433a9f9c0c9084d4fc61fe8642a6a716e49a953ef8d76188438553ed81960a926bdc61f0c4e35ea9f5c61f0c4e38f29f4c5170a3237329f3c48f093234fa9f2c42f13614f8e21f86a8a7c3145c9a24e439c86145c7185071a0e23d0a9efc6031a2d4f76301928e8bcf15a431385e6a7b714642a353358a32121c919924926694f661ae912ea7af16d42e08392a7ab4e146bf53d38b8216d29e8c61f219d4f3e24984871aa94f3670d90c2a797066c05553c9852e4dda9e3c77323b54f162b193baa787124c24a8a40a783124c24a8d76a77f1acc5fd53bd850a47da9ddc6b321ad4ee61378678906320c42f145e58d5a17929dbc48d1ba94ed61378676a767076c135822ea76307ec91c53af892612542438d58a6cf1aec0fd9366a75b187c18d53aba4a21c322f2c6030ac617929ccc26f0c85436e24790daa63b02dc98e4ca18d7e32829bac03527314dc61fe93708b2f1aec2cb531b86824c6a8fec0b923f929ae35e8a6a88db1adc236417d861605f2392c04f0e494bf630192fca54302cc03c529781964a5a8ebc2672541153e0d0854ea18310c48eb505589f24302777ceef20a9219638c88649d2f02cc74b481f8056207a975c50b25d54d7e1f29374a67b069c99e525b834e4d7a4d9c6131365) (q (ReplayFast.packedGroup 6 0x56be03995e2ab2f15b430a95972b373a0cad455978c2a0cb437687090cba32948ca556b820206b291dc1532475536e96284f127cb0fd429c535d89fe152a766c4ff19bd319619681bb10a6185463295e91c7e3b3404987090cde46b49ae9491225a0d1c86f535d988e4f941a58e3f072a008c8c0935d2aed4f960808190a35b025c050829c9d9b185476691aca64b03e40b28190a35b0f6c2b78e829d9b185433787090dde4882747d55f0e5d390e0b2956a9c7f02a48d64c65865a3192716c26304d217da6fcc56d0c2a18c4664d2950bed31962b686ed0c2a1c24337866517eb3a0c8ca4bbd84c6089a196c50f0a1a0cb40dd8ddb1aa2142427b87010e0a2ef46328cc92b2e5674a5f830d065254ac5fa87c50d5e1a1466287b71bfa087417e4cc9a9220124af64c659bb61854a6d91bb05c619ec30d831b17ea56725decddb1aa2121430a82791d1e311c89f80a924d214dc2db8e3f2bca4c94acb959d297e390ca958bf50c4e1abc6fc432d865a06ec28685090e0a2ef463294bf19de2bd45cb827d2bd63b340a98ec098cb1854a6d91bb19de2e5c171867b0c362fd6716932125112ef619681bb0a1a143c28482792bca4e9c5de8cc8865b1854382850d065a566c27b95ae865b14340dd850f0a121c1430a82791d1e44fc93485b70dba4e9c43093450f9a0cb436e885d0f26215c40093e518ca2fd4ade84d1042a57be0fd8d10ab37143428787050c2a15b4af294db03d25784acd55ed8c2a52442db856b0d9a0dd41a586a9003e56caaf5c4f72a9233baacdc67b0bee108404d8226a7cb339467193e519bd565e68488610f9a566c18d551181325442989d3132b2d4bde0248592a37718542db92f6988f02948dd4bbd9b6e2ef428b8c4698cb33bc5fa95bd0dba48e40fd885718ca2dac3db95c6abd339549394e8f81963a3a8d6c09d05391c9e8d68287046a1c9a950c0332541579e0ea822ca9b71854319943123294bd6355851729b632145c5830925e9579694a86150ada56a42fb86611d05578e1a48026ab5f1b7442f87fb2b5e578630d831aab5f19ec202854b1bc753646f18c869c6338c463a8497192d38c624a95ae9bc71aac97a83091719311e6598e311bc6252462355df819e0472aeec2750641576e3509506abb309b411755d78bba087a703c35507b1309e38792332942381a603cc270932301aa87d2ff2b56543aaeacf432096084c80b554f8132553aae9c61b0bed133e3db884f099e0bfa70bc6bd1c2d111622280dd057957460969179237e573e138820ca75f4ebc27955cd87fe0e520b0c161033a03a2429c04103da214aacdd5cb2512566aae5c307065156a62b686152b524652ae4c30715494bfe15692feab8f0c245524bf597e6145c5fa55c59d6e4c5c33c55c18a12110c0b295c12b87539427955c18a1255dc27783db02ca444aadfc16309dd2b8656e87ed15c1301e6008c07092a3042acbc67f2b2e19daadecad10a2e2b3a694d0df2b4234a2addc6cf2b2a1aa2adcd5a10d5134a607c82bc99ff34a467f55b7805a015aadac6af255956ce1a395a09a532ff468e8c6b129234a2ad8c615045a569c8ca55af893231baad6c2e101c61aa2ad5c6d127c556a62fd81d52b4f17ec31a8226ab4b03e401355a396f612545ba55a1855e0ac4013559f8d564bd2acac2b32b2956765c28bc709262e9aacdcb550c4e2d5aa01c6ab2805566621d9576977b2f1c28b8bbcab2f0fdc2105595856a009a82bc3f50841408e32386789ea3415c7a882132045564e139820cab2314c428484f302c614e420183f50cf14fa628c8e069b9f4fa46e7558f8a2655da664ccc9264b4d146118c91060e4c92ac6c3070e1e49441804cc9a68a33ba662ccc90c4e3312ac5c3072799562628c9344ab0f3d1c82782132035534628790bd004e03ec22d54578a1a46620d6c191035a460271fd457087a0e52716c711254638b428b8e3ea2f31b448bc53e78d4e0b729d5c30727560c026f4d4d11861376e6ed8cdd19fe124c68e4ddba7ce125c24a8cd29b9f373c28f8dda9adb37a470684891ad9561683484d11ff1560e06382a4ab03063c384557f8f6221ea8f8c50d23e1036e06d80dd0d51554e3599552aafb143cabdc15308b5501e0d08538837306e4a035579833e0c72abbc50909d955d68fd850907b155ce15481fb226155c61429324aadf145c6d6556d963a07ec71f556b888613baab4c2690549559e2038d30a7f34fe499f55658a1a41ea9e3c6ad251611249e35497a92e1182ab1c30d24255586666849119e1557e36685b4aabb1a6422c4e178d76385aaadc347072d55661fe952caaaf1b3c2da55558d5a5042a7ed4fd0edd554e35e86bf18795546990870ca2fb1b1c38a84c122f949f635e851f086249f4385554f813a14ea86ed0dd269555361ae8d3caa97143c22d5549861a51eaaa3d5071a2d55162478dd0a1b71aac86d55438a2e1afc8b38879242620043418418a6f71b3435485758aea4deaaa0d4a3004d54fe35c93dca47b00940f9446ba47a11aaa9ec69109a950dea1b8584aa77123c24a8b98a9d30c34a7450d58c064352428c4a3234d1c863908850aa731e8c3e25537887a15d4a475535887a499261cc4ff0a2e4b2c61c9166aa67492c20452d985021cd239cc7390db9435636b90d525b154c640d92d890470d7469947959046) (ReplayFast.packedGroup 6 0x4b3c684547fab2a51fab48c43b1c0d5a3e0fd960ead1b2a5c1428ba4ad172dac9a58b6ea6731bbc99c56898a2e4cfa235c42d0d7a48cc28c848708d55a1e28796368fab0d041e687d506c55a16020883ead074bf424b9494ad034b8c28584a1008e116275cc2a905f919be2b9866e800b001405b80590e8e1e2c1f48eb8acff036406e84eeacfb143c22f567b8c623bb2adec07104de56f29f3c69927cd3fce03480671fe51dde01783410eee02bc02c567984de08bab3bc3f3073159d635785030ee549fe93f8656ace709d4321567184261e2203bc02b00ed59be069811cacdb034c0af566b83c2089ab34c61320f5599e1fd9310accb07843ac56638daa174ab30c59f0d514de61d39378acbf00ac02b565d8c12181c5be54c187e25302b2cc0152cb1596e03480671f05466e12d919b23f959660118376acaf1e1c3a856558c32164ab29ca370a2e28d2135c1db04d6082ab28ce331bda1254724564f87f20d3c1cd564d82da592e15682e7008a0af29a8c62126960a1443e93511101587e308961e8597013402782caac930f9420555258d925492b23d5a12c8e009a9cfc50b082e1c649cf564781ea0af239cc42d09161ce2196c2e9055a0cb4ae85645821212f422e5643821e45cab20c6b50c4e1c2a1abc6a309de13cc1ab94e4a5834b04387563f8dde14248fd563d861e0ca2b1dc10f23c958e62b985b4ac6f42f422c5431a86218cc2fa56358fb221f2b19c3d709d958c630d93c8ac5f0b9c8b9562d83da25f2b15c4fd2c530c2c3b9519d81720f9c8ce5627809256baae8c2e92ba1582e245960b0db942961f583e707de42928f0c19b00de03248f05625833605a275cc0b91d7147060cf91c0ac4716a475541e38456089c0f185f4a4b7037c92d4761805a1d82b10c3370e114e662f89398ac3f15b42fb53818a0e4e02b0ec0b500b1586e3a18056ac334c84ae5530585524c12b0bc3c90be949660ad9258a917143c081948a81ab03540678450ac2b12f48f2561386d64742409c4ff092a204a93fd27f0db1584625e95fcac1f0aa4163560d8c2e1c6c14b8676ac17215c3f59328ac1302d41455607a696581643c960390364a42b00c27f0c124a02affc6b50db22154866934aabfb0dac90655fb850a494aafcc6152bef0dac8f955f583c208ba4fdc6bb13f547f612d91fc8cdf183c33755238a1e548a2f0c6030bc14bc630192f0a52f0ec494b47278a0a1c9a721c5091c854836283920ca1971b2c865472d809a1cb2756c3e51d5919ce06086729d13091c74455f3874200bc02b47898f121d0c02a800303fd4a9e03392a6abe300ec8b554738d5a51caaf6c54524921c3a14ac6ad0ee50a3e14a828f015557ae14290e0abcb0424ad555e3808e0dd2ae9c13105620af2adec0c9246156ae25c938a9c37386c36c559b84d24a72acbc5010a8d56466e486011b9555de28b9166aadf02940538642aad704bc1705563ab2a56aaab0c6990d3603a2a80c56f06d2164a992c5092649528666b862719b1503e0508026a7d31a9434b82dea7c718542b6959aa6fb06ac18e5325aaee13cc77481a701554bfe69684ff1a6537a61f88420980f301c6f4416183da0582932c19f227548ee3188637045d44b60cd91809dd752849f48e249c2f07ec6744d298da25402419c5191065214e0f88d28865b074c8bc4161865a058424288532922012470b81e9021e116c76790bc9c2f214ca488cc5809239425e8c2ad24c9214e5e88161065a06ec4298e17037a376cace830d02024e9c0c88de902ae4a243e287c30f6e433455294090c3632948ca8cc49c2f06f40b081bb1bb6342443087cd2b9638c267fc6351c5a19ea613c21d04791ca6ab0848b092e333a393c527244d058630a81610376214ca2b80931caa57a402987238e521c9c391416182c22f46196810f1d9e2f44345837103d234a40a994d097a31a2c22f8a0f8872437a345c3690d0b10dc22f46838c0a3232337c6310bed14b6345870e89ab024c384432f8c0a33aa0b0c52d03760cb442986152b2e0584a4885b7065d0d2e36693e2865f07c42b594bf1bc644b41a58e8306ea007c5cb956b0dde55dc28992ff065e0ab415b831920cd0cbe92f937d063233fc3588eeb2ac50586ac895970a5a0cb40dd88530c2a13542c9834b0d4a1a5c2b7857103e256f40b0932509e601bc0134161a4762f44677956b061a36dc07c8af50322058413e80df065e545c3e18e17219a309a26ac853037614b4acb8bd11bc652fc19686152bce503c26a86ef0e1219bc5078cef05760c340c881571922572ca9587c50d0a1edc17f44d59bc652fc677956b061a36dc07c8af5032209f40ab832f0f8a20043b9956f1b5a1a0c26a540fa4764e9ca07559183e2394297fc4c924764bfca07c2b7063233fc76a952a97a32d6c5d38bc716e22f545e886af09fe0c1c35d86270e1a21e4a5f8772a5eb086cae94de39b2613fc6db4c65a81e089a507d037209608d47d5452d820218546f1834b10a60cb4632959703e207a497a8ecf032214b4011912d29225712296c19b230257942899591141e14b430d82e30cf14bd630a8e830ade56f26f1c10110a60cb4af195971d9e06440cd81e903e24d1428995e500465704a6e92f51bc557968c090df088255daaf1c5b7194956f61ef83db264a444aacbc6150ada565c2db863117e9))))) (q (q (q (ReplayFast.packedGroup 6 0x3d940cc83e70002396478240018046046c1ca839d0736118c1078f652382033408e8e75223a0004b0d411b841e3d948e080cd07c60ffc1fc83f31ef63dd47bb819900d65cc473a83f31eee5cc41078f65009a0f8c1ff8f7b033247041fc8f7500d61f6c39e802308c611941cb8f7907520edc7b995f31e09002e00583ff1ef6083c7b283e303320fcc7bb9731019a47041fc8f7500d61cb2005c0150236002c7bb811f28263c1208fc4e71eda5cb4011811b072a16541c991c1023e4474b38973880175c2c78285210046046c1c9800b1ef611c47bc91c1023e1dc488e91ab074a1d0c3c682d11ed1002eb98802302360e542ca8393087e118c1078f6523820334731819907ce048c033800b1ece3da407285ac8237046c88e87432e163c142d38f6909ce3db4b8b8f770f1b5cb4af98f732c463df22d3d70b1e0a046c88e87430ee246ac1ce91c105a214862738f6c85a3084cb0e800303f9046e1ce820f1eca3dc408d808b012206640ca84e71ef63d9c7b6970b01ca039c78282d11ed2084c08f85212e31047e1078f65019a118c08f452189ce3db48e080232e52398c1cd85950b5608047bf878d0c9a1e2c8e442d184e20b4208dc20f1eca033408d44e7ae76006cb948eb085a70e74b8d42d180365ca4055820f1eca00847318199032a3dec7b384e701ca16b4106420f85a2083c7bf82751ee1083e168820f2e763db2107c5211ed2008407080e31cc63df47b782d3041e169cb30452185a2026c00a8eaf04263c142908f7c9d5f5cb41688eaf1ef60fbcb8397371e095cf672c8394ae6f026c72c8052ae0f5c1c02780df1ece019c8e092030e820b440548023024e01741ce83929d5f0b4407180e1004602a4757570785a202a406f8f6701c6038401181971ef63abe731847f1efa445c1cd42d19ee25ca419082d11edd16ce7b78eaf1ef916b62d685b30d5147068e082550042082c16791c19ed209647b68f7104aa4702b7fc54307ce1e7487784cb03be1492b79c4cb21dd077e0cc970683bb012c1f397312e6d076eba08e632dfe3dec0ee81df2e023de42a18f7f03b63dac12f806907d25cc401280172e860e54b11839d07723dcc782804b2de643bc21d917f09023d940cc9736ade70fa47ba973d0bba0d04b7957439efe3dac12f80692e6202741fc83851eea17f42ee873300c23c12399c54307d2012c1d28d6b1dba4e146b0840f0a461ccaba0c0250736593cb9183971eea3dfc1ff8f7b07c63df41da83b907563de47828f730a860d0441287e3164e0f340ea85dd1ed55cfe1d88e5cac3b084cb0e573dae623dd41f28408ae77099c7b8523184d248c2aebc25f2bad5ce6b928f68ae6f480cb9ac7412be55cce23b8f64ae6302dcb8651b3a3660172b97c5730be216d2b96c0b52e195cae2d4820cae53067c7b842cf9ede0b3c7b8572786623dc2b92c5a91ef95c8e200839aae4306a4098571f87ca0d041e64e5987723df22a7c4710a9d002e004800b1cb10b367bf80a901360fa41f783ed1eee3dec7ba838f071250bc2b9866f059a149c213571d9eca06547b386cd01520284731838f221a009c072971ba2323df28e4d1c90a715c667bb971787623df2b8ac4030c855c4e1988f6e80b302dc02c571184e23dc293ac25f043e49d4317570f875a5b82014c06900515c36782970b829e3dbab84c5a11ef95c1e7b2813b1edd5c161d59372ad4b10ccb5257039a2e125467b570188ea11bc35456ff88f211f48bf56fd96c22d9c24a8b70adf70f9c73a412b82560552b7cc6d1090556fe28495be90db02dc4369648adef01241bd525d815e4972b7ad6490bba5bce3f18b2707995bc605b83a5081e487402b56efa496102a937c30f24dd5bb636396398c6258e2b75d39b04d619ba26fc1a709be46f2b74c6bb2aa15b9e29b92c901555b963078e2d0c6a19dab71c30f060e28128c4c6cb2311276e186830f13b55b8601e8060accf3a0c1b944dd89ba599aa47c5031b1925ee219948e911f13dc44781011d9d25a603980711ce525964b2848b092a25ea4b2c965091e25a2b6fc42d091611428a1d0c3228642ea460c7192469223e4478503128922f646096bd1179254628584b5235125364a884f912995b7625a938a85cb01b403882e4adb70bdca9256d98dde5b5e2828708adab184c47b56d3a28a1362941c60925054b86036807125c1244e10e8912ada3028404f831c932b242410e8994a4df140493756cf8142027c2998316a56f028c050807300e24adab66c01f00260ddab65c43b09e95b2605180a10c861d2c32356c78c3e5802b62c61723f55b0e67a850114395256a4a92f0ad83140427f8a5aa937526c28084fd1a195afe3778caea95352a46d956bd80e201cc73b5551aaa2572ab5dc3110a021dcab5cc6070ca512a625485270ab95ade30392b8ad6b4ba429956b383921322b58c0cf03320472946c7a9051920ae303928c8e771cec41556af81825ab61f88422ad5702dcaf9510f8c06443ab54c6b91c355a9eacd8674a33702e48cd56a58906128c98b56a3aabe0e242e9520fa436483c9a056a18c265a7e2b985f6aa3f1b0ca8f569da7fa0f6a916c2eb24595a6e8d087b8ad330c1c870569788e21cbab4ac0db004d4dfe9bf84ec984f0c246134e4f802e393ab49c1ed053d416e1d0905aaac7558c013559b8806566a967c6b92d1e) (ReplayFast.packedGroup 6 0x57c18242d99d722a9410f82d902bd0f362df960c87370e6c6e7934487371edc64b82a90a121a6c34c950719ea0c1c17f815723464d12169c2d31b110cce10e82a906120bf2198c69b1b9e541c67a94e915f50b4e3db81db0d32083c24582cd28e613dc643946b059f571c0ab91a322810b361848c8685131a6ca838c60841f1b346cb4201aa0e33d48a98afa83ff1a6408781fdacfa077e1ac858883b71b3c60c411f861a51ca08ac69b2a0d024600a80f929bd0236a6694d31bd50176352869705b9016613a929e805309943da962f0539001631e864507fa17ea000cf7100020ccc7b740019ee2000404d97290639000e247849519e10006014800107fe077c7bd4001ae163c1404881151ed2084c01480011eca3dc4b9481951ece01bc0cc8f7b1cf63dfc08f8f770c9a499c7b5800504b25cb402c873d0e8a473c398876923fa0a2408c8f6f061a5aa417b8da08003001408f8f77011a024408a8f6904b25c2c782821300025ca409882bf00b21cf48e7876903fa08047b580030b2a01c4b278aab01563dd47b9826f03fe3dfa02cc005023e3ddcb858f05012204547b482132e5a016402e8f73073a01461a38392800b047c7bb970b1e0a024408a8f6904265cb4b948f7124ce3dac0028595240a473c39e805108ee342c7bc4051ae163c1404881151ed2084c08f8f772e523dc49338f6b000a165490291cf0e7a01647b9838900523d940ca81991ece3dec037847901560124b8e40059ee200a408f8f772e163c1404881151ed2084cb9680511eca06647bd84711ef20e9402e8f7d1d560012028c11f1eee023408a8f6901225cb4b858f0508ee11fc7bc8f7b074a150c02887e5081100a60148f6b2e52076c9338f7083b75c2c782804b01225cb408a8f6904b20fe47ba821307fe3dec95287a7023e3ddc2008f7f0c9a0a3419180291ed65ca489d8f708053047c7bb808d012204547b482592e163c14109972d00965ca40348029240616543a080591ee60d1c0ed9317072a3dfc054919b064621cc7b841dbae163c1404881151ed20e740284059805e0e8402c411fae2e0fcc7be8e63084639ac72d408d823e3ddc04681db1efe0fb47ba97171949047e08f8f7b1ee20fa41f28f7f1eea01cc73d41dbae5202347bf83ed1eea47b41f18f7124ce0b34b8b872e811b047c7bd8f71011a39ea08fcf712e520f9c1f783eb1eee3dfc7ba827523d90456b8881151eee5ca41f980ab003e3df42d483b11d6d04567be85a9023e16a4b948401260502467b68f7d01223da42d481148123083c7bb8f6d2e52102c04883e907ca3dfc7ba82692a5902467b78f6d1efa02447bf82f305a502467b6840b2e5202441678f7481233db40ed839b1ed609741078f772e625c2c782804b01220744b9d83cc8123102c1cd8f6b03a23dbc7b681db1efa5ca40488f7104ce0cc405582d3054a0a740398f7f0c9208c47ba85dd24e9102e1cd8f6b03a20974b858f051ede083c7bb97311eda076c02580a907c60ffc1fc84011ef63dd47bf83cd027606647b243cd8bba01a43ae92450f4a1e7c31795d70c9208c4150439b9ede3db4b9382a6841f3db494b8f7c83ff0e84436834100b2187439e87cf0799076e7be820f03fe076c153c263263d07761d285431d4e01620edd7311efa07fc1698f7f03b63da42ca81dd194a3dd41f6806b04c25c2c7828f6b03a217741538f73068e3aac1cb95cd015238fc7bd936b046217e4aeb87330f3e3de49859732854f17741f6802f07420d043ea96f50afe39820eec1db1ed23df40ff82d31efe09841d883ab1eee3dcc0ee82a685a71984ab442a7ae521f847b582a7059f01ccb9d80aa854f3ddc1f497312e163c147ba83410bba0f34b9a87de83bb0ffc1fc8f7b1eea01ac0ee420fa52e3dda0eec3ab1ee65c2c78281df03b907feb898f7083b7165408a4121a2fe083208fc1db2e550456167939a80a3084cb968848800b3dcc01783a5080a121410980510a4221b47ba8005078e3292002c7470e8a1cc439e91e3074a084c12c972d2e520fe4b278eab08c63dccb7f8f7b08fe3d947b88521051a0c8c002811510e2048208ac19507363d9a002c02f0e7a473c39f83a504260964b96804b04da09d47b58f7f00d21da41f487db000a0454392411b868e5c12073c0cb24610236000801d0026007c7be85a107624c62005c3fb09d20f62000d70b1e0a00042ca800b057e083c7b291c10046006c731811b1ed23dc47b7808d011606640ca8f7b1ece0ffc19980e501ce0a9c8eb8f6b1eda074410981ff239e1cf4169805c811b046c7b491c1011a00042ca970b1e0a3dc408f800b057e5ca4190411f84ce09b47b68f6b2e5a084c014411bae4a0002046d70d011a00047be85a90b423da47bf821307d23dc47b685b31eed023608d808d01220f8c0008595041e3d948e080cd004601741ce839308c6047488e87892e71046e000811b1eee0fa4b848f7e8237008c1f180cd0122083c7b2873d23c60474231971707250006011811b072a5c64011811b072a0e7400d9731023e3dec2738f05000202447b891d71eda3df41d58f732be61d1c3c5840b0a4319243268e7d1efd0e6e017886d0cfa3dd2000c02302360e6c10784e71e0a5cc42318f65019a0474000911d07d21d0c7bf95f31ee65c147be44e78046046cb9e411fae62008c08d8395041e)) (q (ReplayFast.packedGroup 6 0x5afa733c6111ccd3a66307967a932b0194b2d48ad88665a02143c6ed033e032437782752ab222b47be8efb00de3a648738f0109a2470c768806d0dfe56f41298287132a3af29d1c1cf0ced4e5627c9542a4231abc908537f856a56b29b2c60f2b4d4c9699b9574a6431b1c9eb4ead87c63ab298fc0152b814c0e081957ca5f30c1c17f4cff8c1e33fa965c56f29714b1627d92caa54b0acca514685868e1a1294fcd950a32368a94dc3f312ed353e6a785191ab54a5e2a19064a50f17d42fd8401274549de05e8ef2a48b01148b55237832a59ba03bc23500ed48c61a48376a40f0694933520584de17c411551dd8d324e528d4c34723b9080608482008cab12f48d444a5894a19528fec5192bd9472630b8eca9ef714647bd51c18d8a15848d2c1fb0b35468e28c9212885310a49a448138d6e204a8d0c5c11305466e21a948aa2ff041c1b6845ca2c31abc8b051498d7a494c990870e896f12dc22d50ed86ca1162868c4fd02b653f2828c4b52bf9411e1ac91f29fff3de4a044faf8d8e45227bfc6210ac2547a7bec3f700b1394e1548e52908b21149174f7ba2ce3de6990963c9eef1704a584bc98dde10d4a3e8cb685b31c6c16c4baf8c1253525ccd03d1f5e08d48284b7f85d2591c59bc10522e523ce2b488f28a5f4c941ea80ab0a5e56fa3cfc27f0f3d2a7e35686af1a8927fe2fd85f504de19124fdd6a70cfd25de2ac82e2908b533c2ae412185be0b841388120900b1c4c7b746578dbe1c2232ac433234e1164023834706ed1946156950e8b2f195432b89770b2e121c422865116ee171c5d646518ca221148a6880513f62df42dc935116fd27ee2e385c126a22f22422c2f7108a15fc242864925861c5c14f884b29fe54a42d9484b86324112422c607090e2ddc2e08baf0c423ffa328c65115261704550480596ba17044258b6a8b2f25dc32b865516ea171c2e08b9f1742158430386210ca62114402859692ef2e5c24a8b868caf195c32a8977092a2e5a427c2a9109d25de24289770d8e17048a58b5d050a2a4a4bbc487090a25dc5bb8baf0b8e2eb454c828516c60bbc59b81fb13f525de8a6897729e62daa4bbc84b050a194654985c7153e181c3109603108621e4328854327dd212e8a6864916ba171c5b496052d15195e32a864916ea5a345b086570b8e17045cf8ba1229a2e64b0294f88caf195c5d38ba10d6a1b6442a87ad10ba1f64a9d8a97065a2cd40fd884b0c364d92425cba1152e0afc0fd939705e627fa32bc65516ea2e9c1c4953a8cab192429e839d09261264246959d173245345b0968d092614f424c839d2b3a12345cc914d16c2101c32a8ba10b722e7c303865710961f344bb4f75aa5245ca4bbd2531695195635d862112ee19527b9c03306c2595c03c4f718abe1a1c97c85f68233046436e4f6f89664b0a7b6c05d0b693dae24793489ed316bc7394f67855a1aa27b2c3c3083d3cc638d87888cb7199432d87089e0b5be409792869d6345dc43c87b7100254f417f49d79d62276418389d69d630c341848a02834f0c441858b5a82d305a40b781a709d93a067408aee9d5f3b241c94ea7821603e42ba4e7f808e39fa740d0d115cd03ce22680f29cfb0fc41ec4e6b8762396a731c0d10ec139861f592769cb30114020819081bb0374a06473bad1e1ceca8f4e098c2648da6f5c2ad1b9f2f44aa04d0b8c2e4ce262ad37f25892af618590ed02f92aae06c816a946b03640b749b58886110486f48758e321e22439d5a101261aa2438d5671b5521b62fd884987fa4c423efc49525711e9e79890490742411a3d2c021002a07ca3cfc6090c4226d49ce479786164ae23c6c60f21de59ea3c4c6ed240d1dc626386cb0dd11da638d8617052e19fa3a2c6351d011cce15682e92349176e344850322c112b609684ad0b66081c1c782e90bb61b6e022803b02a9176e01380f525d916ce15682e922f1169ea8986528acf0ab4173833d18aa0b72290c30f060e2832273c503146911e603983fb2535102e7028e2287371a6435382de8663564c2fb42d9852e0cf2144c6170845080625391a683b70dac22e86a323a1045e30d961e822b045434d86990a1e043cabd82bc81df1d8c077411583b61b3434d8699022e0454144850905b20cc464b840b0736459c44087cd03da08045ce439b85521ac434c851308ca13bc16481570f5e1edcae3839a88171b7442b87b7059e0e6e0f68b9c8663076c08a848b0dba215486691670a260a24284869909de055c08a848b0dba21843e6869b0d9a076c08b82d9066207b45a8950718c2454c55e43318916433c30d86dd10ae1edc21686ab0d621a6c1548aa5109e0c14183821b0bb6587ca8542d98a12379465a944d0dba450442b85130f6e13bc0ab8aa5060e551a144c115022e1b341448de51c3e5134169c51f22810a260f6811503b60b641448bb70a3e3282144c6cd03b60b6416985a5022a51ac35586972c160d642c985ff10ea4844184828885b304540ed86cd09160b4e1988b9c841f147c8bb411990c21f34ae541158d9a045c7048b07022a07b45d541158d9a045468186b1061a1b6c8d087c6822f1ac44d481db02e61aac36686b10f6e1fac169839b190e0aa4107848b085a1b749689141219e213c42a8119022e147c2b185670f5a0b1c13082d90df25b7cb05835f01da1d7c3cb81af043e) (q (ReplayFast.packedGroup 6 0x3bec19a927704a53bee1368efa9deb01240f982d91dea06cc171965781520c8277ad2771de924160e491510d4e2414643869b11be3244084845f0a0e13dc22e84a7090a320c6428515085148ee6368407191d24168a8869b11be24146484ef5852e185c3b493c904a648ec2e74905a42a454415889050092009c1b28c6d190e0bcc084921522e64544158890500923bd4013834903da0d6424c8bdd0d72322436b8857103620ac9458587191e32342b08e9919153bd6024890522a20ac490a8ef5004e0da46444ef5a42a012477a49f1965a0c444f85623a2fe591c1b29210a42b0abc8a846e38e5e465225dc5c706d612ec37187030e0a4852b0ec50f08c144ce34b8699097644cab0dc4bd03b5580e9678b3aaa7754ec5d5848b173900e601c806094e329c428f8a66a79701bc9e555fd83660a3aafac4c92be7354484255d787f25a4439755c7807a0eb4ae0c0c300c155f66a785171a65434eabe940c9f1301940358f8889cb13941fd8e069feb01a40338ff4955701bc86991b31555569e0ad952eaafb050cad3957c97af09f41428bd6a4971ab43578df280f70f94204924b00f556fe25a95bd8a161182ad9d0bd08bd558e6949562ab4f053c0e9803b057a0ab410580a12ad155f69769396aad30e0cad0550b8d9e49e29f6d46108b949e61569278a59b01cc1aa8b7ea3671bbc8d95211a17a59128d9c6a9218b110c220802697a3421c326904a86ab0d545e850499486294c522938d242140d62458495160d3ff6187883a96572cac553828115b13f2eb5083da881f0fa4326840e9f534fb405495689dd306842ae4ee78ada542c4ff4dffa18a391470e84871bfd087e0e8825d043d3b6e309857b044617da426d1b302391c9652885011b691c8623292368a53069477243dd8132029c213433f8586071402c4095812a0e5465285f90e0e3ba2127c497092a2dea0cec43b090502ee6c9850314a502562bc83d70bf900a61ea8028809f0c445a540298a0a14a427840119f9600a4ad38ee71ffa03448b982bd110e075c15880112092464494a87b51f5240d480a803102ea07440278095049e3d0405d833f004e0124837819d026211dc3b0907c817703440338720812b02bc05d4011857a569c8b9888700523b9c7fe8fcb20ca3b6c0f5918d2b42405419f8095002202d405dc1391e8102560148fcb00623ea4966943e8023013c11880d100ce21347d4824b206a074439280110e7e02541ee80ed01763d02426c0d102ea213276dc2bd2b4e419434d86a71f9600a47738ffd01a23b6cabe96651f5240d40188175016208d442655a78052569cad6c0bd287d569e7e58fa900623f7406780292b4e08c415e82b12c4a3ff40ba95ad209202c442655a7ab4e4124ad6d1c320c9569ead381d50eb24192ad3cfa91f9600a481a95a702ea3ff4b1280e50579569e11a80b11f9600c47ee80cf109955f60148041259a01faabdc0ed0ec61d3403c5575a2e60c62014c24f00514b3604d809922e60c8483240bb82e602ea127c0c3115e41fa014cf41049e3f2c01682bd22e605cc4438029030a04f47d4907d2af6442439f91b101e641bc759c0492b65093e7e58f41005a45cc0b98fdd019e06ec07680950e8655d480a83dd20ca3acc8244029a2e6221c7e58ffd01a2019c016804b057a0ac40eb817301da1d7cabe80ad015e02d47d490490082093c0149295004e405481a833f259955f67e5802d02e63ff406880ed012a1d0c8b98887057a015cabe957b874655ec024906eaafb04f483e557b874656cc8375575a31a4192901c06904ae480aab4c0cb084d53f630c85c529fa079c4d255679b7e182c5cb55598cc2587aaa3c6ad0c0e58a2752cea52ae54b5655292d52ae5443e356910e85ff1edc40082ff0d2210628a2d14520a95356a6a8856a2db13f46ad417da2da05f2aa1c4951f490fde1fb8426a81b030c0295193a3265032aa0c40724dd3ac628b8eb0aa7b0ff41ec52f9900e1fdc3df887f25f1509618e8267284953f6a7e8592aa5b180c9df551f8d4a1a8c09780e8aa27181c644550f843619baa85c63b1dd953f60f7910aa9e3079ca784eb182b613f475854f38092164442d4e5f815e397a091c3ed024553ae219922ea9ab1fac7d254d38a0220ea97cc52d25f1533e6438501140d533686692a2a9731a9409054b1a0ca4114326906c905b10ec4164a23ad86140c27f8a22a947320424a8c86a8ff363c3008d90a8df1a9415a94f0a7bf2bbc3038af29a374f7c68d482d89da10ec9138ee710593bee34d86a10d4e57d2070c0e12e4105a60b484f28fe303940b744698862147c23442d39df612e425384bf090a0b4c3f8848523d3145c8a047f19b42145421886bd08d21fc48f442d39b6e365c24282d29df7129c25e83930e5e0ffc25c946f1df6368aa37c4a7097a1cbc1c983ff097e51bc77d8485094e1b7442a90cd24663652a37cefb1b5951ae2038da2a8c303dc0838026a8630494a3f54138c1253aa7bec0c91ef923ce35d88f2a81b13fca3753d78d7a5182613c605184d4e663079430a63f008498f529b875e4a6a25bc50b096d45fe25e917e9f5f1c5c7d74d0b8e36342a3b8c2f10ee138263768e08a2d3092c8b4454f87fe153a8dcc5bd2dd91c8e8e58722a21302bcb2f50e787fa4e62780c4a323713bee28391089da3060c51a4ebd8dda) (ReplayFast.packedGroup 6 0x34b404681770216133c49b86b3090a2a7c245844b127a27d49fb87f11aad27d630389f50f7e599437d49f5892a2a940ab89f50a064efa4fad68f0e4e28da49ec485180e300c3f8c5050fe1112e242810b011a35d49e0844b1aa6141443c85271dba20b490d83d71ae524de2428c6f1c62122c2828c710fe3149c76e834f1059133e36e8857089634b469d86072cca567a225cd4514725a34b3a41778376042c0bb8c012d5233320bbc177089606f49fb444b82ee133c08596a70632181c2254581a0ee1ee2225c3731dd6040422584491f99133e0de8c0682ef31b4046810b02ee1b7442a90cd10ae1edc2848bff154a459c0ab851309de1a9ca83417798da042c0bb8c0f279a336a0bbc6dd27a24fd442b885510c21edc3d687cd0d66332c5ff8eb9064e583c14282811029042e08587f118d9042e0858c7f1aee35340bb85d306e655348394177860e0bcc66e410b811a31b4183810b037606f46ed410b8612142436e88570f6e05dc26789371802352c5ba82a927ea4f4486791411a8e042c6a444cf97fe34ec8a08513219e186c37b86dd10ae1be48ec8855219a1edc18483070a124fd49e88ccb28e2133c1548b731a6e34ccb509233043634bca198304899f1bbc83d861316e505de36e88570f6e142449e8d7518122df415493f527a2433c8a08d711ae6042e30d85132d423b6c721821b2bda0c1403e810b280902362c0808d18fe29041859092811b05dc2c084e7011a2a7c26789f5180a31cc63b8d4b1a82394c5184c778d66125463b81c927ed31de27386070ede48a45528c770392356a63bc4e72426056c0e4965298e7139c54f8d5d154a1efcb4686fa980b02342c081772132133a4facc7718fa181c9df44cf89ce2a7c60286b913ea0aa495c86dd10ae1edc5528d5d0c0e352c2678d6293eb31dcb5b8c7c82ef1604046817713ea0c2c51893c3039228da4fac1c91c6105de2c081770fe30c2c51741778b0227d435c86d710ae1fac0468c6f140a31cc7d280eb02ee0bcc15e87f10ba640024facbdb061627d22c0c1bb0119133e8a086d710ae1fac9b184fb099e16049df4c05953e303c6048c05282142660e48c069abb508c6ae408d811a59bc849966f2ce1139e27397071461424e54f8d4d1aee360c6088c7f1aca29042738e538c0e394a046c3192132424c54f81bd1bb659c46bb8d8315ca023430395eaace359c468450938ba606f484950998632174c84e815320d5424eb5c970b06e6107c665909321320c1c91d8822ae1b0a041934c05980213ec602567190ae2a7cb4687732ce234b2b85cc6f060e3332b3dcd6528423562b2ed67b2cba35d2b47d68f14615c26608935b17d95c1e28184fd1a815c1631c863b015507860f0822ca5bf1ab496f51199d924462b7cc50117f51f0617496f88bc320643e085e0adff13f469856f9821245cab7ad66f2d4d5bb651785011a655b8e22f96c3887210dc0f590f2acdf5b8cb378c56ad7f286462b962b19a143e604d90f8ad1b5a3469a512d802e089a342c50f23ca116c2308439086e44b43428376ad7331dc1838cd4ad4f35dc66a96a918115a463538eaead1f29042458a328f2b4e7413e8794ad1b181c69d568193b628641888b5cacf7182c3038b82ace313ec698566f860e0c2c50c56658a0628bab30c50309fe28dab2fc6b7085a4ae436b88570fd6213c2c09328acb70ab475753c1a782359ab19c60b0c062e02273c4fb09cd54668b7951929fd5476010951c85470c245fd40bf9c5a02fc15156239a9a55346bb55eda18a58cc01355a58436045aaabc10923c954c6307867aa893042cad24f458e32512279fc2072aad3c6e0a3962e9e270cd483343c38786406a784cf131e363c2479e8f3f037e3d12a7ac0eb2c5d4b9e30985f6a58f0a14b5c529f8a0a21d28eac50723a94a1e3e69152a42b1c644b351c382ae57228abc4cb07b1454630987089deb1ae439a4429891e10a2775c6b917f53896187935a9c4321843e6963c90e3140c4384bab821e4b1cb3e4a678d8e1b9a482c719082e19ea47ec50b0ab9237e301953090e3122c99447f5821223f2342c04729e911a6184830b13dd05be8ab8ef522a20ac4353921502120bcc0b7845f0092009c3458ed282df0bcc08482c3097a05bc8b99151094e470c90a91570eb2121435395ab120a1a6c46f86a50e0e1c1427b8507038a06cc19080a904ea10842fb867b2956554c94384690d0a450471288712bd91a16775840b27a23882234c4691dd6147c28b92b906122eaa234d14122ce21ec43f87f50ff611a48f38e0e82df0b0c253810922a21a9cad5890505620bcc90a86852c4e117cb3e850702de141c298850720d23fe494f851f0a2e056c53346858586129c08491510d4e56ac15882f305a61a140dd850702de14c48318ff920d2134494f5287aaa6308c36e8c1710be1fec42a87f323ce11a461a51579dea0b0c25e91510d36237c158921502120bcc0f581ed004e1a141a7850f250e0b642e99156a50f1c1c35291c3038a06cca1f92871df64b9a8abc2f320d53bd6161801f05a50b0e8a886a702120bcc8b9845d0586025c443970f02a90b0e08491510d4e1174024845b05e6455c15895ab0d36237c8b992152c46589c01383691dea0b0a93bc0491da50b0e38380490d4a07cc2e992770bea3a242fd833f058609b49125277a0d6)))) (q (q (ReplayFast.packedGroup 6 0xaf25eccbd9061a0c1c5964bd997b20c24597549993ee140460c548999be140c50d54858df25222a39caed0a022712a38c503149533ee67d8b60a8a3430c43087cd219e51441934cfb98b60ccc67d543398b20ccc675542d82125852a11cc130a0627daa08cae70a062712692cd250c0a2daaa02c0bd04a54fde2858200a7eb07a485e4a0f8a1e043c3458a0f08b54fa663b91e4a7872dcc3028d38811b1b540464b7dac662df43028d72a783294427e8daaa7730304a1f532f89fa305a5b4c31116d14cb627e8da4a49b12649e64be996820c245f44b83a49a35fc3028b82a49b18043048b80a487140c528521186220c3c54851f985e6591a561d3790ce9273e58d8ac3139e0bfc58951db86160c244de51d9860e0c345a9516d843a450a8aac71b22aa0cf21c7c38f2b4145560d982929aeb16346ba511b81ae4fa284cc20705b9424e2b58347296d41de3048b909a8335046d850359b2213fc6da4edda17a3b727e6c02316fd3e960f481f124213df630c94f09edb029404c82a08197099406582a09d77026c75d4af7a06a2bda1fbd24307ed3b76a3095aa9d6313f46d34e8f892a122c6cb4331a56a0cc2729c22904c64ee2681c36b297905363199310829305340a48868992f0bb418a812982520b6a649cc93091e325a67ac6cf0c6e08242da40038006340c2458cf49c63036c0aa4deba9b21254a704a59a85a29626c1cdb10dea236c5264d7588a61aa26b1d43f04a5357607a90de9ab707a45bf4d57ac1a1da47be82d88ae315c4a304d53813a029c0e64d4d861a0c3c4f34d4596d20c246314d4189fe363269fc6031b8127d625e91e513ea4832683c36529a1300e68c848f1a0d275e4eb8c03168b0c2c1888b449a63009400c81f299b7526470f4cd5a7020fec63b4cd3ac9a333609982da83c7078c2fc4c7da94a35aa63bc4350a0e05a406c84f298eb0a6c33f4c7389fe2bb2638c0992a2931be30786310ce91176b6e845d08be128c2838530981f1bbc21a86a88e47073c3914c098826106c0554afbaa8a379257bcaf7091e2bea603c30d16a13016a9482bc98070c3c4eb48ad86ee1172250c8ad09420ddca754c0185ce590a409c51910252de628786a72b2a0db488d4b77838e01625bac0eb25d928fe13e9252947313f4ad349f586ca518249ec50309f629ca133c6cf04ce09a47b6493781f656ca48bc4ff1b1524568628dea908b0c5405547f1904e4bb23d0d40928ea0c9a3cec30f2ce91e6e21e937a8f2f59843cb8a308d0b5bfc51744e7acca34b217fc30b2aee145c0ad82ff10f107fe0468d3c81ab144c04a408d8d0a05bc04640958866142c97184a1108902365ff868501aa023404a81ff1a59119e1858eb0812b28bc63680950a0634b204ac6ab23b658a43f8809482b31bbc282907a812b0c2c3db8aa502b634c2046cbff0d721a1406a808d0c921b7442b88550f6e43343d68a2f18da0aa4650830b219e4b441638aa51d720564273809508ce1e5eb3085011a85119e0e883ef03321ae4355879706b6180c10f92750f36158473c884f08ce047204ac7b706163ae410d8aa50c3635146b38d5d2cea48cc2eb8d531ae619bc04a44e78dba215c3db830b1d722a940ad8157055221543d686b9058e328486783ef25a20664289853d122a139c28292270e5e13c2273c30b0d721aac2738d410f2e0d6cb2f8603043e14943ce87a0922b0c2c6a28d5d2cea1fc637785050bfe41ea342c0d52cde4d6c66544cfa49a48da06ac1bb01a9133620293c886b70c24a39410b87ae17d206ac0d5037a042c9ad8cd32b124564667410b837a042c06a830719a6043cac48685094e333a085c0d5037a31d4ac4915918e103565ff86b918da06f408580d506b6376c6698ca10dae5624289851710ae333c66887b70a124c14913435b86b6350cac48d3f268a144c28b917b1a82055c284922686b74f340ffc4951a65035615486b90dee1be4b858307122e24546ed8cd319421b5c96895890a26145c28e885710aa333c66887b70fd61eb4284922701aa0b1c0ab830503a204743b591d906b64cb2085cd452d7233549e093cc811b02340858d771b06304463f86ad0c0e07fc520830b03fa3594266876f0a021fd46b744cda19a48a48b38513099a2a920ffc08d02de07fa225c517265d07fe0858cdd011a31fc0ff8d771b06181c3568c11089652148bd8513099b055c9c0444b9aca4564b3d84f9037a35ba0ffc30702de3372085c08d02de042a0fec15b09fa4b4a085cbff03fa042c04681ff2d4e112cb548cda88970424303848523ca112c9a293bf0a7e45b4b29444b8a1611841ac86b9105507fe5ff86b903fa31b4085808d0dae215c3db8aa502ae5bd48a08513270207fc51f815b1ac507fe3558607279a5afa0fec08d02de112c046810b18da07f408781ff0d721b5c42b87b7154a055c9e68cdb2282181c289959f27021334668444b811a042c0b7970883fb05bcb53410b811a042c0b7966e82ef09ac747410b811a042c37b810f02ee31b4183830903fa07fe242868483fb07f40b78cda83fb043c9fa86dd219e45049e8885710aa186c40d90cd03fe112c267843503f9133e5bc8d5f099e3582225d5770a3e112c5bd8d691ad6133eb50857304d647e2225c50f22aa35546678b770dda59a20bbc16f2d71042e0468bdb060e05bc5f6408d9a7a) (ReplayFast.packedGroup 6 0x280e0838d83292216dc9bc945092e3214c0a98a0e926f387c27e8a7c90e321c4b8986b90db22154866927729062feca1d92331b3121c635c810721aa052408386b921aa3664ac5850f25ca042435c86d910aa4334b718359251648cc65a4637ad4e3baa2cdcd89091e3612167c2cf093212446cb42cf9a5e123c699420b9b5e123c6cc4149991245b45c741078d7224dc083814904160b3c36c885703da2dbc2cd8637168a59d231bccfd16c25b1c566459b94562eac4e0456989f62882167c4b90a1604249c5868b0872247c86f420b8d72333c083814914461ca436b88570f6e185438c89370ad252442db8ac306b207a40f686370416424c34c8cfb059e31745b142cf8fd64d8c3db932910e213dc4ec8a03059e28822b4c6b90e521b5c42e87d910ae25c40f6856916c618142cd45698d721b5c42a87f310ba1f642b4850319e24ae423689e899e311b46924a2383da288a667c1490c2a041c25c8a2782124e2c34f88c09447185438c84170b8a2194934913e92e327044798a2691bf29fc5fd4107820e24dc35c897111bd15a667c8569159925c6a408971180642ca4b8c1ed2ba1237e35c8107216a237c36b8857103625c46678d0525fa33c24b8c93711be288c35c8107216a1b5c42a87f312e242cc3018d1b28b633da46fc6b9020e24dc08492f12e26237a978d49b23aa0d6494596be91bf50f48594107829224dc08388de980707b44eb48df94461ae40f695d111bd041e0a489370d7250b40f6810729362dbc46fc9d717f5052635c81488853146421448b391be215a0a4c6d910ae206c9a08ce6820f171430a84bd06d6586cafc9613020e54040a480f7272e4214885901b180607ec4594c5d8666317249bc1bd126d3186adf81e52cf525c6394897119cd2f8e6308b66926f24dc672497199be25c46654937926e000c35c86d710aa2f8c67049a9adbe338249bc6b9126e42d497889a8926f5c74b9081030a1e1a2c35c86d5126e4ae4a4f88a929a124deae895a3123e24daae1c4352b864e02978d4bd06b2206c9789726ae3b5c9450786b902065c94b0e8359292a5c9cb8e8d16ae4f340c6735725897a3394b8ec6d52e420584b8e5721a4ee339ab8ec6b90dae217c3fd86f9199633b4203854aa4ef1ae486a463f8dde141431f4ba3a2a62e8a8d2c85324ed2eaeb6389d890a72eac972836910a523ce0fd88f28ad315a48d256bb8b8a058249bc50f02c253f41b581e703de24dab5bd47919320c1c77556838426411293bc10f24ee2eaa5b7c6050c022dbab29c407171957463028b5eab471804676559d860e0c345a4555d96be500e1848c589b071ae4b7696531b0511b621686b908d94fd63028b32a50b4a14acf830716994cbe187830d13bd166e50f96b688db15a4a01859b058211b2992d32f13ed4c7e187830d13a9492e30296baa43f1a0c5ab4267aaba291a132c26504cd44ce18392d4881f02e42074077815e01da79fd2e527e9283e9728a0e93eb22a44fa45778aee3cfa7c4c5c72265316e011931e90db019c7c442d78d56492a070c2d701c11cee43685f68d031b0c39d45db8d02176a3efc4ff0fbd077605b81dc8a5f10ec29740f3806a03ca62ac43b18a90b4612c82d0973b0ab4ae8424f849e567252cd21f2649093ead1824f09322e7252aca59092a123c52a404f98b60c2c0274c5b94120c244ef49eb93d60c441848a1296970c2c4ea49eb96ae0c2c4f549718df25a0c3448970965f2cbc5b0830918b52cbe1868307169527ce4f98311165d287e5b18311143d319eb8d8b6d0612319ab8dc30d060e2d5ab8ccb6106222872b8bc30d061e2772514d71716da0c445145717861a0c3c4f55713ae2231641858a1aad231a64b485711861e0c1c503570d8c2e230266acc7707b6029c9118cd4ae175374acf544583d65112b53d6a7248542ce95c8eeb21655c26b3d92eaae0f0d746095433a8a250cc5af56f583be2eaa617ccfd185e37ec5d2916d1939297e6f3850114bd5a3e9e8968eadbb13e42808a7293f327e428184fb13f927e661284fd13f15afe51285011a2d5ae643c921aad6f33c4b3a8a1ead4f4eb4aa2568f99d65c345c9568d949e13f46d454ada95a36cab3dc36d06ca518485e96dcace3483427b894d2cd31164230843728c1476e8ed89bf06222a3a530ca61061e33f25dfca7d06222efab32d66514220c445a9566586120c2c4f35661973e0c4452d4a15acc2285418489ecacc30c2c1888b58acbf339c1878a4a90a3143c4284c7398e62b9a9fac10f2cfa07c49fa56538c4e433ab21c9b7216226aa868c4310a3e4342b0ad32d149541269c6904909fa361aaa6d54d1389557627c8a48aa9b13f4575548fa91e2932aa2ca4f0a06363a824c6f92091490e9218d9083fb0c2c0fe55298d6e1ae461b55158a1e043cb71836d03ca43b685e90eca8370ebc2da93792ab943b625e845b097a43b4a304cdba836336a6eac495091e3752a38c6171ac531d620d8c74a3b3125464c4d45a3b23512a26d4711b152beea268afaa9e318146e052118d4a0abc1588c4b934a4742428c10f10a1245e48b8dae96d335345b48a24937b48444e0830d137927a662589e9061a289a625c30f06222daa615cc4b092a30aa294c43b285e13b20d2c529034a53ae91182bc98c30c2463054d1a63e437aa52cc1909fe304aa24d4492b42)) (q (ReplayFast.packedGroup 6 0x15a6a218eea83bf133c0838a7f144e1ae42b486d910ae206ca218b2f09ee077c53e85031425077e08484b903be1182597c107099e29fc566ca291dd529fe0de8a278ad2133c0838a2714525aa2513c6b90ad21b6443087cd099e041c51392891795289e2678107144e15a253ec6b90db221843e68ba31601289eb8d86b92886289c5fd8a619b1e13fc6d94a27a8865c6c35c86d910ae206cb7a8eeb2952288e21a930294271ae408386d910c21f34ae58a1293a301c403692d6899f15a408384cf149e1ae44474971892a4d72267c1bd12e2456423181070ad21ae436c885710aa1eb43db82311b66363c24a8c8d0552572485d960f25a2133c10f49718d721b6442a90cd020e1fce6d992331b3915a60838cea8a5312549e6446d8a0615a20edcee529d5052618d85d71d71041e083814908da076c0de87f329561ae44e88bfa88db052408393f703b61ae40de852908da1b6443087cd12e2275c511938d15ce454c5c34a238c2a1ae436c88610f9a215486687191dd61814a0483270c36189c13c8b910b6e19da4b8c6b90db2215c40d94432e2e3bac9a0961488db041c0a481db037a27449fb948912e1076e0f686b90db2215486681070292076c9c8846d0fe63baca778c688fe74fdcb5341db8d72076c36c88610f9a052431f81bd14464e34b8887f29447041c0a481bd0e32185c9fb947914fe3bac27b870913c30c6404941db83da27440ed89e108da52224f0d43d1dd514a628285270a512746b89846d837a05220edc14927ee041a0a4c1070292076c23689d713a237aca208eea93a3274424c94d91dd613dc10049d18212080427b8eeb28863c049e14971aba23baa236c1db0292041c35c915908da1b6442b87b713a225c45c649d18d721b6442b87b7092a2e1c4b8d34d294511b60a4810722b211b21ddcb2f092a082e5f18307180d076e0a4810704160eec0ed897128823bac30189d103da36ba4e8c49503da51e24b8c6b90db221843e681ed040213dc3f9c9e11dd5076e1dd820b020e052435c948108da121408481ed236e0d640ed8d1b17f5076e88781da8777082c0a481070d720eec18787f31492125453f43bb87761ae453f87f3890a04248db835903da4a2cb2f41db890a12645fd95a319ce247c66594fd01ee076a105c107029245644b889d103da1ae436c885710361fcc511820b1b5d288e9a08de48fe712543f949d183da25c41838c87029212544b886f90d72041c8ac93dd2d6d25c60a4810722b207b4a9f970288db337c1ddc49519c9052608386b908da430c43087cd12e205244eb83bb28824ae4302963d13b90eee861885f0ff61ae42538109040246dc383870509ee274495c94d92956502c2a58591288d05264b8846d218621843e6810722b20524ace83bb08da25c453e49e1ac7a50d24e8d0c310c21f3493b963d149525c60f6897108d91fcea3c8d89290a3baa3efc307191111b635c87df2ba211b4a4089d7257111b63ef95d1020e1ae48ac87f308da337a3f9d55d0fbf07b4b90463799d24b3c62c45d999be4d8c671446d8fbe3392167cd452571082e30193c6820f11b408385d904160b3c0de89d10c6e1814a70848b171118de083846d0bb20b3c0de820b13a2276c36a86371dd61c6427b87f293b70c3c186932f091627824e8c485021247944a889db13a218149e184911711276e187830d13b612444f049d19dd61a142488871948a13f46ca42cf8bb211b435c81070db2215c3db82cf2a764d3432ace8f19250b3e10585d908da121435c8109141e300c16781e906d6586cb3894ab17f5082e2ec846d090a1ae408386d910ae510c1058655037a21c45a8953f289921c63ce8a608cab0424438850b292d082ea2186b9251e082a2ecc1ed08da1ae40838655272217644e88a230c6e0c3c5138a6189162912513c6b90db2215486694ef14c1288e947887093a306f42ec465588da121408386d50c2e176431f81bd144e19544aac6f52091195635c86d910ae19542458a450f3a237e3018d988cab1ae4a3c88de8bb311b435c93dd041511b60838955168a11b42ec86550a061ae436c88610f9a288c9e8915313a1288e9e889ec8cab2d142ec865527a230ba2ecc46d159a25542ec86550e3213dc37a86d50fe74124377896688db2d144aa810708da52ac5b1446d959a2d144aa85d90caa041c51186b90db221543f9885d0fb2215c3f58b5116c618149e18b89225e11b41ac949117212d8e35c971717f52d46a70932f17f525560de85d8911f388436c45d98caa041c35c8acd111e51040f689d70bb22fea447cacd0caa1ae408386d910c21f345a28b510bb20eee775970b18e6316c4aa86b90db2215c3db86d5111e05842e2831903e250cc885909d077647422ecc6b90db2215c355860529c22e245a4842d228617644274b51968a041c37b86f9250a0c3418386b90db22154866923316a12d160f68acc829349dc0a44acd820e25c693b958b1911255662190348cab041c32a86b90212142c25c846106b24a2cad58439086e21c40f6850b08c2437c2c896cf213921c608495ab0d4e1a7c34c850b097211843fa81bd2c2a25544388c61288921c6a218d4d17f5195608386b910e225c460181ed0caa2fec53ec6051407562c5a446558d721b644388971180604240f688610f9a13dc32a8a032d1e1c924a6c8a91299) (q (ReplayFast.packedGroup 6 0x28f607083230daa28f25e8c2c3175607b42e98b6c97570bcc8818faf03da1732161c2c32d650de691e83788587121407082c297470c2c8684b7b85e6153a519c9eb2b3d0e3615c80f515c109de3da918d067904c62d28eae81c3503417980e10daa2e8c09881ab839257ca098cba316f607c40f481ed05e6038436a85d1036607140e48a33026206ac2d085a905e6579c29982772c8e0e3405541ab81c21b546a880070b1e5884397851103da069429981ab136a13d2098ca331746038436a81c91aa2001c0e281b316f617440f881e903da0bcc15080a12c8e008c098815505722b82519cba301c21b540e48d51000e2dec0f885d103d258bc36780f514652e8e07086d52d652dee17980e10daa598c0e495f496db07242648d51165f0bcc84240e186460382580d62f0266542a570c5a515bf3b248898eae94670ab4b2d8ec9222528c68c68ed30a66006433380592641260e7c983a11f21216e016802b000118765708ade8bbb3cbc7b185dd1eb1165e85590430bba429a2a7d07f1e8e0e8483943f7a8c20af20a2c7ab0fd103860e482f301c235442648dcb028a35646b7861f0a32421c841956f080614e20a2cdcb0992354430f908707ee42b483e40e185e603848a58faf0d361ac431e82bd028605149f590871dc23d246b686010a9e1e5c6b48a372c0e5ae46b3877303da0c445bd454f8746556c83a414585e61c5c070914b0d360af40758faf0c7a440c2a786010c3a1e5c9c290871dc217340f68597028a09e4329884324961dcc5198a6b146105160a28aa322562e6230ec4071756124c2468dd30c3a107c840454f85e6452c34d82bd02863ebc881854f1a9635ec89490868a9f0bcc2a78b450b2217322a7c493091a375a205d0871e86412c80b8fab04c202d49468e5e81c33c6c38b82f31602260c5d180e10366051c19e82bd02a2071494a81db0d4e1a8420f840b04d24fc4b8a8e9d09ea0944288833a881716e4397854f09ea40e4205885b165e34ca42dc04910b503865808ba3028e0382597c61f1e9241d41d0908081c3199cb3981ab05e606944c185b9057a1a9c35280e11df646340d98151038a2db419a9321064200443978ef70032095427a90391da608c42058b2f009a06645e887a72af92f463268ff5203a3d24109919c8817383428f840a97470bcc4c18717174606cc0a3833d057a4a540ed86a7083e00442d0872f0a9e13d481c8e05080e2f425d1c2f3034a06ac333967317462d8c3538efb0e5e13d481c8bd18a2e353a5d1c1470cce59cc0d582f3034a0af43538efb036607145b680110e5e101c27a8e0520712c061798ba30e2e0bcc37285cd038a07b4580833d054202a41cc4b018732199e0549224835706acb2b8666947b33ac5808a3c8c8309a43204b01960237240b7914d03922f447208e19090e37ea5e8d4fb0b8e0bcc7bb8bd11c76581c71a4bd185e605bca7d85c71eee45345e88def090e38425e8cbd1090e581c70a4bd1ac0e37d2580cb011b912c6e36291a296030bcca7d84c71eee171c0e482f30e2e1b9c34d82bd22de45340b78b0105e6419a580c68b272e405c58080eb0c7a2d4458d8451085a3854b038e1096371fac408833517a2050c2a595d516352c066168b0103f637d251ecceb147a37240b7914d03922f2e5e58d551a92121c6b54bcb97964f3c2448e0a97974edc6f34bab883e41f251ecdc9058728f425f82c2947b0bcc51e88eb91d6440a5d1c69b16c7051c15e4a3da29a0bcc51e8faf229618f434d9087057a17342c8814327aa2d16b3b9070947b4534262868b168a2d8c6b58a3d1aaa35fc54f8d730c0e1af463d830b23452dbe21689e522c12db6b2b842696c72d14262868b229a0bcc0a3841f0022371c2038e0b1bce38d4303835d27fe4f625a8ce411c321fb46fd4b458b723c6c5a28d7f181a35e49b38ae2968b131417981471eca00446e384071b65160e357876d0fa60d742c1868d25752cbe7f08fdd0c9a3f5a566d03320c641ac2ee85a320d92a06285922f0e32105c9cf8ee91d3529fe4ee84fd171529f664284fd140d297e67184fd1435296e4e484fb138d287650e84fd19e524f649e8ddd09fa296a4c8c8a9113e13f44c84a27886a570c1a484f2942713f452445db939613f458645698dea177ca3683c92b1d077e2ed92b8820f077c0838c1e83bf15a45098107037a508c2b481bd020e077c2678a7c83bf07b40ef41dd87ce0772509c1df0ad2041c0de8a5f03da1fd49fa9325277d077e083856903be284ca1181bd0ad1284e3fa81bd264927ce1838be48ad3041c5098a2709ee5294a4c89f3129a040c2b44a27944e284c08381ed14fb4fd49df4a27944e284a52fc1ed099d289e08381ed17b1284e08381df294a52648ac8103182a1adc4f991e523aa12141ac9495183527cea638c18899f4c7c4f941df899e041c0ef93be899f041c5f7830717b908dea338c2883bf180c60d4107846e077c08381bd2a8a1fd4b4641df820e077ca5684ce8d17297c27f85031501133e267810703be28a435c8e1b03be041c2678b6d065e2b320efc10703be040411b84f71d9e2984a5485698d16534211bc4cf020e319c2b486b90db221843e688570f6e3bac90f90bb064e08dc5c94569899e041c63386b916da0cbc5fd41df899e041c5138a7f1452077c54385690a0613f46f787f51c51) (ReplayFast.packedGroup 6 0x1ed4352822f0b6a100413480c703660a8405596d50c8508be17982bd000e174c0f881ed257e0e3a0edc01100aa001c0ed856b008a0ae40f481ed257e0d2a0edc16f00aa174c0ff837300aa107c5bd41bfa99234c41ca401180aa107c17981bf03b617449cb958700222b6a0edc2f3037e0af40b78055000e076c0f681f10a660e3a0edc41f0ba60dcc4e141bf82de015417981bf0ba24e5cac381db03da14cc02a816f037e0bcc08285d1272e561c0ed82b901ea107c003910b15b65c0459741db883e0dcc0ff8e81158a42820dfc16f00aa107c179800701ea041415c81bf0a6607b42e981ff028e2cba0dfc57526f60d2c87181d30ba6561c559846f165d0046562801080ab001c8a6871b000e015414b81bf0da20cd42b341bf80aa0a5c17980070a6606fc0b781db07220e2c11782bd05623acc86f85cf138508be0a3810501ea578c88981e90b9e2a8c0ff41db80aa0bcc14b853322aa0cd402a41bf80aa0a6c17980072a2219ac210905707e205bc28881db2d95015638d82f3000e0cf40b780552c5e592c15685b3025a1b441898ebf16da4b8419694912c99015638d82f302de0cf40cf83210cce09d4171867b0c2a0dcc179871b067a0714003866705c6067c19082750cf618540ff860f04da51c4042827104aa06940b7864908c60c8c1468055027a08bc238942f04b21d4c2058983214a06fc9538fea837f3f045d88fd31faa06fc7e7422f8e0e08bc1928baa845f183ca17405581c2055423f942f03be08bc42d8054845f1e9c7888f5b1ebe3d647a98f1d037e3c520efc1df045d0a36171871b0cf618540e29471010a183c38386490646051c099942f18aa0c940ff942f01c226542ee875320e21cc414645dd8f4e57542ee861c8f4f2b84127425990b61e9c12c805497633fa41d08fe697573c240084b6d8da20b840e980dd262a3b242d695c48e6303840ef82131e820e7c79e428d83be0964146873116da0e8c1d2906e96db3d041cf8f191eaa0f9c98540e181c22db41d183a520b12db679b839f1e6903860708f388cd719ac20f4b51a12a0e848474b458b3a5c02597ce5115452b86570839f1e563cd411a8f0c95c71bb42b9834a83a3074493a479b8c1e19fa1a5c34b0f36009a570cf371e1e08d4796497b8dda15cc4bd4aa395462b841d1839f1eb92b867ab83a521412b760d0922a958b2bb42038af29567023457240078376001a551d0a321520e847b0400782de001a0bbc6311d3205dc3374a938126472c8c7943e94cf0c449df4a3d883e153a205c40b205928ce4e7908c9463461c958833c939f35ec9ea43f7ab420fda4e1c54f03fd1f869c9893e8bfb1c5c533440b9e4e0e8481443d38a6217f20efc1df1e460e8c81241df874a0e7c7904007a81a001a0d5c66f2c3e173a003c1ab03be102c07a810505e6001c30781c503660b0c1e98745003a5af40f943d3867201c49c185af17e9077e00381ab13860bcc38d860f038a07240d996b303be011407a83d3067a1f842e796bd0b161d142fb939924cd1f86307863114623a621e9c2f30c1e0a5c330833900e207549c187e12c8e0f4c8ca49c383920bcc38d860f038a06cc4e781470dce1a5c97d89c2946337a49bb49cf8c1e58bc8ad96b50d4a270e3a285f50bee37a494a937691d74e0c19c4005800a17da3d4c72f0b4246523cbd707183517f6abe9082871b09bc11341ab83560a3c5b643398bee17e403985ae851f0bd447541ab85e606acb5985d303e207a400385d10dda06cc1c681de835706ac00382f50e2e0cf40cf828f05de1b9c34c869b0d2e1b1c333832121ee2b14136858f0bed0a3e38b81ab05ea0cf400386ed051e5af40f481ed0b16163c3ac96210bee17ec1fe833e851f06ac00385cd0ae61c5c17a833d038a051cb178667146247d43098d628357001c0639295051e06ac2e9428f83da0a3a0d5c0c7067206cc0d581471f5e2eac2e6828f9d3a587a0d5d15b0d4a06ac74e872f0bf906ae30981ed1d1217dc2e680730c720a3a070d05b20b9001ea0680e1000e06ac205c2f3057a1a6c9b68a3283570bcc00381c5028e06cc77181aa85874ba46ab4007a81a001a117c7a91e49001e16182f3039213240d9800703bf45cc5a84007808a038416189cf05e607242648d51000e1c6c19e81c5045e28f41bc8aa32baa03ac8ed840b0f2e2b8c54989c315ba2b9430281de88170bcc19190712baa192432f840a947b0ae407a804503da079457085ce845f074c13895cf045e16dca3881f2939f0b0c17989cf146745cc0e484c903662d424e7c2c305e6072419a81471aa2419a3d4d027074240aa1bcc59106f118764e78ab2858703842e185bd058612148a5869b22b601143d481f3004a0e5a161c0e10b860724179871b058645bc8a582770d36456c07580450f520de47898a332baa1872519c2f30b7a2d123d4c5bd03920714735929927911a2e30b829723ea358a161c0e10b8616f417982c3028e3b4c00c839680ab02d4109828d0f520152161c2f301c20a5c16c81c5028e456c77d947081c350340e480e10d160b0c5e58b2e8d170b0c51e8bd105e6174c2e8868b036628cc5a8d5d302a928ce1618a3d0ba617440f881e901c22f2c003838c8d1703845e58007055a497c21589eb2c5e03ac3458b51176237f49c78a32976311448b087e70c12393442f93491761)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x284a25dcf8909752aae3538aaa9e13197c9f14f01aabe506a0bec30b02f93bae76781b89dd3477cb354ee78df2521a772ce812bd93b8e0548ee69dc312548c94ed38d7a47f275fc0d92c490ace159946e9d3b1bdc63386071d72323a74dd0ef0be91a1e3438bfa9b0b105c6c24a81a41a2a02617c81b185e35045c8835b191530be9ce8c2e9d1337b45774e8180de01cc27844a9882e14142544e5f8dde22a421a95ba825f04bc09046018c02122ca3f407b816601ea726c60916bd392e30d96169c8352b45279629191931f6a0c8c7c865f0cbc5af4e218866129c9f6414d8ada18442fd814d2c3d180671086011b391ece05487b29c6b1a8c34e94b89c4351fc2458d9e99ab4fa48f2920d069233520d6c50f002a04340d64205840a001270ccc210c122cca70ac609171906d60da81c70e89384e09386d297572eac9924e11ae0a042a705c709037a1c7a702c7192db137f671f867a9adb16cc3998d6d2af12706b3a89c0945328a49d6880e9bf7125c9b14df5ad7a14cc0834df38c162cca6f6c60b152937ae0b7944c9bd32d241888a069bcf1a0c5a44de5977a55626ebd629148937460e494409b47183c31885bf1e892b1610d935b158936162df8c6e9b074b3c5994d7f84ea4efa6bdd61f232a089c05493109a0b34145a44d7584fa40c2212c099084933e667c8bc897af1e944c1cd4b035a01044c1473b84461cea595cbd716552b5e548860515ad35b60508205020935a688591b29acf184c02a4d598e0a0d5a432c09701420a9417247858c2a1714432421f8f0a087a6abc4a7236d33de18794d297af2f5c6958bd719ed08f6186823d1aab54e48a9410581ea04140134d4dac9e35326a7c609047f09fc11f45e18bc24d026a6d7230bf132e665c8c9f090e32a26a5ce5929bd350e2848165012134960f281eb056e46ca68dc4ff170d34163048c8e99f730a49678dec99f3214c5078f3f056e35d25a5c30722f51ad6acf86b517f527c64f88309169533de13f8b7099e307ec65642918c0e339a136c61701360a441368d62999f294c27e8dac996b2e9c5da8487178d1ea63d485d2992716ec3d4433f85e60cfa625cc4b186131ee7098df298ef086c8a14c4b989630f2634d555191d319e3038c2098c3181c64743f783d607941fb4c5d98124f2262dd42b1bcd31560f48c2c94b7296c27e850315f1312e2438c4c985f2ccc9678b48980f301c5794af795ee2c745858487160530b68858c4a950736dc6c984871b4129be1b5964494c72a0c531848714dd30ae85e95aa91d71e944754be397c62e5a49bd6dd126d301e3048a9496db06b45b694ca942f285c516830b18d52af604d8426904713f455e445f9046588a1bbc6a30af20ddc22f4a17861e0c1c50b4bf58bee17e42bc83d897c718246e54bd1871e01525d8c36928c12eae53e90bb14bd14ee3a285f68253553c29d8e7b0251287ea0a937d09dd27be01383d71ed1042e19c80710b5e042c01349398c1627721a6c0fd0222009c1a689ee88cf119ca3047318daa1cc449c848b143d1a1e343856693ff100c4ff49df93be140c27e8b9a96f7134c85b842f1ba11ad635a86b918552db6021898293bf277c27d89e296a309e4a534ac597de3ae462c4ab38c162e3251ed4391b91244e3058b5e8d8b1b144898b70946736043138d7c92271b144894a1dab9655443e2861b0f6e4d1cb0f497ba91e1884921488d92f62232234d2992cee19d20f1cca503c60094234429b8af60a6a4f7c1112c6d0a6e2d7829b00e20ce24edcec92226546a4e1d0c509dd260e0d68083013246024bdc309061a31aa446cb5b060e2dc2320c6ef261d17a6320888d1c950a6e31e85af0bde17a4050829a88d315e42344941ab3a557249dc5f1045924e64ed830d12270c3c4f749019b16182c5c3437f869e0dfc4ff488d8c0e372a411c823111a37ca236c46d143923568b188d4911b0d746df482386ba364a3f0c91311c51ed68568d3c8f4f12fc22d87538e0a1b9a398d32f2e311c8e27784f50e0e38e4a3283da8d8b0c441868a2c8cd7181c86e46418c0e36fa30ed0bd2e1117762808da28b572d447a645678d5a509a0f1c395262e329405481e288d3183c9b285f482d3008c28383d702d1119e1eb8c76881736d424a8d90871725944ba89a3090e2622192c22700090ae65da8bc716861b148fe42a1a56e558a14dc5790672444c322428da75e13ba119c233201509d613a86090c0e2e3a13acdbd0c162e52003d40d000d09660f281eb2891001e0dd8006845f1afc90741db9046350a0dfc35d1b11001e0e482f30326001a0d3c7230125015647b8ae2802311a40d38a16800f001c8a6800700220cb400382f300aa107c008962f2c9606fc15686d11d9216cc07a81d30b5a009c21d846f03b616a459741db92822404446893b08ce24e20dfc2ad0da23b24219930101fa443492292cb263201c403996cd0ba625ec2d685ab28b211dc55187e08023001c8a6801100aa0bcc0ed85d12736096415e88bf252a329475981bf03da39dca64864104ea174451e41bf85e622fc15e8007037e07ac11795a084eb2b6c9c98d7925b6303212cc01103b601542e8816f083e0bcc00380450572329407a8259257e53240df910b2e0243c459791951465096600381e52632007c117c38b2bf9076e008805505e6001c36681db057a) (ReplayFast.packedGroup 6 0x67e0558171033e0e6a471d6531729231e08489508fc346b403888c71266238c3f08d7492db25fc4b689af13221ce23f0c7e11371264644f8503132225b271ac071272626e22b7d173008a07a42b786509bfb44ec92a8252965316e43724b2596062c9455395b51651346eb3b8399253237f23cbcd1b22e51a7634b8e348adf1a8c34e856f025d1b4628b8796825f1b44aca812f004d3c76a028d629e37436ca59848f0c9644d21b6c6d106d939367268cec92771bb430895648ae318542e296132c3654042b8415d82ba17bc49d95b09e231e8c1224edd8c12188476e4f038b8e1dc2772c6091dbb4af4a814ea78a32151492493ee9d3b188489b4e8f83a60cc273ec5930092558a725c91b0b7e33d25d5c1d31755390638d964d1e5a28c2703c0071bf70e241964ded8c260f5c39285da9bd3183c3a28674879b145c1e6815b25f13756367866f0eaa58e269fcea703ca46ca68dc6cb0e265154373813714a1341e1778cc1898e001a528c2ad14a249e2634c5190d7a484a633cf750b653176303954094271c4c2e486e486db0ad4ab5410d821a0db4b3e46c18d5a181c36045838c0e160a360c6c10c42146478147b59a362e322eec7b51b95166e747859a84cf099c50985dc98b71cbc74c49158dde24522cbc5310b2d1cee30994bd2336522c1b686a30e7642f20d6c6ed22a101f603e81ac979b1bb430983551dd92eaeac992b10cf52b160e380aa94cf1bb41aa8e9894a3461c17049ff8e8a31724fbd5d927660b724fac6ef13e926c6b5085fb0c72381a4acc35d19bd0dde30b83770f12197476d85f5246256ca48dc0a907252406b038d4090571a9cab147a19a0e5a1a3b4c57302ed1c964ff85f48c5b375462d45db8a12390c77245d98376042a2ccc3b50b69159e660830917990dfe1c1837e88cf06d433d440b8c16159a1e6c15b25890bf6b448e4b13610a2e1ac8586842b176c280949c82171e8408581070c2615fc2ec86b31a12215c42a87b7219a085486b868f1ee2086cb8982fd299e1a1a10acd0910ae1edc08581070f420c6c30d86f7042a2b14b5042158c0e1bdc684885d0f26042c3d0831b268a0fbc118828b0a3a4d6c565891b123a2fbc67481fb0c5a0854b048216851715fc08585d918325aa4672410b8516042c37b857f0bb21ab43598d0921ae215c2b18e4085171ab40858d0910ae1e8437b86f9000e517c79796d503d6079417983832c8d042e2bf87a103ca1764085868709ee284ca20894d14ce3cc43598bab0c261c9486b882b06b2119c2ee89f682170c8c3d082310afe176437a86030c0e042c57893910d66256c4ac8db3183e1da436c8d3f10ba217c0fd85610f261f643fd8599042a085c30d862b0c5a02d49e4828b080a14742a4410b8afe001c3d085d91a12215c3db810b079a15cc6338a5102de181c00383cd1b6a5b540f581e5081624041eb91f894a317fc2fd821b1d3924063038a510dea36ac17f8c68821705bc2bf93970c0e1e840f581e50daa176448082f30216370c2e592db18cd24062bf87a103d607942ec93df05e6042a3d0c57f0bb21e846f4890113ae3cdc343949929023424a428861250e2e326f4c57f2886299c790868694cf4f14a56490182de15fc53385d9120251043438de906120c2c4ee4d85800e18c42df866f0e36183c617d2950ced24060038ab304ea240438d85bf092a31bc17983af2109299e0b78a6697574efca2f8f1094cf17643d08d09185e215a3d0c9c528e62a546f68a668217184c16c8f3125d2067c2889647038a008c3a2810a8f2f1464532446788ce47523b4c2970c2e079400385bf0ed258349dc967904a50f3631883cc8bb307240838f390c2617643598d090f42215c42a88610f6e43343e68d850f2e435c7b8821b175536163038a512c7a33b23d0cf3903ca07ac0e481070bb2219486285050c26342442b831b268a1edc30d8513021613bc01181572e263c7476e8f1b18ce2a9463045d99e72072408386ed0e324d0c27b85d90f2f5c4c9df45d98dee041c3768613118218fc38c8d0910ae215443087eb219a1f3418d861b0f2e176420b8d850f4219ec6748acb04f24ec22ecc8610f9a215486688570fd61acc37b81070dda184c46087190daa17645a887a10b9e3a641a78e7c8bb3332c7928cdf06ba17623cbc6f70e322fbc60b879717fe105c8ba479798261e5c6fd4f399e7209d40e489d70d0e1acc79e87f514be29fc96c93c09e7b522478792d924853ce60e481071e72275c9df84f710e93ce60e48f3793ae244c79ad6a91be527de6848855219a157c36a89f7148e0c6c8b38f710c36147c13596a314893cbe526962919153c863598f2121ae0c442b18b92950312d454041cba4c2533440c4059a5d24f2416c863303960162796c5bf05853cae6738e2514953c9e63b866e986f30dcac48c4896a317fc37b885510c243343e6870d16a20c9a792ccdf092e332a791d4d50db927d621a92a513e93c8635993dd149d3c763768a1b140e271468488610f9a494c51f828513ba184c8cc8a5090cf1aac4334f1b9a124efc4309489282213f428187cd1b0e32049298a3f050a3c3c31f924297bb572c5ee4f198212355a78ad63d13893c4e3038db49e2336c42808a4c9e1f2e1c28189dc9e1b15fc51e4169886a05a2513c507144d3b8e3088ee289531c642544a1389f2)) (q (ReplayFast.packedGroup 6 0x462a23ed6192465072e23e861b03960c6c6be41cb88fa186c0e5831b1aed072e23e863d0c3634bc35e856103964fe4a5990d70a3e58cc3018d610c7e35aa0e5c1cb1b0111f62e7847d05d2423223ecd2f0d7a28cc36c8857103611f46b893411af111f669786bd14661b6442b881b139e189c6b9939d170256249a28d6b0a3e18fc6b041cb8c4e180c0e543df8d8e0df62de936c854f1c4c33b425785d615cc37686cf22e63b6c5e680452d29077614281058c3e211ca7740df8a1a21d2058c6a722b5017e5dd827d162901360398615054e4ff402683df07b2399c054809d014e0ff40a68de90cf2091c38d829c809b18549fe82a7020a19e41fe85ed07b618c4747805f009a18549fe82a7020a19e42f683fd07b618c4039933300920df43898705136a21cc277847d0da5017e30a807327fa356a026c61527fa01340398d5a809b1074153810506fa1c14389804d02c219e430a93fd07fa0f6c31886ef0bda4ccc27580e50da63a0c99e84a71059013615381050cf218549fe83fd07b618c41be87130dde17b499984eb01ca1b4c231841d267a4dc42ea870500e619241ce90df019a390cb3f816701be1d1405681ed010e017c2588f5104ae07740268f4f20423edc41e9040809b013405841dd9fb23ccc777884c81633c2c7c08199109901360268fc31e2e3f8c01881dc809b01340cc811d109a39e47a58f2907ce02c212bcfb520a63f9484a903f2136019412b81992df5137642d8056820b18549fe92950dde0414271865b2c3e0f6c384871b03da38fa16ac5192291041616a810488e7295453142d58c2a4ff4351856d29ca35643914105854e11cc332861527fa0ff41ed8c6f26723a0c377865b09c24ccc024807309ba0084439921105aa0414ab042d581ae0af416a82f71c25137603990de88e718549fe9333252a0a9c039867508e6587c382871b015202741fd8a2709de3a0c2218f7d053911ce1ed856d1991107615386150e3219d41fe85ed2666381498842e38c2a3812153c0730c2a0fc4239856d1cce0a9c988834905c6105c38c841d2cce5b949c091ed02ce437a171c2e30c2a11cc1d38e6685c70fc417140e58d524434072962688e738e4a6094ae854f399c0248073069215b43d084dd27ca1394153847310e5137638c96e5217d0a9e1f88e67262218542b682a72cce479473386150ada0a9cb3386ed09ba198c73380730ada18542fb81d517610a9e3d0856d00e6185420b841b18121d1429d96e513661c6c15381cc8f43399c26e86ed0f42198e33189668f4302942b686150bee07b4949465dac920d0489c445d8f36408a086d053203e084c7a640fb886a04343d080270bb60ea407d845c82ef05dc9d383768cb3143c8f2954b2c3a10e45b643bb8cba19621bbc5d9020d05de0bb8a670d9e15cc4b4837716f2303c3c6437786ee0eea14cc29927950eee2b986cf0dda3d9a1bbc43318b505de2b983770cde18c4287817704d63c0494a867886ef15fc2b98e990b7e0eec4b48153021e143c8d281eb06ed0eeea4990ee83731c640dc87892bcd06e638395e7082e1c64038929508cd05760dc821b02ba4e0c15385bf0b9206f4af388690a1251f472c8f3102ae4e9c1dd8d451052394c5aa43bb93061acc4b883bb156620a4b4d830295671acc347882921ae0aa46f94971930625c4414868f055237cca1b498396aa32424b8c6dd10ae20a43db830490d3579c307815d03720a9c9c18045002a07541139295130609bc38283b10cf51b6e2098de8854f0754113929504de19e494d8e8d0e2605749c18705008a00544c1947d1cb2055c0ea82270e321c6c05481b904360a9c289940708fe0e2436d82e910522d5472983bb19422f62414c97110d10a9e0ae9383007601240dc8e8d0e0a011400a898328fa39640ab929503aa089c1378679080a1c6438d87132bce1d643aa801904360a9c9d3882915662d52729c58106012d5616b8de32ace223437d87bf06012ace5598b53860e4d6a559cf51159520a63aa886910520e244b8cc59156625c448b945f1a812ace37b8f35191125c64b88b5328be2d524b8c2d72a5520a6b2788292e5d21a616b8c6b1bc6559ca958b5a90531ac408a86550dae217c3fd897119010a9e74c959910d105760ae81b900e207542e295e71cce2694ad48d4321c905760dc85c503aa4a540ae8678837307543ac82a702c22acc28481bd2bce06e415381d52706012401d82270736396437685cf1d324e9c27581ff1052418479d83a120c920a615b882895670a9caf3816103721e342e741b983721c647464635956636ba319d3171d6e19d20dcc1d51e72394c0dc863504c619e20dcc1d51e72394c746871b00e244fc33c863303713ce617180a925253a360ea8227252a579c31a860f0ced0a9e7468f39000e1c4c0ea82a7044e579c31a95309d1b3ce40de81d51d1a089a79cc09b25253cde2d785f49dc739dc77192929e5f185c14b825327724f22792c4ff0a32121c92b93d685fb215c42a8801219a0bf2790c6c90dd13bf62d09298816302c49014205a56a08141984d7587ca209267ec7cf26bd2d86a8e910c854b029415249b993720a1413f8b6093732e9413e8cfc854b0264152425184a20a7a4d7c9ed050a276211ec27d047926460548efc92ff4a7c1ed49518d5a1abc57e49339c5a560a1cdc09b1d19) (q (ReplayFast.packedGroup 6 0x150c298901883af1cbc8094131ad560d04993873e818f02ccb778078818704f47e8409787d20f9c80e959b203100ae015809d0132026c77c80c71f1e403404b81310e9a026404d809d1df23e3c06188171e3d04c604c809b013a3be47c780c30ad23c7a05ed5332541025e11882352012075c113407b9da2132c274935f2025010e1d5901a805701ec0989011012e0274015809b253a40340618f1f017a405c02180c9202a442492e873d0e8e08c411a87cf0f16402441c822b203a17542f8971f202504c604b809d0056026c94e900d01863c7c021925d046208d4804804906ad02f6015809d1d46406c23883b5026244f2015c0c9202a027475190190056150c80b901b076a02f40988398817b0ed423a846f223100ae80c80bd1f1e030c06383210056404a190c0c31e3e031c8068321019240541f38043015a10243f19219087a205a1bdc1331fa10c8680e837b0641168e26593108ad3010c42645358e7a44221bdc0c9202a010c20787e50e82030c1bd4357a706164480d407b817a3e3a015cf1f0056403406490150086026c03d8231046a14d2021c0c9202a010c80b83a50b45010e80d80c9013a010c2d080c306ad010e04e8ea30ad216ac8088eab068e3bdc2ca8b4508ee3f440218321818e4032021c0990136025c3178f8f00865654190900e8c5f032480a901d0c9a096c80c83e9015a0274032930b0f06403c31785d51df60f6c46145ab819240541d085a381863c7a2b4c0c9202a4e8480883a10abb054478f413f827e3f4222ac455068e578a2a0d383201114d694990088897497421ec231046a4814804437ba2123c7a1abcf1f202a0e847559010848b074ca7141ef8d5a181c3b741db853e06fe17b904483231c4c3ba4075837e07bc0ed8c7304fa01d45308535184e18a43e4925280eb06fc0f781db18e609f4118944109ee1bd437c93a7294a0c9c11e87c504361e8c3db824500ea14d475295c91a82055c3378191053e0c6415d904483df06eca2041e785ea468400341bf837e1ed40f794a509ee5374377944103ce1c5c99589172d8a40d47048a6125921afc17a800704b25ae48d08441105e3504b02856883df13dca6e86ef03ce1c5c99589172d8a112c81a41e79bc6079ca6e944109ee1bd496481ed2c9658bc48b81e501f2517c48a8d4083cf17640f68916837f079c0ed81bf1bc61be4b5494a4837f06fc3da41e7a74e51020dfd4dd06f631cc81a81bf122e18641ab94a503ce4d4c9b38d4083cf0d5ca528c73206a510437c81e7087a390a0f3c1bf122e079c27b92c9134a0d1c0f7837486af06fc48b84f728824b2415686cb06ae05940f381ef1ad10d5e36581e71cb246cc2b68356837f40d40df844b89ee4b24a20844b120114d664384ff1901112e36594ff055a011469f41bf98e640d437c94a5037e10f6289957103b73b3467241bfa06a0c64b038d410afe076c84f85c125fe107c1b990972122101c0df41dba06a5294a208c730632581c6a086c70d7e13dc964920f14c2184c0d6857303b621f4386861b2d4217d413583d72e5e1b8412c41db8d8e1bd43e987370b1210f40df81db0b823494835443d8dea13fc2a0912119bd0dee3da944109ee5b141bcc6a1247d0be636582eb0dca23d48b742af874a4c72134d3fb2305084e287810f2dc505362e2814d1ccd077e35f844a836b4eccb1782e703aa5764666417d82ba19ba09dc2f91eed038647b9704811f186c38c855d011e038409d874b22de001c286966f0a0a05f46688ac91432335c62b8bed02b64b520bec50d02fa28ecb748a0482fb0c3c19487c3219a50249518c0a82770384003808f2bc21c642ae850d0c363374520813b1ffe304209dc7192bc20384047800719ba15742868a410a0a3594174917301d605f463f40e183be038409d866104d24aa41e383470e3223f4109413b81c2578438c855d0a1a1c1c30d867f0f0a17242df81c905d204ec6288d231c9232fc36195508277294c6e286bb0ac2308c09d8f790e1904ee56c868118d50386af087190aba143427b870706f204ec0e487190cfe17243c281b525c2079407041b5942e0af402281f3003a06d209dc7190aba0de43c295e10a1a13dc34d82ad14260abc50b813b002606d60da8846855f06dcaee833c82771c642ae870706f21a6c35387850a1a1c0465b82af02750de60ef871911fa198406381c9078e3a7c1a38213809207b41bd41df8e32157428687010e0e050ca06803b029e45cc15e81c90d4e1a6c157831920d619842e28cb702774b84070c8691e39023e38c88fd073a023ca06839d06e604ec2d1408f873a578438c855d0a1a23f4ad6940d03da07c421e8b2f06f209cc2db839d165e100433080e103be143400386c50a6a13dc0da8b77011e2c9410985ab15c22e5a2d1c39d0b460dcc5514869836a59e22d1c39d0b42173a139c5a304e64612426c741221114d6009801f26e62cba21ec74b0a6a04ee5518efd26e64b0c364843d0276120a423cdbf2852372241ec519283e4f5a416d15702bd03a635186a501d120a60348e92904f132c29847258e4a13b23d3c00706311e862598f208e8b042405887a68da71c5486446798c12540a332c1372ba9198e135961e8c7b147c69745ed85ee12cc96186fd29fe0ab46339535104d14ee36385cc89c31b1c59444b18ad616e436394b71236) (ReplayFast.packedGroup 6 0x406a018c3f11e3e00cc015803d21ca479401883a72d5900f629e901700663f1401690110746113402b87430ef2126c231834f2e7e406a018c349082e003c99b96670b1a0dca007c3bd00563a8c2c88031082a1c64334800f0e1100c62c8804900660ef41b996cd1c9e42f425b803e801f10842858372801b406c007900d01de3c7c006804900663f1401e80d11fd6033c7e885910062207c11882350a8100c678f804900de4054751839d074a0c5c1a394f3202e0e5c0d184532861003e07780331f8a00f40678fd1001a003c03c823100620e7418b834729920e4a018c0ef1e3e00cc7e28031077d03be00680c780560f0480d40799e3e00cc7e2803d019e3f4480a881f074a04f480b407786924d64877403da02a00cc7e280b3006255ea006d01500663f1401890111d2e4a8478f874d0ec600341cf803c801b405480892a10e9a1d8c74b8f1f00663f14018800d007b405c07680331f8a033c09f400da5421d343b180b3089a2f4c0068f72801f405405980331f8a00c41699017001e40441cf844d25423dcc3a6800d01dd003e16990170c92405405980331f8a00c4015834700ee404c1f28079018e1d441ce83a50f163c7c80d840d007a003c2a195cd203101de1a382d3202e192480a80331f8a00c403b90190a860f9cb788f1f21de00f41d6935880ef05c41a3802b023a002e039910921de002c26580771fd50b4e0a880331f8a00c478f82d3077d0d161d4872e85a7405478f8e9720221924059839d02e20d1c9d0901b1d5a406493d874d0ea239e43c5840d0a7a0734aad85bd03af0d1c16984c8839b00cc7e2846308ee5ac47e841b180563bcc039834904b24aba0cec1cd0692118c0198fc502e25a5c23b90191fa20664aef911d0e86442478f803d267505c61ce802b033a5b840b8419d873a0d241fc911f194a3a8ca1795d70ae603920c1c06500663f1401580cf033239d412a93ca82e33c7c0b8839d069243bc9c0804906e905c61ce872f00565a5c80b83a5202a4394274872720ad01de0198fc502ea034439e873f035e486403b815e828f0fc41e1897680ef00cc7e281750056065c80c900f07f647d48eb80768073406ca798038812f0d1c021839307c6405478f80b700663f14016853d202e0e9403dce7100ad00e601c90110a7a40542ae804720260186127872e808f5aac90e8d74807300cc7e280391fa2033c8089015202e011c78f96ab0e7e46c49ba4047876a404480a9017073e00cc7e2844d1a5900e609c9011202a405c1cf80331f8a113429e802b1e3e5aac0eb8747078e1e2c6ba901300e60d3c1fc964f02e216842df901d081e072480682631f960a7a019c37b008e40440a39017005600cc1ce83a306ad00ce01980390056018480c8551202a050c78f80970339018676c8feb028e405c390911d0e8610f40198060808f011c22b83470086578a030d10907e9011e02380611e3d011e03d9015074e0fcc023803900563a8c8d49215084501ee03d8f8f012f051c80b83a522121d1c3c580af007214f420483e907ca407480980730896025c8064061808e00ac1d68060828f060c0d88039068a060c0a58f1f028e0f9c1f290192d2e404a0d8c4552021060e2618038828f00e429e8146806700cc292411dae1e3c7a03bd00900ee4032019c143006640440b98039030606c40e18feb023a0dea18bd0151e3e0e9423b9016823b065408e85510ab2406480b87210ed64734b3684cb09a24394809411d81a6065478f80af0096019480a901b0b56478c18b811d07ca118c80983ab0e5d16ae78f80af0e9249ea18bc19523c61f6c3b28255057e0c5c807449fa03a096c8064033806602bc21e4033807200cc80b814b02e63c7c74b83458ab24052019c37b093e118c232901903063fac069819507fe00cc0b980790e9206bc0af84cb0689127e01981730e9e447491b849e877f44240578e6480f7062c1df403980f600e42b4c3b12035016e78f805b2212561c8c88f8e8a4b062c7c7447587fe501a03dc07b2022010c01c4147ad561d1c3c5882480f7405403d901907ce051c80b854302663f44232847503323fac76884cb0a4a050c4048f1f0e825aaa23ac07b2032051c80b901502663f44390911d0e865aac21ec1431e3d01ee0a181331fa2405478f96ab0e7a478c3e7807b1fd648dc231856887eb3e3c1dfc02b1d150ed61dc901a849f0ed480d41cd877e406a0cece8b1f1d00e60a38038807f174c80d4039a02e00e423a9011087a3c7c1d1803f03fe042401c90170b66354201fc19d021211d401c843d2022405c78f83a31aa201d40158ea10202001c0f685b3007e376c1278f8f201e4a0c9398d3b201a524413e82390d6a2b920cec4752022405c21e8f1f0746040400381ed2d0100e623a9011005606740e683f5202a00e42b4c53109963c7cb55873d0f9e4d7c80983fb280d07360ce8475202200ac23192c30e261c5c87d9015087a3c7cb55873d23c611fc7e881a1246e073424fc1831fd5067636a802b203215a496186c90e2606741abc0391e3d067680c9017033a150c20f9014833b405c231847520220e8c24f81330ff23f440ce91e306ad15a680b84752022050c0998f1f1fa20e8c2328d2e87eb0fd4a034475808e042472841d7ad561d1c3c587430ef2126c6ba846303ad10f6015803886af48dc7688fea8643)))) (q (q (ReplayFast.packedGroup 6 0x19d40e7865a818f185408d86150e32156c06382872745046e38c808f0ce903be2e180ef0ab20bdc89340ef8c2a170c0578719289e19fc0e780ef2d9227ec04740ef8aaa52ea068cdc919de189c35d9322819f171400340c78c2a1c642ab84d4815f031c3c28719237602bc2b693990731031e06380af019e171439740cf818e15b430a8593019e3d141718848819f031c30a856d0b261bb438c92352ccd031e2b68615252a17ea061ce3f273102be2b6861503da56a405785c51e8a47442548848815f185437681ed0ada5af432895a9000e0c6420e81e91bca21d438c855708cd025eb418f3a8117183c617961e810b37e48dd408383aa08a4a6293b480571af428c802a810310bc17e407b83f6002a03bc04d0886287a037d6bd2da21f82036c6cb29d9018638992c2805b00b4591405b8d96016c7bb8a51026645ca02dd17300c21e5c36581ed00da1b9c37487030b9a27442f6805a80db45cc259805b00c31bf40c9814b22dd016e0f281eb22e603d415686cb15bd015e303829500971f1462140478c364c8a021d397001500fe6629352807b01d487040398ac2102a01bc30d04fa4c8a018c3890062064c2b7803700160afc018846300de01c4031806d00e63eb47a3903b20f24004057825d025a00e47ef908d032a034c0914039ad7a028c05083890c8d00de1c48031272e461405081930add00d6add930c8063434c1c496db00625af401b4031806a0d9c01890de806b0e24b6d80351cce434c01bc1ed0b6622fc18c8df50fc100d601880338702437a010c2f3004100c60a7803b004100b6310861f16410086011801b0042591a015c6af2425003e5f98d132a423452005c00f0016010c808400b8056405c007839d00663f1401a8f1f005a002c809844d026215a480a402b849e003e01a8f1f0016404c03580331f8a00ac00790110062118c01b901907d600e41d183a12036405c80a847707e615647e88427019e066401e86711cea02d48064039806e4064018800f202200d478f8039039a44743a196ab2536405201cc0310066003c7e29011202e113401a8155024e04ac0059013006e40641f583411e3e00b41b087d10f0e1f3c3a383cb1cc244242658feb26aa3e3a01bc031006a00cc23f847102a900c601b9015007200c480c81a10aa24f9201cc037202a003c80880351e3e0e8c0304031806e40540188393003200cc7e280351e3e00b40158ea3007256dc88480b51f1e4034763803f0ce6395c02d40398016404c1f580310726008c007901106821cf43e783cb1cc2132c7f5819b02d606f4abe40378016404c0079011006a3c7cb5580470e7a1cfc29e87cf006e4d7c28b90188063003c80880351e3e002c80983f307fe405480c83a12d56011c697873d0a2a33f2007c0351e3e0d1c007846326f20e4c80a83e307fe40640189017074a150c02b4031868e003c2318393296a00c409e83ff203200d478f846326f2405405b901d07c6002c809806b1fa206640258039201a096c396900f057e199a025c199006a3c7c05b901d0096002c809806b2012230c12f926b164e147c1e740398056403c05380a9066a3aa49b582491bf9003e0198fc5006a3c7c025800b202600ac80d811b203a0fb40079015016e01dc01c93a108ee40647e881cd019e06643b58e7924da20a490c825504b6403c804900d066a0a741188249102e3e3a01cc039001e405401a8f1f202e0e9403d90190a8634ca03dc03500ee00cc03cc47f02a901de01c800f202a406c01a8f1f1a5e0e9480b81d7097e53ca01cc00f203600cc03b8035007212e404b4077a5c653ca007d01b0056003c72d4061a536405a01ac0c7076a00cc7e2901100c240540a89017089a0e7c69690110016404c030901502a2405c1cf80331f8a00d4226931b099646dcade83211a6501861d9802b00a5015e0198fc5005a02dc03d4041833646f201fc289107d00f6338865f093d00de593882726bd00362de81908017002c0a3800b202a0034030403180663f1406780c2801b0034808800b00621cf4b55855c8063002c8f18471039a4062006c00b03623e3c0ce8344801700cc0058f8f006200dc0069011075a01da006c03f02e60d3c1fc800d1fd600f480c819700663f14068901717a61d7c0d7882c807f002c7c78031006e00ac0404031807a40640058f8f079200c401f403d87f600cc7e2800d1fd603440058f8f202e00ac01e901100820214041885902e6006478f8bd31cc60f643af808b099639b2020c00b1f1e010402b403f807e405202bc03d20220fec0198fc5001a3fac068800b1f1e405c015808102e62f4c3af81af031e015c91084cb02be022c0ca87611fa204e478f40578c2613941fd8073006600ac0d684790342154c110900f1cf60cdc2fb833917ea0a34a8f8318807b002c0d88f8e80633c7c05b8030801b00ac0058f8f287e002c0c28f8e80170f2401e805720323c7c80b803300163fac03c800d02e6496c0aa40798aa24cf2005c34f015e00cc7e281751cc6002c0b89010807b00ac01e83f9202e00cc7e29015001a05d47f581391fa201e433e901880f302cc1f38465030500f61d9803c80af3c7c0578030807b0d3c1fc90ef007a108a01fc02b0ad243bc1a783f92d5e00f64bf84208063404c80b8031202a150c78f83a507ce00cc7e2802d00f500c6018802b1cd6) (ReplayFast.packedGroup 6 0x1ee17a807a85df15cc2d08e9a80f71c5c375807b0b92001a03dc1c907860efc38b83c12c0e1bac00385c70bfa0bbc9cb92c3077a01ec58443bd87860efc38b83c12c0e1bac00385c70bfa0bbc9cb83bd02de0f2c3f6807b15f90f2e03d8b1687870efc38b83c12c0e1bac00385c705de306a1e0c16f07820ef41e181c91b690f0e3f68d9087830efc38b85fd25860bbc61d939700f62bca1dfc1c90e2e1b9c34d82bd077e0f040848d8887830f0438b86eb000e17241df86e70d3617f41e18df7247e29740688c9a87871c5c373869b229d0f061df87170bfa4b0c0b78dd2877f1c5c2fe92c31b3617f41de87ed039236c21dec7170dce1a6c92041ab8ba6173c31881aa873f0e7c1dac3b50916040c6c58375076a122c6c743b5820636640818d9d11be4f12081c3bd076a021c300810303da072439893be877b06f41dac39f076a1b5431689651aa22bdc1de810706ee2bec0f681f12a760084b63825b1bfd0ef69d38d0914aa215c188881b2a764d040f68afa876b040c1da81ed073e18b4a968afa876b0e7c081862d023654ea1cfc10902de4bb4083437ba74e041a081c10303af4e9c0dd81068207075c08186d512a9040e1cf81d7020612141bd86b72d1a4a2c1ac81092b790dee0eb837b073e158c37a93ba873f075c43881d70206122c248839f09fa361cb7f88c726590e7e5218685118e58521bdca6d09fa380a0ebc1030fea040c0eb944d010e5a9a1bac8b31a11075e37a93c52a89040e081826700ea1214aab410380ea1214b1d810300ea075c03a8d03297a52a43598359251636ba0ebc4f90932123c697919b1b29040e133807509ee121463e810308c20dd424c81d686eb1acc1ac928b00ea12145078dae86e718f46b2436995120a1451243618f321d9a1abcec121c10d3e56d8d3b04fe54321a4c1e72d250d16142827d17890cae183883a829707ec6dc413b8f2242ba095d4e71539044617b8f7681a3034423e811081a3034418585010a3204ac195814b068a459c43c8335027636e21a2c13b183a131c177414b8a321af40a5870e852317043b8414b8616140443c8881066a1f34ae58ce682570c2c280812b08fa052a095c1730256079c068414b99ce332c14886ad080e1234419411181a214040b98463068a0d246658407091a044441e814b19d50d260f3812a868b034419584bb068a4cd46c6434581a20d8425d857f246622043e6834f2b96337a068c30b06ae0d141a4832b1b8a0d840688d9286c30c2c28085190d7a121c1b0881110f21514385864b00550d863f59675265217fc823434986160d5c28086490a7a34f42ee8348868b0c2c1ab85010a32192429e8dbf0bd21ab4360833516362e8c6e28811184636b40158d9313ea34f42ee834486af140428c8f1a81a30cac18585012c220d5c0ad925924fa200c30f92471ed637140688dc886af146478d8dac86570c2c280862129f21b0443c887b1002491c92c8f6b1e4a0cac6d68dbf2c22364a195c6210a020c2c36094f910f221fc3fd8f251002496444087cd0a320d841ab8cdf1b16171c781854906560c643278ef10ee50d861a78357897650b46d2434faa0a362a095c6bd025634dc3109551000e332a095c12b0a02101c1a4c48d1da504ae526812b145d0d162468544825712340954213a5ca084a19dc8950a761b4a19bd45502a1022e38985c301150cd635688628643142cb3d9668862f022c8ca871b0632013208ec6050239016e175805a85fb009452c412b880e1af428c812a85c71adc36b885f0ff64f6a01fd491075200fa169c56f0ad619420b8c63102e100de35f803684d31bbc134425d861a0972150c4fb1d690a760f68df48537253403a4129880604a214ac6ed05410a363d485d085131afc50e42878d3e5a4212fc6ef19f10976304910684b707c462a42558ae60a6a0f1c60f03c5093e2608006849312cc833423585ee214a114ceb90e1a086c30d8f2e83af123c697403f8c2a52442588369007d07566b78c7f08fa33720e6c2eb0f2d06fe18c81be836355b462641af82b65b4c90440858b6e1da203bc66f044218c476d8e990ae6185ca4880850b6e3a0c4d2870500ee1e320d3d6df1b1105c62b987130c1e16f463781710ced067636c885710ba1e8c39b819b901a5694a094199827205820cac36723e506467898dae8307183c0b0815d0c8205320bacd2b1c8a49bc54541719c5a512a0b5d39700f5057e35790e082a31c4c2de860f0c6246e4b758676829f0bdc3a2414b8c361b8a0a3c6c90e2612cc8f7413f9d063b8a05ec621250102ce05980bc8223187c41e40fd81fa044462a413d9802176209cc56d2c2503461b580d082630e346bd412b9d4e1bd474e4123850a5a62077c5c72db503462dd8e66819f170cb5d40c78d5e4b72057c62711e658d4a044087819e031c30a85b70e32021c2ab85550a9a023c33d80af0a1a03bc091827903da0ba44eb810701a23712091c0cf018e18542db8719010e155c2aa854d011e19ec95880af0a1a142c27b80ef03da3aa44eb8123020e33348b94123964a52fc6778b971b92324408ec21d0479033e06780c6823718149df408783da031c07796bb010e1714a0681a72429031e30a8719018e15642aa926902361c24abc809282371c6430a80c70ab219fc2aa833501260cea063c6150e32031c2a8854d0cfe)) (q (ReplayFast.packedGroup 6 0x1efc31486fb04ba13dc3c4899e83172654000818f0316352a07fc06700ca01a44948c8711ae4eac90486bb0f76255c314817104ba267a000c0ff08160004436806500d601a47ce8fb11caa481a07fc40b0002019403580a910da50547d840e18d921b1cb274001800243ba004c06500d20bc47cb40018816019c032806900023e0c9328f868003102c035806500d2058c0008f9d22763ec2000c6ef0a125b1499e8403084610ec364816502c6107437785092d8a102c0b9806300ca56641eb80ff0a5e038411089b32be24914b7b800109660022211c42318e203fe04e809b0a123bac07f81e50bb5108e20581630c2637f421184eb00ca01ac7d8442380c6102c37785092d8a108c00c861302c603fc070842525ce17d411083d51dd5109630985731a9a14240d6806b00ca17cc7dc86e11f4d0386309806b00ca01a407084251f3a17bc39244258c260f5487390f104a5108e0b290f30c26059412a8163004a38446f6441d886a548a205c40b0c2e58fc0c28e910e26472403a840f08121fa44a5871300ce01ac82a85170fee21fc20e892122ce10bca8c88e6883b019c0359055100e1efc20ac06907c1103e033806b00d224a44c58c871b125004904440b88160614284894f081e257c0338069123a10541258ff0882b019c0348407126a240c90487bf110248cc9a589470712255a207d1ff084a536a205c06700d601a44a7891d1206102c4a5440d80ce01ac034892f121e265c205d145241110260338069245210244929209120d10263ff806700d64152201c06700d601a448e895f12b6178c41b83ff8f7e0f86904890284d34fec1f09180811301ac03280690dde3a440448e6904d239ba044d19f1d210026044800900ca01a47838f9f0ec23e6a1fdc06700ca0ec47c643f991961afcac643f591fe2394a7488b087db0974a9c9356849f093c03d426987c209a21f2d3a91d210f8e185830086cb25841a1ccc100f507fe09b917280fb4ba41114003842a1764001807d16e62ccc5c6849914062d7a03ec0030afe1b540ff810b06ca0d0ca3e807c8687042c00183650bb215fc07b837725ca0f941a183e30932393cb2c86132b5e16bc2fa85fb0c36086ca598ce11906450c60a43e5887210d421b80e900fa009a1f1c3650afe03dca6186d910ba1f646cb8c1907c6470457643e38bb2042c1bb83650daa143c0d68db102ee1c7a1b2c07507c60d94001857f011a0f941ae849507c601d497986f7279a0fb21f2c3e3000608546968c1307ca32049678ae687cb126460990c310c21f3442a87ad10ae1edc35c83770baa36341f28d9107d632021f2c66f18ee32021f1c0030bb21b546ed83f919be17645f78ccb0d723b844ac86d70d1a215c40d8586800717641e583e507c6000c1fa8bf110aa433491983e507f3176467243e386ee0f8c08543f58bb20f2c67083e582160f941bb83e387ea0f8c08543f5a5ca1cea1f5c3072176583c621881487cb0f2c35986d910aa43341f2859b02310f96643923319050f2e2ec83cb17de31641c48ce9259e2b2a1e5c10b10a20f2c10a83890bb2042c1f283eb1b1a304ca298857268a1edc28985171b0e142491391c319010fae24a83eb07db1b7443087cd17b90fae24a86dd10aa43340858377219e459cabb861b0a263b6c2948307190a0f9e0f585da87cb2ccc5c38d09092a215c8a087b70a26145c5c58509244e25049828b48879708545c6804100ea0d961b286f726b50d969df8307190d085610a816f06c908561e5821506ca08c41f2949f144646921f2c3cb0c16316418493be87c7043c25e865887970c349ad42158c161acc11889d717f6085450d8d0910aa433410a83cb139626fc1ecc1190a7e45da1e5cd0910c21f3451f94ce86cb0d942ec962f01d60f2c03a82150c161acc68493bf21ae215c184868d0fd6195422893a714110f2e118857f07960d9415682e72c9a45e21b2c365061a500a1e5c365061a0c242ec8c588787182c9df43658d6601d43058bfa842b05cc188860b046215fc343807502de0c44305810b0d0e517c6988d090a0201d4305885710c2206c3e685850abe08548a9949b06ca346210ac075042a2c641b2d47d1cbd0a661898844844701c403980a101463a1207bc109094e46dc02084331c9e5b3407b8347115908068308f3b07424194336906a839f010499584a481ef00640248e20808310cc020964481d3009407b4041886645fc8ac87c106ca01040b782010a16141c07b81cf01d2354c88a41cf824e221c01340e989460e2407482010a0e01043098365220a0ef48778385044219142fa40e98402141c28580410c260d94219917f0f820e2407480710036027c0518969067214dc34b88872d4903a61b2843322fe0104100850701ee009c093838908ae142c382816f0c2645642518d5321f24c4407485f515ba43acb5283ab08ba0a64ab040e9a20a137c07440f78c2615ec11183bc80831f040e783c307960d941b5843322fe010488683890afa21ca020d159094633541ec812701ee0104ab043d98f820f2c1b2843322fe43ca1e7c617052e3c721e5c4a3013e22a44438389079e0f2c45f8106879f10cc9fb951687971b244b143c38f8205bc18c41cf8f8245640e78a9287831c6c8e443bfab82064a1dec5f72a7a17ea1b6cad913a633dc58e42b5887e0ad41b681930b59) (q (ReplayFast.packedGroup 6 0x1aa404a8ffb1f4e062455540898dda022204ac6cf01b60d54013408b8afe019c03280692c960b9cb1793831f2e3fb49838189232d002642b87a3001207b4469804b80ca01a4304804b04860c2445840098f46019403488bb1a9e00244d386ed2c5e03ac15682e72c96018c46c88dd03ca022cb16956300aa03742bc812e811720043f5806700d643044c78159133647ac0b7896a80970194034823e80130004035806910623422000c0950002012c004806700d2022c05f88cb2196235c863877b2452482446640bf8116012c0338b4b1199022e0458001061e00240338065017e431c0bf817b117213f428180eb116e482c45a40bf8efe1f2cb1e800081170004187806700ca01a413e8d5504821bd40bf877f0f96454a000c00106ca222c0258885110609f4186806500d2454c3e287a30475012e060808b009602fc0618d89131613f41b289290012019c0358069097e321c90481af2a5e1ee421586890d2225e43d8958d0d921f042898483022623ba061c365088e103a045c0f901160254033806901860ffc40340c380ce01ac77f80090e2a06b428589428117002438a80bf0096019c035806901fe20d43fb80d5011603e427e8eff2182030c18785e512a5030e004871500020f941b289210186248a07cc04b1295022e043804b017e002438a80ff106a1fdc06a88370f7e0d9404580f881ab019c035899309fa3bfc86084d712de03544c040ff801201ac03481ed12b6178c2f3964307be255a05fc0010182226c05f80090e2a012c000889707ca019c0358eff2182224444980c38a16073a060c04b0002019c03580c1112e415405fc8070f7e02fa060c36501820c2c18788fe81831404025800906ca019c03580650182249482a88070f02060407594ff11ce0bfc47f40c186ca012c86384090ef5012e1b2891d0096019c03480c1218e1dec91483e08183012c0048001111202fc18387bf0f6e22043e292331126220c62181471149012e0608613001200041f2836500960384494404b8182184c004800107ca012c0708c868097030403380692412012c033806924121edc3e283070182184c004800107ca030c070c7152dad030e62188b880971ef43bf83070c26002400083e500ce019402580c30c7e226c9a188b909ee060407594ff11de0544899895681875b5c4cf40c186ca019c03480c101860384486892d136e48243de877f218e18fc4ce40e181860d94033806901c203fc1f188fe81ff019c20a40f980ce01a44879209125d038606080c30f761ef43ee877f21620d940f6892b1356431c31f899a8187000445080bf0f761f7485881ed11390306045895a817f00041b2806700d22224904888a8117022c04ac3651239022e03580690bc620dc3df806707c1012e3898715133d002604589bb06ca24c400088a7061e244400487b700962312045c001114e0d94498808b1342431c3bd92290129022e1b289310116266404389ad00d218fc46288e10c1608f2045c7190116201c3df809580122442045c001114e13f4033806b1dfe135c26c89730a2610c404a898680130d94498806700d24822000c96106ca06f400482eb00120004033806b00ca3e9c0458ffa8013000418c806700d6019480181851f61000600080670012144c06080bf119e23fc4738309154a49448b340bf81820c6405f8009267a144c000806700d6019403480c307ea4824ac687bb0f7a1a2435f8f870c521fdc26d824d04ba23b4b1f88f88187019c03483f91199030605f8009267a1b2c748806300ce0194a7f80f905d60ab47c2930921be45a205fc009267a019c03480bf06323fba05fc06700d20bc47f6408b831253fa004c08b0012062405f94ff05ee0c640349032801302fc03280691f32002418c40bf811600048ef80bf04d213ac07081e0817f022c0c280bf0116505c0328fb6817f17cc00092050eaa022c06080c301fe02fc000840302c60f7420681710c42255a0b8c6c727a502fe1f885f3240a1d548ef936f017e1b1c2da85c1157a59aa05fc95726de100c75d8ee90d92188405f40ff8bd60004902871301fe19dc2e48171073658fc63241718b92544207fc3f105fa2ef2061c5f3000203fc3898cff044e00940618a5881ff03fc06085eb0002022c14f80010806505c8ef806502e2062c0c7864d1f46061c32b418f880612cc05f418b80ca05c42a18fb482e301947d940ff830a022a060c08b000217ac07f81850182477c0c391e123f63aea060d20523be01947dd85431f7a061c38486df1f7d02fe28c8984811700040c592050002062c045822b045a02a49d2408b83160004033806500d217ac2f981711f163a54803808b018240140c780bf1fee1934206892f121e1424913958d0d7a2612060c5f323fe030441f87132dca44b20b8c18b0bd600041f6817104c6512a0b8c17107f60a9c8ff43fb80ce01947c640c187e247fc06085c9084105c600083fb02e2172465243fb87e247fc1fd93f2831f1c4c33d8cff24c5022e00084030e26022c0c743ed831617cc2f58001083a0fb4201808b13361ab40c743ed87da102c33d8cff227d102e20685190a12102a20ec7050e26100c1f6840d0a32102e913898487db234c48e806500d20fb2201c06700ca01a44948c8711ae267c90490ff04b9063e033806500d224a41058c8711ae266c904860b0f76) (ReplayFast.packedGroup 6 0x434c0c982ad0d9e026498480250092299c8ca85d2804b001c012805304124df436782ad21a6064c9848019009209cc0e9801b0b3e1aa485e91b302060264aec806d057a07b40758d3500e60dcc81c8d8080e734bc35b83b521aa35247918d6080db07d456d816d02a216dc1a79238804b1b3c959401b800e01c4009801b003e01ccb68806d004a5a84566893e8207014c04c8049055a001c08181ed0b9e07940f590d30b3e064cab196d10e65040e8b9805300320ab40368733008a074c8c383bf018901b656d80072da2246446891ad04fa4112029c5b3274e0ab40248099024a019ca2c86cf05ba06a408180070f66395489d805303260a1c92f81ab00d904960929172828b2d74096d5cb168d049600c8d2f013204246a880751a7a0b8c6994103813201241568007057a07b402285cf03ca1b3ca2c82dd01ae5b441df812481330ab43658103057a011404c82dd077e001cb6881e505c2035c092cec9004d026608190d30326012413981e5055a0af402281ed0d96006400380990e061c1489287130dbe27441a685cd0b3e095cab191b3012a27dc1e985312afa40e45e54099a1a6064c15686cb0092049404f80a50132029c8c2859f033e1aa2092c6cb055a001c092924f05bd049636581ff0dcd040e09286cb00920ab408182e10b52461a081c1031a62001c0928e5500a6064c3d986cb00920ab44378eae824b040c36582ad180a0b72081c019000e48b414f834f02065b4482241038032001c916834f053e3b0c1698007245a0a7c00c834f00921b2c00c82ad03e207a42c591b3219614c4abe904c80db006469a8b7d000e5a0403686871a7901b669880192dda139c3428bc909421b3c0e5404985d20ab415e80f5008a1f040928019009234ec096806d274e2b6c0038edf281a42147a38103046207940a2904f050a246466e85752ac61ca20a2d19124ba3eb2092c049025a01b4174801915b60ab4003832d281a040c0f581ed057a072c07a88650b5e184c74789332b0d040e14f834f209d0126024832d025a01b417480070f8242146a88719028901263e082e9055a0af4367812d00da001c76f9085009207940f692cd1cfe3a6483981032a6e35b2081c39f08bd012609682e9210a503476f82ad057a03d402287c100da1b3c00c8adb055a001c0928dd502da054430a856b0206164ca9b804882a333746c08b85023a31fa096c2e9055a2d8a092d5872bd20b72090d1532941019e2e780870ba101262c890df2da241aa012d40f04190066156800700320d1c9c4802505d249e417082712af1009601280192b8e0d1c9c482ad05d204b4092819300922b7a012c019004a0d1c9c482ad000e0ba409680512ab61ecc84c4025868e00941a39389000e1ecc93c4025872a0e4c10385b28033019c1a98019055a007c01281210126558c01183511b9e0e6404e80532cee3b24365800705d2153c0a885cf03da18541008d1a8243019c1a983510032008c00f8025055a001c17483bf2ac6373c3d9839880cf0ba403340c5869615ac0f94067a712001c0908e5d1d6e03140c980671caa05c49c48eb71cba03140c98067000e5b441f982ad0412067c2d64171a7123adc72e80c50326019c00396d1056a0ab4a2c847b248a001caba40c5818a014a090d40d0241019e15691bf00ce0b72090c2ad000e064c2a781710242445c2ce85a927ce47740d4847b1c960c72090c12102f6173a090d389055a1c4ca2a916f072e11dc237812082e3153c0c981710b9a05ee1cb839501460b4a0b8c54f03260ab400391170b524f9ca2c81a908f6246c18e41518d9616942e8414fad3e37120a3cda11b261fb46db4145873259dc94c846901520274a3b412fa38205149ec41138d5a1abc61440ff829e042490b40f98a2e147c61a4015802a008206ec25b03e2008206dc71328c5036602f8d1481ab389c8be8e1e81875424a7b8b648183131c03d40bf83d642f2045c1fb01130bdc021406b85e6010a034c2f503ce010a033c47b0b59016e57c80671a0e01d46798c9500b637343ab80ef1bc2377435686070245019e38a84c122dd016e6798d8900b62e6c13e82d480cb28f4043959080c7258c1b58fa480b30c4401c404b8a3618ac9fc40098a0214742a340018012215c000400980ce1edc20a8009000334240004009923a0004033806510ae20bc004804b12be1c6c02c800700c6176485882e72c5e39044ad860f0c82022c66683cf049606947c24063800e20bc3db877d00d601a4485808911e20b9c03189a7036a179c81d85bf12ad018eb1780eb0e36019c032860f1e624a7c99c864109ee266c703896b113a06044f2897c80b3215c40087b71036000402c80630bb202fa031c06700ca01a4173962f036a3e5c7f6818914690166003800100ce01ac79880631216241c2ec90552c960b9cb178059190d018e79884f700ce01ac0348301060a1bdc34786910b0a13644c7405980ce01a42868417146a01649c18fec8097215c02580072c9607b4b1781e912be018c38d8c2d0b8a03647468ff2809707b43db890300960224465404b80ce01a41848303055223a2004c91d0012215c00085d90f6e012c05fc8f11216022603380691f41012e0f688d310ae1e8c0254009923a215c40d80090c0e022c044806300ce01ac032964b05ce0ab4b1781e524c216144ab855f0d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8c36786ed14ca1aa439c80bf14ad063e4e48d0700d2079c4fe81fb14e9062e0f681898302278c1858b4e83030c241888a0c8287342442b881b268232ac0f68b4e82370c2408d4005800a07b40c0400585ce58bcb2585ff00fa00142b985af01ae1a72002c0150bfe01f4376818906260c5400c80050e36448c14b8c0927320cfc9e440058bfe06240f2818b2b9e0b9c18981ed1a0e58bc00293df0b964a540a19586831717fc03e81e52c96009c0f68d0714ce2f34af085e8831301f4173962f2c960b645808189040a33320c4d11b0b5d061e173801905b209b418a831b181258c20c0c1b5079e4e420bfc939149505ee6d2860b171505c615f810b19ce044e08982bf0216041c35c86d910ae21843e681710f6e58f44e68369150a19bc10d90bb1421044e15f811282e3597c193411382161ae436c885510c21eb43e6963d139a55cc508410580c60062070c26b2d3d032606491f4814f2bec63d408d814e027436d407f8daa006409681ed03d207c414e82b70632024c03f80c503c6174203fc28d1926078a023c0c5192500f6046810502fe00f438a84c505ee1b9c34a86c7008e03846af404782fe023401e871505ee131437386c701fe351c0238a3b0a063dbc69795a718f1011e01e8105011a0de48f8403d8032001c665807f008e28dc187803d0d7e06040828adb022634ec1428c4328ba4c8c3e28d6b0c361edcb4f821b1d72321a089c3df0119011e0c0808d02e201fc089804702f62b6c0918c8682f705ec03a4113811a1ab43578d35046a362203fcadb0302023417b800d1a760a1403f83231096060404682f7001a0c1c1918fa9054a49c491d906480ff011c0c0808d01fe0bdc56d8075001a34ec142835721c20d2454f403d80fe34ec023818703122b6c142808d03da03fc089803c83130c1c5ed418780fe34ec5988281061a011c191808d053e03fc17b807506ad01fe04683df0301011e0c0808d008e01fc69d803f066e34d43018c0c80ff181c3048d3503da2cc2023c6f70646060404686c70d7e061c0c4965d170616e41a7804700fd0626046803f066e2df20c3c18103da02343638d350c0e0df469d41858d5a182caa441819a6e05fe00c808d15b61654045801917fd05c61ef8d3a820b2b6c0b886191a6a023437f87072d8a34ec3098007003204141428cd9045e2fb2082c01902e2023437f87072d8a34ec08286130bfe05fc30f8d3882ff549c2d38841060e4334a048bda820b023437f87072d8a34ec30980070bfe33640828bec82e305c40038ccb16e6183c69c8adb023a31b20bdc0ff011905c6003829f069e006400381bf011904b60038019020d02360968d3d003202320a8c6792b4a2eba096c007199634f456d81ed1a1221843e6812c8093001c024412da2a604b2036c49700d9053628681ac8277166c54140b989fa1dca025c15d029900d613e813b22a5002636b88610f9a217c3fd81070baa02e42678b3b167a2754004804b03f200d205cc1fb13d24d6a024c049020e0c6c30d8316806b126428088db0a96454ca05860d0172232401a403f807e170c147403f839a00fc0f685c3188e49c417b906a828b1b44538412586320134ad4403f83da170c38986150cee46241e8803f0cfe021c07f82f701b63c24989403f807e1d2a090ce811385027e04f80a30a71040e6b181e52cf1039e10f820281c71f0400140cb85d600642e0904e81331c5417b84e080ff15ac33185b480e70064174802480db12646c44067800e0b9c7964053aa9a5b1cb4640018002471201dc0011ce900d6000875c804b00942dd8edf0ad61b3c1c185b126fe019c2dd801b004a16c41c3856b006a0ea41db93330b261c0c2708af50076561a01ac5bb0036009476f86cf0ad616c49bf9101006a258c7be4035806a16ec2ca83ad1e8e0e7401285b100160afc00d836b210a44041c483870ad6014c0438cf515ee08acac3903b1d0e080c7d691cf0a69014e84291010076413cac38b2b03922bda01dc2650c8500d62dd910100360094a179079006a16c41c183870ad61b3c99983c70076258caca967305b900d62d885bb073a15ac2bf83af07660e9c8808f472caa4ccc83996851f5a1ddcac389631eda039a012c01b0b763b7c2b586cf0b6a15dc1048035285e00941d783a72202595499980cb2d0a1d6c451939317a900d61c1856b0b7616d430896bd232a4bdc01a90c521dd00962dd83830ad616d4a17805307520eb401240538b7615acb2a85930eb61c0c9c984e11b9100962b585bb0b6a3b7c88083c706de38d401a89a501c638c200dc5bb0062009430d856b1dbe1b3c1c383830b62006c005937f20fe014c1cf8067ad7a437a029c39d0afe0afc84283a9076e164c73390731e8e17fc1ed802f016e41e432e83410dba0d8c42e87d70f0e1cdc8d5874705a2194a012c56b0b760e742bf86cf211a16d42bb90d3070e0e0c00d8f4720fe0fa401290850752595473390730eb60f6c01793930faa41e2012c485073e0f1c30896bd232a0dbc15991b321dd006e1d783a7210a399c1cf401985d22cdc02981d3009209cc00c81031a5e026456d8007003617442e792b1041a4ad4033816103da163c2c5809b0bee075403f8d0910c21f340a281211731006e00c804900a609cc0e9801b21a6064c08182ad0d9e167c35491b3217a1114024805304e6) (ReplayFast.packedGroup 6 0x15c08386ed001e01a404c9369011601dc0f68c3f1c3e56247008b0f22b24b3c6ee8e27092a3c9a03bc08b1b5a016402b810700d2003c4938d0f17e606645678077259e344204cc08b1b5a016402b810700d2003c0258bb8811701a46d6805900ae041c30786ed001e515c001405f90c21f3402c805e80d336b4034805900ae041a034c0570baa01646d680691a2a2bcc62286b90db2215c42a88610f6e43343d687cd2812459c8a983ef19624b3c85d81d12c1d01a602c808b2a1236b402b86b30db2215c42a88610f6e43343d687cd00d217541428aad26960fac55d408b80d236b435986d910c21f349298c8480d3016467140618e36060a02dc3bd0262089494940598376003a025c04b02c1015e9d3800e8043186c310814e801f008404c80c1013203fc02d80210132022c057805900c21ab48be800f00ae2b3c54d8b0d0c1633da02bc069001e022c0578099004201648be805b00c2338c03a818517362edc99a805717521d5c5dd406180c230fa02cc00f00b601a40658059161e2ee4687893d1bba09f4357817b21c10166065808b001e0354688846d00b22d9206ac0cb015e022c00780d5167231044fc805881ab0354065808b001e036428189df0f2a377a06cc0d5001e06145c540d58d5a032c045800f013200840348acf14b62c4454d80d90c161c4c2e492ad19ee43845898b0d04f2105c3cd40cb81fe0262057c00f0132008402d81cd05d60a7c0618ec3052203fc36594ff008a0cb45b081f28117003c04c805b139229cc51089e304fa022c4fe81cd053e29e43cf80cb14e9022e4e4800f13c6016c5398099004253a43ca8a7522fa0e240a2400f80b6003c6d240618b2a079c06a8d0f1ef60622007c09900d20184045800f04ce02bc6838dab0d5a2bac02b866b1a2102be007826701161ab40348dab0c0e2bacaf580610116003c6d5826700d207bc3d58099004203045f98f7f1a21003e045806101320084260871522de044428581ad0286003c7158c45015e38ba007c14300b64e4404c802109821c548b7807b00d204bc52f800e828701a4aa680d8825f016c9c880990042130438a916f00d20a14007932528ba5a32088c0990042130403d808b00c21ab403481a51b56036430395eb19c5003e03d86ad03de1eacaf5800f1a2103663568af30cd62c42045c0990042172406c808b05ee43f206cc2f50585022e04c808b01fe1442045c617039a022a030c0990042079c363917d00c2073486c86170a22022e4f091fa80c30264010917d04ce079c0348aeb19c6015c6d54021804236b401e805b00d203fc17b80d9090a022c24484930222018470084ab1c3d044658284ab1619018617b8019022200340308d9b011207ec6194111807a0d7417b833b00ea388c303911081170bdc07f8007003200f402d806915f2377466f86ad01161b1c00686d31bc201d46c48607080e4ef206cc2f701fe001c00c803d00b603646ee8cdf14ae022c35686c7001a1b4c6f08c5d1b11022e57c8c250116377a06ccaeb148e00f406c82f7000e01a4281814302be04447b78d01025e3444363800d18be1b4c68a80d11a19057e281835d2c7a1f1440d87eb089e1a342c341438032305a088c7130b06345206cc0ff00b601a4539893d000e343c00c8c3f161e1abc7fe963d0f8a1f1c3e187b70f624334a048cab1d7255cc0c58e268187030c06c4099804236b202dc1ed004236b404c8143018236ac04c84bb034a01a402d8b65159e337c3578edd0222344202dc0c3013212ec0d280691716291c30484bb01de057c57c805b1b9a30947bd93511b1245f46ef41a5a71a361a04cc143004236ac04c8dac83030c647624099800e338c00380c302860a7c575809926a2369a04cc03d0b72026420f946b20bd050e010803f1b59017e5878cab177228fc687402182861acc0108a7f2a9a4e3453e86d910c21f3451f8d8702de297a010c02100d24efa010c143004236ac3048b8a8043050c0bd86490042017c0964021828605ec0f888d503d230b40108143030205ea0a1c1a51a1221843e68143000a3214ae58ce2828701a49df84f70356342442b881b028606bc43a81b5a6825a320d7c069277e06bc9e095ff1d6229d20d7c1a500d24efc0d58d0910ae206c156801902861b540f581e526825a3430982231ace18744aa41ab83da01a40c781ed1956069468488610f9a0014ae58d0e834b07b4034810b187e32ac58792cf1c4e0c6c2c08eb90316063eb0a93be8317086c2ff861b0bae5a7c714414383da050c0858c3f19562c3c70f8171259e001cac48e2703130e247004143828601a49ad414380d21f0403a93bf000a338a02fc007003200f403481ed00be021c0428143159e2c349268aac828707b468488610f9a050c5f991531671050e0f680690312050c13e924d176d050e68488610f9a07b40a18a208313342443087cd24720c9caf7405f9a2a017c77a8c44830307b45758d0910c21f345238143828658f45b24143a2a6338a034c521031e0c2c55d8c5f028632cc683806903ce33c45f04143831e0c2c0c58cab0a42317c484818903021bdc359810b2c5e592c0a181e521ae517c6578ebd0abe32b430980952bc217d20c7c1890a42062c37c86f711322884539818f14f61acc0858d09055a58bcb25885701d6079440d90d728be4d042af8a7514ee)) (q (ReplayFast.packedGroup 6 0x2e4a00bcd0910ae206c9a080b9002e000c2ec8d0910ae206c15f857f0daa0204b2582e72c9a07cc9c19291001600740ec80e72076172c367816f01c2186c03f96a3206e0724a9d40e1a076168481e40b9802e000c2ec962f01d64e9c4f6816f174a140c7038739176502ce276800e802f08540e480038006085429e80b88007000c4a08d0910c21f3405980170a7a038200bc01701722d9a00bc0031282342443087cd064e02e45e283450255000e00180170a7a08545a48003002e14f468488610f9a572c07040df8a1e097c0878bd680074e9c1bb80df0005038610a8b5e817306f400b40b382222a5204cc08125ca038200bc127128215fc040811f016612d400b938303b202640968d0910ae206c355858906b2483405c800e825b15fc2ff94432bc217da04cc57f02fe342442b881b0b1202644e2411f823e04bc4ec9489025904be08f89dd1a1221843e691531a12215c4df941106b5047e68488610f9a215c097813122a6504408f41319e1e04bc0408d0910ae25042bf86ab0ee62d242ff8d0910c21f3418d92530c3609e44828274825f337c2818b5f025b25041e14127842a2e32090d42d010102ce04084b50642004c0f9409986b215fc4a08099024209d4059812721160442093c08119be247c97593bf01c210d452f4121813225041ac80b326b6337c54080808233105c04040b3928208549ad8b5e8133250404c935b12262d7c10a86b3277e1c649ee84f70f1233aa04cc57f04ea02645af80b30a7a085204cc09902224d842248866816715fc13a835d19da2d7c18d827f1a121acc9df862324fe215c28180b31e21044604c832680d30afc03440e1896a022a03bc6ab250603541c4807703da582c54b40d583da2a8203bc6ab250607b454c405f837a01d202bc0571bf6006202bc0d500be0724085805680bf035402f810b183605bc0b8405f81aa017c06c82f301c2042c03b83890086052c57740e18216306a06cc10b02e22fda02fc10b064605c411b805e81ab06f40dd93a701aa01dc1e58bf715a6318c1c492cf1a3d03569d38077037a0f2c8ac80d5046e1ae470d830723b2321a06ad3a700ee06f41e586dd10c21f343ef8328819733945768c431b69030e15f816b1b8902be3e287c310024334a0e84188117043caa596c30cb102262148db4810b340c040c019001101fe3d2816d0aea1662036c2ad2c960b9c0b6945880b70bb414c8ccc80931a8c415403b8c2215b402d4035824e12048b5400980ee04b40f68009010a078a004c077001204b40f8829d03d21b5401a85d0801301dc09681ed000e012435986d910ae215443087b7219a1f3401d800919da454c5a094090c36587c10d90bb16b1002601e8077000e04b400480491cce0a7401d81ed03e207a435986d9053e2ec4036819d050a30ac20f88e320bd01b642e873710ae1e8c0408b5e807707b43598af300762b2c57986b30db221843e688550f5a433442b87b70baa06749a583eb151d00ee554819d151900260048077025a07b436a806d00761742036c6110ada04fa01dc077025a07a40f8829d006b18445e88c92801301fc01a812d00ee07b4003857f0daa00f43248161010a021c9cb86b31a1201b400588610f9a00ec8a9800880ff001c359803d00ee337c24b86d710ba1cdc42b87a3006a04b403f8085272e2fbc0058e17159501fe09681ed000e022201ac077025a07b40038d0910ae21743d18737006a01fc044cacb16be33b4040c94102a101fe0038077006a04b40428bef0c6e2b2a01ac077006a0124003807e808f454c5994035808e00d40078d0910c21f3442a90cd10ba1cdc42b87a300ee07b409681f103d21acc04c8081269e1e740448b3303363082044d16722a6144c2ed89dc808f342443087cd00ee07b409686b300762bcc0ce8a94807701dc36a81611e2900d6684807703da0a7409681f103d20adc35986110ada1b5401e8047006a02245798161010e01b40458aec806b011c03b81ed025a1acc01a803b010336440ce8b868077011c68488610f9a01dc0f6812d0d661b5400386110ada15fc01e864902c202140439153007500d60238d0910ae1fac03b81ed025a1acc36a80070c2215b42bf803d092e4d8c04083590b2602bc3248161010a021c6d88c19006a00ea057c4cb05de174204cc27d050a2e52023cd0910ae1fac03b82b7025a18442b68007007a337c24b936301020d64672808700ee04b4308856d0b2607a40f886ed053a07b436a80470ba1022e42f87fb0102145cacb89c68113342442a90cd0dda067454691672696147c55080c5153100ee0368d0910aa1eb4866800924720a0c13d803b166a020459d403ba2ce502489883ef0a3e148c16282ab007501de02c8069800606f4085405f82322f9202cc00719ce1f7cb548d0910c21f344f9832880af05c43598a01111e2fda01bc03725ea08f2025c52b02ce048201fc611048a0382007c05919c6003c6d2804b05ee0c8c02b8319007e5a4c0f680c32089003e00793a7182e0c8c15f804b0632017c03480c303b501a6034805f1b5501a657580690c0e1ab40918c8480d3012c07f804b001e01d438a814d0c0e2bac0ee8da880bf2bac15f805f0b2a07ec044804a80bf369c1ef804b9b5a022c02c8057020e01dc118800f00d2012c02f8d0880ef01dc04c808b03da32aa03bcdad00b2) (q (ReplayFast.packedGroup 6 0x189c0708d9b00ce0352070d3e1001e10ec6848855219a45dc28992ef0101035668488610f9a217c3fd800301aa328cae58ce081ab14048da40bf80ee185c684885d0fb2075c00d8003017e01640838a010e360a5c4798a850b7e583463a8102817f075ca1a800303ae227c03b8d0910aa433450880bf277e061cb2f40bf80065b0449b83d91a16289203bc07703ae4eb405f40cf86160524b1440bf8006342454488570a021aac9c89629197902e6280842880ef342442a90cd0d66000c90d8e3680e3000c5a98ce6803701c403b81ed010a476c00d4099a17a29ba00dc081003614f4042947303da4efc46a8571180d01de0388ab900ee27140f6809906122a5204cc1ed0102006c29e807501324efc46a8ae704b612546a191e9001d02660f6801b0a7a01d460393be80ef000c0b9807723b60c2c0f68abe80ef2ae40b9801b0a7a01d4001807715e62b9c24a80990d661b74acf885710aa21843db90cd0f9a572c5698e89000a08a45574099803601dc5798ae7092a1b7443087cd2b96006c24a86dd10aa4334359853d00ea567c04081ed03e217140f488d5185a013400a8ad6809b56a40268759022e1c3203bc01b0006192403b8afd03da1acc60396f880ef006c24a86490a7a01d4acf800315de07b46034069820e033c092401b8006006c034807715a62c5c55781bd022501de00d8069013202040438af3118e041c30881ed01722a44aff80d523e606f4787835900ed02e63598081010e2bcc463810703da1824684819d10ae337c0de89bd1381026600d8069020e07a40f881ed0006175445e80810d562b4454e801d25062bcc03fc5c5024901a600d8081002a01c40f681f103d20a746168af303922a74304816f00ea0b349df401b80064e9c034816f2c5e03ac00d89cd15fa381c28187391611006e034962f01d605bc68488570fd60ba404081e900362e740e48b0700ea069a034c06900e3000c5774069a74e02040f689bd15da231c0438c0728224efa014c07501fa0dacad9401d89ee43b403a4003800605bc00e400380d2181c001807f02165c4c68488570d0e206c2c293410abe00a49c381b512ba1b3c073402980d2181c6848857103616142af801d0006184c0148437086a0ef40748071017d00a600186130dda01a4303807f1a12215c40d858906b25c4c34384f70c92007422c87090daa00a438f407f803a342404c8855219a215c40d801d0a1e000c2bf86d501ee01a4324871f035a02e2034c07f003a000c034915901c2185c0bb80e319c233a46848855219a043c460958919c9043e37686ef19d6003c28f964081c7576c1e040e1803a01a403f813d19d901a6034810a80ff00740018d0910c21f3403f80e10636186c76d80e324a609e404084b505ca0c82070c07f0dda00740018c8f2e1a00742bf800301ee320c6478d0910be1fec42b881b190e14642479597140e05dc64585610516084a03fcd0910aa433442b881b003a15fc00180f700fe02e69a087f280ff000c1ba8dc7191a185c38c8119002d01a63e0801c805312d4040401d803a1764014806917dd00a668488610f9a00740348bdc803b043c00e80e1017201fc15680030c26088c64795ff191615cc6308d0910ae31643ce8a070dda217439b88010052003c07484fb03d62ae41a592c71906186c28f9617216d00a664795ff191615cc0018c5918c2184c1118d0910ba1cdc36a86410e3e047c01481110c364b9c11081c0823f15cc37686cf0d5231640b1936f1dda186c088d5271571043e00e857f2722342442b881b017216142b18c8c81c3342442b881b01c202e49a08c8c81c3072403f801d0172318468488571036000c3768613021e161434687eb294653d422840b9800602e4376861301c2043c03f8d0910ae1fac00186ab2c5e4e9c70380eb000a5b7c6eb410f89ee41ec03a40e1803a02e4001861304460382073c2ad03ca07ac8d940e19a1221843e695cb0dda342442a90cd000633b4aff8ce90d9e15cc15681eb0d52079402490c519c2083c00740b9803a02e40708d090d6621548668b53243633b2070cd0910c21f346e38ceb060e310c57840b9803a01fc1ba962f01d6000c0f2964b055a15fc9c88d0910ae206c2c2855f0fd61aac6e3895d2bfe370436791b3001e550cb158db30386293a03fc01d1b2201fc9d68d8e80ff0ab4af0801d1b2257fc6c685730006184c3768c810d9e342443087cd10ae3b6c2fa930915ce02e403f95fb19bd02e62b9894500061b5452181eb2a8e46cc571895480ff25141738258803b01fc00e8cdf1a1221843e695cb190100769d38081000607946848855219a02e40708e25003a48cc52240e1817213fc001807f03ca020468488570fd6038205cc00300fe342442b93a703ca02043f580b929120386976801d01d626a205ccd0910ae206c00180812682185c0708a4f1492368c43a8719082e13dc05c40e19a12215c40d800303ca02049a0861701ce1c6420b80e1002e3232073c5030102342442b87eb25da007407596df1b2d038628180030102185c38c84171b4602e600b8d0910ae1fac976832d01d65b7c641407f80060a5c97486172c5e0b9c43582d9239658840c68186803b0e245ce40179a1221843e6925328ea0c6a001c003002e072410a40178006005c2ec857f2c961e949c1801d0c1e578419c401d86ea) (ReplayFast.packedGroup 6 0x949cb801b007607ec2b6945310ae21843e6885d0f26085c02389af28a621843e68855219a0094b1e968a808f02040f881e9013202d400582bb03da0e7436a808723a2096c2e288fb019a3e547e3885b09ba1cfc8d880f101da05e4b3a8153047240bcb1e96fc8077006ca2988610f9a00a40f6803a807f00a40f6801b2762514c43087cd0077011c5f740298052000c012801b0296012c012806a8053000c60d4025805206f40128003009637ac0128009000600ec02c80291b4600fc13a80e08097000c79540298052009401f80530096015c08a80de80af0094ac4804e809700fc0128009009609d402980032906033c9df4053807e000c01280090daa01d4053804b04ea567c05c803f004a002401d804b04ea06ec00186d5014e01d4a9482ce8097000c6c2817d1e5500fe0128009007e012c01493450c260564001804f0a3236ba027c0031b3100fe01f804b8012578430985731d3500feaf08025000600ec00496d50c2601642b98edb25ce17d410d83d7007e1b340258da3009e05c407d811515f61b7442b87b72b12338485d8ca2809f000c61b404b804a000c79580090ae6184c2fa83d525ce0884b6a86d50c82070438f403f801215cc30985f507aa00ec973826b04420c6401280032daa016400d85b50b3216fc1c483b907564834a9486d910c21f3401f81c1000605c406c965f1886313a01fc00315f6091c086403b855a00ec0128029007e09d4025804f00064e9c5b494831b32436c6d7404f8096009401d803f04ea00a400193a702de3744b328afb2b3d012e0e48025007e000c01d8275001215cc3678d0910ae1aac9d38b690096303ca2687728097000c5b496151afd00fe01d80091baa16fc040403b801215cc36786ed0d52184c02589b1007e3bb431c82212daa00ec17481c7033d00fe00486ed03ca4b3201dc0090c2600a42b986cf0dda1aa42158d09004a00fc03a803b009715cc36786ed0d52110cb6a81e503d6245201dc855219a215c4008003001e336c26983c900763bb201fd6d50ae61b3c37696c30d5100ee30d933e8053015c012c0090c2202040f6819523e600ec0f880092d7a1844040819503d2009cad081ed0b762b8c0398029071a39dc31d86390ae646ccafb8025007e012c2cd8015004e591c18c82bb2ac2050484e404bad7a18440ca80270a0a012c562403f80121bb40b384e301561c240e386d5002a1c7a014c081001207c4b5e8611032a07a40138073007e47cc2dd80252c3e0eb400a81e903da006c14f87591ea1009600485b70c6201cc18b4009805205bc03381ed004a00a400481bb13d50096033809f00a602041c4839f00ea00a4acf80e3295500269d6802500a601d40048d09277e215c3db8de702924fd2004c09f00a602fc6438009193a02044098389194d00260338053190e342442b809f004a01d401486ab0c2a002438d85b729220e1c04183592d3a039c320804f2c160e24505924b1699039e6848855219a003c28b96890c360e242cb40bf80ce027c0128029017e0024071c71b292216dc30a831b0c360e2456140bf8612342442a90cd013e014c5e2808124660e245d9409f804a014c03a806700364e5c04f800903da1714af380bf1a12215c42e8855105e1f6486680e301ce03a430286b50612189c2ef964111e65a24a5983c90a262f7c4f89599001d03a603a80e90d062f9c35a81fb046648e2074d2cf183d039e0738b3f259e2d5a073cd0910ba1f646c188f31659038e5c8807529e21ad41848c8a817f1acc64394d9017e38ec08d8bc0817f0a8cb01409f80ea1aac6848857013e1dcc0f680bf190e0c245e193ad178902fe684885d0fb202fc07193ad29ae2e4a071cbe901c64b3c66340e391e62fa205fc567017e330c6fb8be912922f3a05fd6c71721027e0f694aa804b4e9c03381ed00a60094684885700ea1aac04f94ab0ee5027e4f593ad14290096014805300ce185438d8081055a0b9cb1785c5004a00c476f8a31073e1c2464b90852a0e0054911813704b64774288801f013e1c8a014c05300ce00a42ff80e303d207c404093bf05360072014c06703da0204014870509ee039c2e280e9017e4efa074cd09065e1acc5a840e780ce13dc0f694ab277e038e03380bf83da2502014c37b00ce07a40f881ed0102014c05f802913ae02040f481ed020e4efc46a8fcd04b500a614d8028817f1b5438f94ab0e121bbc4eb8267277d014e03380870d66075c05f81c901ce52ac0718a7f00a64f02073c1c9017e075c033801b0102414408386b3010e01cc06a94ab01c728a45fd40d59e1e25ecb009242817f07b4033c0d5017e019c0eb81210006510c0c740d5817e019c0eb80cf800605bc5b440bf80ce075c001966501aa02fc03381d70036039c9df801b03ae019c05f80d501c6000c49e8503150e279cb6380cf1511039e0718003173e37bc9df96c7127a033c6f840e380ea03860019665277d03560339442819f12a404040bf80ce075c001966528860e7cacf8003289902e60018bbf2cc202fc18880b9175902fe001881314d1019e03380031b7501de0018dbc80e312b4196406780ce072400180711911019e0018daf00ee342442b87b703ae000c35580bf0a02019c02c80d5073e12540208c29019e326206ac1071a12217c3fd83cf238e152c13784cc80cf02fc03b831b2b12)))) (q (q (ReplayFast.packedGroup 6 0x1b1207dc0030bb903c60018f0c81db000c5f140e9800617a2073c0030571038e001888c8023000c00840e180062caa05dc0030175037e001956681bb000cac840d9800652fa06bc003291903560018962819f000c4d140cd80062622065c00312e902fe001849c817b000c6ec40b98006387205bc003187902d60018ca88157000c70740a7800631aa04fc0031a3902660018d92811f000c611408980062e5a042c0031b41020e0018cee8103000c6e5407f800636da03bc00314a501ce0018bfc80d7000c618406980062c72033c003174d01760018bc680b7000c5b8405980063242027c00316b5011e0018bea806f000c64f402980062d0a013c003145900960018ac68047000c57a401f80062ed200ec0031615006e0018aa6802f000c55a401380062c0a004c0031b91001621a800e800700740f68005003a00240098003092a007c8a090cf001e144c30d8edb07cd000e0408005003a005c38281011d9e54549d380250036000c67d8c98803f1b7442f87fb23ce004e6848005004a006c00180130046002400e8005004a1bb400181bb26d2347caff8d20802721843e6801d000a0024376802726d2004c012801b0006391cafd8cba8027007400486ed000a4da442a90cd0036000c00f934b259e004c627401f8036000c65e9513003d009e00280250036000c011ce33190e4b3c9d38c48802f02040018005003a002430986ed0d563b2c0a680750046009c0148c871a2e1acc01b830710ae1dcc00b83b116a100a60148037800a0074004814d0c261bb4765802500061b54a2996510db900a6002801d0012184c320800f0a2e22aa013c01d0012001401386130c824f8400740278046001400e8009029a184c3768ecb00ea006c00186ab1c6e321c68b81910245008e0dd8004803f0a1405e401d803a004c0018c1b003a00940018db9004e0074002801b0006514c96788610f9a454c0dd8c62803b00140428023004e0014004801f12760c2464386d500c23b8cb5e93e1003a003a013c02517222d240098d830035008e0028009003e24ec03a86d500c20094009801b00461ad401b907680471b540028009003e0184009801b004600dc9df4023804a370a00fc005003e1434004801300d2184437686d51c15007e36a8013000a01a40048d0910c21f3438f86110c82003c9f0820b019500761eb8d4321bd004e9d38005801200140128029002618442b681ed03d2081400f89d71a1221843e6802300120014b5e81f103d2020400e861d03da004c012801b01aa4efa011ce4d2b96341200fc2e72c5e0c941898ccc803b0094004802900260014308856d040a5af40f481ed003a58bc192809b0152016a00ec01f000a07a40f880092d7a342442b80810d56008c00e87728047300c002401f8026002400296bd0dda00a42b6865103da342442a90cd10ba1cdc42b87a30dea007c0448d9e803f1bdc0128009003641dc0a88e1529f22e22002c013003600a468488610f9a0014004804f03d6184c4e881e501024bb407a8b7f04aa0dfa002c0031a12491c00486ab000a17fc30996651bd61caa002c00300520024b2580131a12491c3558223000a09d43d28d312cca4e0c2d7872b077a0564a414005802600a401280050392000c68488570d56520c3b98c89061601dcaff8a84802700a4004860f0026007c03e8186803f00a41748013003e009404084170012183c38c8bab03ca00a415681eb008e4adc14a91730c7e105c30784c301ea008c48282470671008e094808e803f004c01481eb03da00243078d0910ae200401286ed00061b54a41801f001e0ba43e0832d25da03d42888cdb0a6203ac5bd908912da0f241dd8f36803f00a417480130012007c0b488a907ed007e009802922e6079415681eb03da002430780250dda006c00186d5004e007c01185791a5211041eb89ef0662029c110824700ae0b6c8b8941509e9015e09a8664804f00a48b980eb03ca07ac0f6802500061b5402b869d01ae009c196896c80af00a40128009256e1fc2027c00300ad004e68488610f9a006c0018013009e015e5c7915319cd013e014808100ae0022009c0130012183c01480810dda592c89184f7009e015eb5e805383d2012c5bf404f8052342442b80250012000c355966511d61dcc30d832d0c6a52cc027404b8046096c69840138012183c01480810dda021c698929f03720ef435186970af632dc0098b7e808f017434e81a9284900ee669962e806f38649678d048053002404086b3005207b401d945310aa433401f81f1006e07a42b696bd004e18441bf4001816e000201bc015006d00fe0f485c5009900ee01b802900125af404080dd007600a401286b30012006c6e18a4d0db20c4442b885d0f461cdc0a8403b805207b40128b90806f00a40f680250d6600ec4f4803f006e1cd45b54037808e00a4012803b0d66012c67480090ada1844012801b006e18246e1404b804a00245fc819d18a5011e01481ed001201fc040403f807600a40f680090102009400d803f010e04e402580471679012e13e8ce8808f27a45b58bc10a522e8201fc03f179e0a145b5403f84fa09fc693403b80520094004939703d207c40f6856d2d7a020400d945310ae217443087930f9a00fc01d81fb042e026402389b90096535c8a9880f14563934b3a404b805207b401f80092d7a) (q (ReplayFast.packedGroup 6 0x9c04e803f00a6019c05e804105ae31a4184803680af1fbc18a87d3273a044403683870526015a029c0272c5e03ac018803f02520212020c027000e0274018962f01d6014c019c03f0196033c1c58129019900c60138007002a01042e2803300625ad2020c027000e02740dd82d7024200fc1c480410221013e0e48026809b0bcc01340478d5e10b435e86928057592c02340278106016401580bb004d011e15681e515c500ae02c808300be009e013803f02bd009e02c804d274e00ac0f682d7007e02ec08387730f8a011cae58026808f00ac0f682d7008e013401f8b751045013601581ed008e013416b803f011e02ec0fe832b004d0136015804703da0b5c01f804d009e027c03980af03bd013e03a803f0655013618c809326d1011e01581ed05ae011c03a803f015e20ec041404781461c640969342807300e4088402b810600fc02380fd017600ac16b802301121dcc3e28a3f00b100ae04c8047004600fc0268087017603f435786fb0f7e1dcc3d7806100e600642e280730032027c01582e900623382026c0bb01fa1abc3b987c5009a572c027404d817651ea023c03f01e2038c0238065010e01bc0b0807504b602440268157025e1abc61c92d3190d019616b803f008e038c01180710ee61bec3d787c50f7e01848a9808880c3038c053805b2ae60ccc75c81112a1e0022023c04700461abc16b80cb00ce00dc66f806100c9011e071804700e300fc078802300ea21d4044808300b2019608e8008808f01949d3804680cb00fc3b987c502b2008c51f816280c3058403080c304b60234026403f80ca03b406f808700fe022406c86ed0ada23542ff8023007e145c061814700e2448c8e88367010653a46ad808e818715b40b0815d2b524744b0f83fd0b4501360618090807f008c03280d90dda037c2b680ed010e23542ff80710b8a48448e8836f04b607a41ac81350d521ac401f87eb02b603140648059009a0444047957f2ae501c600c8007011e020c144805880cb059c06a805901ba01c403280a3013207940f5816500fe4cd404281690ae60e3c1a541698dee0ca43e387b1013201fc99a808500460444ab9832d011d0596096887481bb01c404e808280cb019404e807080cb016404c842f00ca059407480dd0512020a0b2c16502cf07b408741658d7e0aa437885ff0dee0594386861b02ce086c75c87b91016157cb7985f482cf1afc386861b2de617e20b2c6bf10f21edc4278eb90abe086cb798e7280cb0594032807183da03a2032c08f00fe0064043871900ca04840d68da300e10596041808f079a4e9c03b415b813201d409d93290109054628f8d9a825f4e546c440f78ac60022064c56d2d7a39f2020c0bb00221db43e99260806b03fc01a81210082001c356915927ee032401a80ff01ee037a01ac1ed021204bc07f804125c600d407d841f000e038414f905e806b00d4097c5911e3100d60848d57094e0dc408492e3234e04bc0ad86cd0722054408486152a02469c38084330f82120c443803482b704248d3870500821854a8086328083018c1c480ff09464594020815b02de03f20adc0ff0946459405d81210222158402080df25be10cc1ac964482a306840a2408d81e2023407481ed01d9023602c80830a1e0264078815b02621c140468121021e01c474c866f0792086c15088070fee1efc43f852d217102360f681610b8a0364733808d0b4656a2078c0f10a1a04c428784f702ca054404c802301121abcaa4416599be027c35781df02c74e9c039415f8132020401186af02450546098850d0a1e03c403f81ed05ae077c0a8415b8a1a04c428b807e81e30164057c307010501c6088815f01e201640888023015e0354041807702b628e4899808500e2023a057c05901e201fc04180770a2e572c0ad80ae81e301640838083025a044435684f7004601fc01c86bb08fa554419595cb0112021430d80f10f8e3b6c3d89573173a023a0afc5610d5a04c4286850f013201fc02c842f0a2e1aec96082a902a105669d3802882a34e9c047414fac0e044209bc12d026e10420a6c005025e116a05fc39d017d00f61d0803c82970e8c01e4149874a00f20a3c4cb0a21051626585368287132c8c0400f89de003a0a0c4f1001d04fe279800e827b13d4007413989d2003a09bc527001d04d6221800e82631424007412f8a0e003a096c505001d028e377800e80933c1434f8048811b028c046412ba5ca5452085c447021501f6309807c80df07b403740638976018a094c4ff16dd049e773883a805713fc0154125839a0be2085c07509f6035e0ac800e807f022401187c510f200fc8a98082807f00fc00340bb821602ec3fa80d682073bb408840c9810601fc67b8076813b001c0648009013a040c11081b30249005e00b8b1b0039049697489fe82070a5c04e86170376358a04ec0c900123cc497482970e36185c20d867b013a0cfa064c10305e658349e483c50836104c14b871b0c2e0b6434581930192560412941038c2e0a5c2ea81bb038a040a061c165001d000e00180c28243000c6df402180060082082c0030209047e0018cb48237000c625406580060192031c00300c504660018146822f000c1b64115800606c2089c00302e901be001806e8223000c6e2410f800628f2086c0031971042e0018cce820f000c50b40fd8006) (ReplayFast.packedGroup 6 0x4d7c831400f8002000c8a6831900021654001800f095e5494002821100160024836906720d20e141dc8eab07620fbc79d906120ca00bc2a182af03f63062007c0010eae00141c286448007002423a80010b2a004cb27807b000a000c0d1831f1ff2418c83484d1027a050434c87528007000c009801720ce3f6c23290688007000c0048474800700042ca8009002651a4007800100f6000c1d8801720d24a5c8334017800201ec00288768027131c0004005800200143d380c1063100160098009000a43e2007cd9b186a38349b38b06800b000404d8009000a41a401287a1115e000400480250966040403c4005800248fc352869b0d4e001409880a30152026c00485130166003c0729061002e3ddc006940d084e3cec00dc03d20c9005eb27800102023f240b984630966419c22680f3194a0d8405f4005800202a4052809b014200240a280170036005476b9069003e001436487a11ede12cc38290670042040491f80b10d4a0ac40a18eb300390086004801321f1007e021801b8002004c07f80a9013600247bb800d281a109c18c8f3b20ca00f483094f320d5001600281fb02a1005e0008017229a1b2401a80a5013602843d08f6f09661bf4382831920ce006c080923f01621a94158814329e600764578e5920c23cecadc83810295006e0008009229a43e200bc0a5015200240a280f920d2005618c801386860002008c0011e060062004c0010026002425584c50da61b1c00a940d0632004200ac001002a1b4c34d91d2802b005400086d30d8e12acb274015800222542e386d30d3648fc34a8699098a03fc00484ab0e2a005400d90f5003e005c09f81a31d7e055200bc01d002d007e3798000803b13ec27e89c6802f254400b401b8002005406d88950b8e1b4c25593df000204b427b80ff12a21bcc00bd42115d1005600080150026036c00486d30d8e4e5c34d86950e2a002c831809704a21c2415e8ed90a9a561409640158026002418c4013849e0002008cf3b20ce052caad90608013432c00040058a3e145c5834003863241aa000c00503da0014004808700fe000401a80030a320212001c005000200d408295530e1e220443f87cd0ff600140048087002a000c07e80bb0002018c01a8329013e20742a34009802203b400180e100110046002800100060a7c07081050301002600a800301fa02ec8708082800b0024009801102421ab40018001006a001405d810728420212002c00102560012009c011000a000401a810f01be0354042805914721cec03b4011800a000425e81090299002600a8010800b001402c8013000200d40048084800b001438c80010a16000c00c831901264d0c00a80bb01c6037c00981210d5a20ea002c1bd0009005600091a525ca054c045400988fa01fa002c0130006041c07480bb000a04843568001006a508405c80b502460072002c05900020014001810701d2048435680bb02121f04af2814d0012121425e812301f6044a009c003010500460088003010602ec06f81210d5a552400180fd000200d400e80bb02421ab4aa480030002508400281092b56045a008c0df000603f405d81210d5a20ec02d4009800200d400b8068800705bc000c0270002381cb1781c901d60462000c08f0026008c04c80590d7e000c0108009003e004409083350f5e0aa416381f7007e0b5c96982c901a60b2c43c9167032e502431186250e561ff42c2856501120cd43c7827f266208648fb835f0001004e0098111004e00240038533002a0e0c86f40138006188402c80030042002435d801326ce00a403583090d5e3b92009c0590042002401f801b00260c240634025814a457a010c0bb003f06ec0134009804602640018027006258bc07581e52c960084004807d0c26042c00f8025039200fc03f8085027610b45359160804b009c03e81ed0242000c015814e8043000c04c8027006207b4090962f01d60794b2580070c3e158c2f093411032208486687e7004201d402c942905f6483c38880470d12144c042845101aa121402440218006187c013803103da048401f93411036210c32982792c5e03ac1738025000e1c740dd80d5036e5ae419e86bd0626021402c8077104604da00fc6ed0c42007c01081110be60252018c08f00b2000c9b3811103da048435f920f0012009c03e81eb000e55a4309800303ca07ac0128027007e0154042950700ee07f406880d700fd00963578098803f186c310810280070204026804f004e001c04e80330a66012c00181e903e2591a001c081009a013c0188075004e027401f82d70006006c034801d18d20c2401240038102013402780270e3600cc13b800b05ae048401b80312aa601d4003809d0072019c00f802900ba039c235842d0a32000c20282c1258216fc63780f68073009c38d803304ee002c09080310072044408a8003273a46bc05b40398062009c38d80070b7e0b5c04e8075007e06ec74680110cde002481d821d190e31a405a4037804e001c04e80330a66012c38d803100ea046c08f8af7002a000c86f85bf05ae3a34086866f05524aac0044033806201d40138007013a58bc0758033009600dc08f93a71aba11cc090803b038a0c4414c8387007100de01880272c5e03ac0198075000e027401b8d8900ba01a40558041085a0484b26803b00ae114201bc03100ea))) (q (ReplayFast.packedGroup 4 0xab436594ff228e074c09982e080070054000800701b6000400680030016366c0078007000a002400980ff098e419cac18487208a337c1428df6802700040608006801300040068003001e001400380c1001238f468c82852b064112005c00f000a0034108800b000e00043ab9525229a560c1dc8096801f00040068ed5000e000c0048ab11632003c8a680ef095e1d5c56a8b1f20ce2bcc3038127060e2b02007c001001200340018b19000e366c07f84c7156e2bfa006c0011eee001e002918b0002003c009800d0f4e5034003800b0036418400b80971322014200dc001002600343d3940d1e76002401e841f20c9005e000800d15e6002420f940d1e76001c832814920ce41ac77e8ef7132252c2007c0010f4e503479d800f0002004c0068009083d004e00087a7281a3cec009801720c2052c124401780021e9ca068f3b002643a4007d06502920922001c595000650343d38f3b001e004eaad967700364182007c0030f4e503400380050b2a0844005800f20da329483580130b9a46540169693012d004e4028000801f00042ca8401100a1912001c001000a1654108800b0012000c231914d131a54943ab8705001e45740d0920120da09841c283b91d560ec423f81452dce3cec83090651fb602b4b5583e9254e1cf47fc87cf0272) (q (ReplayFast.packedGroup 1 0x1c00182ad0d96002c09286fd29fe011407a80090009002e0088002801307944ed40078002000c00c95250b820cb2002c0010006006478180010006) (ReplayFast.packedGroup 0 0x82f70002000c00c8f770002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34890 : (runProg 6 (evenMask 217) (s34890,get4 s34890 0) p34890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34890 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R (R Z7360 u28 28) u52 52),(R u1 Z4 1)⟩,⟨Z942,Z4960,Z942,Z942⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5444,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 Z2774 62),Z5790,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z295 u102 102),Z3886,(R Z7762 u28 28),(R Z295 u102 102)⟩,⟨Z1197,Z5038,Z1197,Z1197⟩,⟨(R u99 Z2235 99),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u57 Z2933 57),Z6212,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4376 u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5153 u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u62 Z2364 62),Z5617,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3198 126),(R Z6704 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z677,Z4607,Z677,Z677⟩,⟨(R u99 Z1793 99),Z5254,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2566,Z5703,Z2566,Z2566⟩,⟨Z3458,(R Z6908 u31 31),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R Z7602 u31 31),(R u65 Z31 65)⟩,⟨Z1053,Z4983,Z1053,Z1053⟩,⟨(R Z2078 u102 102),(R (R Z5461 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u63 Z2830 63),Z5819,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4107,(R Z7810 u52 52),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),(R Z5068 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2269,(R Z5551 u93 93),Z2269,Z2269⟩,⟨(R u121 Z2960 121),(R Z6409 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4431,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5183 u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 Z2415 63),Z5640,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3317,Z6810,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4667,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1831,Z5272,Z1831,Z1831⟩,⟨(R u99 Z2645 99),(R (R Z5723 u38 38) u102 102),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3525,Z6987,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3826,(R Z7657 u31 31),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1100,Z5000,Z1100,Z1100⟩,⟨(R u121 Z2126 121),Z5483,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2874,Z5847,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z364 71),(R Z4176 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1355,(R (R Z5110 u84 84) u93 93),Z1355,Z1355⟩,⟨Z2285,(R Z5577 u93 93),Z2285,Z2285⟩,⟨(R u57 Z3032 57),(R Z6493 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4508,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1666 1),Z5219,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2456,Z5664,Z2456,Z2456⟩,⟨Z3353,(R Z6843 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z799 80),(R Z4908 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1860,Z5293,Z1860,Z1860⟩,⟨Z2700,(R (R Z5743 u38 38) u102 102),Z2700,Z2700⟩,⟨Z3613,Z7040,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3864,(R (R Z7733 u28 28) u31 31),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1148 7),Z5018,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u122 122),(R Z5514 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2911,Z6020,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z427 65),Z4247,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5131 u84 84),Z1391,Z1391⟩,⟨Z2326,(R (R Z5599 u38 38) u102 102),Z2326,Z2326⟩,⟨Z3115,(R Z6565 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z626,(R (R Z4547 u38 38) u102 102),Z626,Z626⟩,⟨(R Z1734 u38 38),Z5237,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2509 57),Z5683,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3413,(R Z6879 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),Z4928,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1923,(R Z5423 u93 93),Z1923,Z1923⟩,⟨(R Z2741 u61 61),Z5765,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3689,(R Z7256 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,(R Z7568 u28 28),(R u1 Z12 1)⟩,⟨Z961,(R Z4969 u93 93),Z961,Z961⟩,⟨(R Z2052 u38 38),Z5448,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u62 Z2787 62),Z5796,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4067 u93 93),(R (R Z7766 u28 28) u52 52),(R u7 Z302 7)⟩,⟨Z1205,Z5044,Z1205,Z1205⟩,⟨Z2244,(R (R (R Z5536 u38 38) u93 93) u102 102),Z2244,Z2244⟩,⟨(R u57 Z2940 57),Z6248,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4392 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u62 Z1509 62),(R Z5159 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2384 126),Z5621,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6721 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z683,Z4616,Z683,Z683⟩,⟨(R u99 Z1799 99),(R (R Z5259 u38 38) u102 102),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2586 u18 18) u52 52),(R (R Z5710 u38 38) u102 102),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3503,Z6926,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z7609,Z35⟩,⟨Z1072,Z4987,Z1072,Z1072⟩,⟨(R Z2082 u102 102),Z5467,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u63 Z2839 63),Z5824,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4116,(R Z7844 u52 52),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5089 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2273,(R Z5557 u93 93),Z2273,Z2273⟩,⟨(R (R u121 Z2964 121) u122 122),Z6432,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z525 76),Z4443,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R Z5188 u84 84),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2429,Z5648,Z2429,Z2429⟩,⟨Z3322,(R Z6820 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),Z4680,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1846 99),Z5277,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u99 Z2649 99),(R (R Z5728 u38 38) u102 102),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3547,(R Z6996 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3830,(R Z7692 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1105,(R (R Z5005 u38 38) u102 102),Z1105,Z1105⟩,⟨Z2147,Z5488,Z2147,Z2147⟩,⟨Z2878,Z5855,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4193,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5115 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2289,(R Z5582 u93 93),Z2289,Z2289⟩,⟨(R u121 Z3047 121),Z6512,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4520 u38 38) u102 102),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1692 65),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u16 16) u64 64),Z5668,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3372,(R Z6847 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z4913 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1871,Z5298,Z1871,Z1871⟩,⟨Z2709,(R (R Z5748 u38 38) u102 102),Z2709,Z2709⟩,⟨Z3617,(R (R Z7128 u28 28) u31 31),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3874,(R (R Z7738 u28 28) u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z5023,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2210 u35 35),(R Z5518 u93 93),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2916,Z6056,Z2916,Z2916⟩⟩,⟨⟨Z436,(R (R Z4327 u38 38) u102 102),Z436,Z436⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R (R Z5139 u38 38) u84 84) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2336,(R (R Z5603 u38 38) u102 102),Z2336,Z2336⟩,⟨(R Z3121 u122 122),(R Z6584 u31 31),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z646 u93 93),Z4564,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1746,Z5241,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z5688,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3422,Z6888,Z3422,Z3422⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z4932,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u7 Z1987 7),(R Z5428 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2746,Z5771,Z2746,Z2746⟩,⟨Z3707,Z7278,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R Z7589 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4973 u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2061,Z5452,Z2061,Z2061⟩,⟨(R u126 Z2803 126),Z5803,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4083,(R Z7773 u31 31),(R u7 Z315 7)⟩,⟨Z1212,(R Z5060 u84 84),Z1212,Z1212⟩,⟨Z2250,(R (R (R Z5540 u38 38) u93 93) u102 102),Z2250,Z2250⟩,⟨(R u57 Z2947 57),Z6272,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4415 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1520 62),(R Z5167 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2396 u102 102),Z5627,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6727,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4628,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 Z1808 99),(R (R Z5263 u38 38) u102 102),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u82 Z2602 82),(R (R Z5714 u38 38) u102 102),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3510,Z6963,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R Z7634 u31 31),(R u1 Z40 1)⟩,⟨Z1076,Z4992,Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z5471,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2852,Z5833,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4135 u84 84) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5097 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2277 76),(R Z5563 u93 93),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3018,(R Z6456 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z545 u67 67),Z4463,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1637,Z5210,Z1637,Z1637⟩,⟨(R Z2448 u127 127),(R (R Z5655 u38 38) u102 102),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3326,(R Z6829 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z788 80),Z4696,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u99 Z1850 99),Z5281,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u99 Z2658 99),(R (R Z5733 u38 38) u102 102),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3575,(R Z7003 u31 31),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3837,(R Z7696 u28 28),Z141⟩,⟨(R u82 Z1115 82),(R (R Z5009 u38 38) u102 102),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2159,Z5497,Z2159,Z2159⟩,⟨(R (R Z2899 u52 52) u64 64),Z5956,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4208,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5120 u84 84),Z1373,Z1373⟩,⟨Z2310,Z5590,Z2310,Z2310⟩,⟨(R u121 Z3060 121),(R Z6528 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z4528 u38 38) u102 102),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5228 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u80 Z2489 80),Z5673,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3380,(R (R Z6854 u31 31) u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z823 1),(R Z4918 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z5305,Z1897,Z1897⟩,⟨(R Z2717 u84 84),Z5755,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3632,(R Z7217 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3878,(R Z7744 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z5029,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 Z2220 99),(R Z5523 u93 93),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2923,Z6124,Z2923,Z2923⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4347,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u76 Z1430 76),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2345,Z5608,Z2345,Z2345⟩,⟨(R u62 Z3188 62),(R (R Z6593 u31 31) u52 52),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z651 u93 93),Z4576,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1758,Z5245,Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z5693,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3428,(R Z6892 u31 31),Z3428,Z3428⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z4952 u93 93),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u71 Z2007 71),Z5434,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2761,Z5776,Z2761,Z2761⟩,⟨Z3713,Z7338,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z4979,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2074,(R (R Z5457 u38 38) u102 102),Z2074,Z2074⟩,⟨(R u126 Z2816 126),Z5811,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4092,(R (R Z7789 u31 31) u52 52),(R u71 Z320 71)⟩,⟨Z1224,(R Z5064 u84 84),Z1224,Z1224⟩,⟨Z2259,(R Z5545 u93 93),Z2259,Z2259⟩,⟨(R u121 Z2956 121),(R Z6288 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z512,Z4424,Z512,Z512⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5173 u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2407 63),Z5633,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u126 Z3304 126),Z6756,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4643,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5268,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2635 u52 52),(R (R Z5719 u38 38) u102 102),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3519,(R Z6973 u31 31),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R Z7649 u28 28),(R u65 Z63 65)⟩,⟨Z1092,Z4996,Z1092,Z1092⟩,⟨(R u121 Z2119 121),Z5477,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2863,Z5841,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z344 7),(R Z4163 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u76 Z2281 76),(R Z5570 u93 93),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u57 Z3022 57),Z6480,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4484,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u80 Z1649 80),Z5214,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2452 u127 127),(R (R Z5659 u38 38) u102 102),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3337,Z6835,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4716,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u99 Z1854 99),Z5286,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2694,(R (R Z5738 u38 38) u102 102),Z2694,Z2694⟩,⟨Z3593,(R Z7025 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z164,Z3860,Z7707,Z164⟩,⟨(R u7 Z1135 7),Z5014,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u122 122),(R (R (R Z5510 u38 38) u93 93) u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2905,(R Z5992 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z418 65),Z4231,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5125 u84 84),Z1384,Z1384⟩,⟨(R Z2320 u61 61),Z5594,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6548 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4537 u38 38) u102 102),Z605,Z605⟩,⟨Z1712,(R Z5232 u93 93),Z1712,Z1712⟩,⟨(R u80 Z2498 80),Z5678,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3386,Z6870,Z3386,Z3386⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4924,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1919 u102 102),(R Z5418 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2726,Z5759,Z2726,Z2726⟩,⟨Z3641,(R Z7239 u31 31),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3882,(R (R Z7757 u28 28) u52 52),(R Z269 u38 38)⟩,⟨Z1182,Z5033,Z1182,Z1182⟩,⟨(R u99 Z2226 99),(R Z5527 u93 93),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z2927,Z6188,Z2927,Z2927⟩⟩,⟨⟨(R u90 Z472 90),Z4359,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u76 Z1439 76),(R Z5149 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2351 62),Z5612,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3193 62),Z6664,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z669,Z4595,Z669,Z669⟩,⟨Z1762,Z5250,Z1762,Z1762⟩,⟨(R u121 Z2550 121),Z5698,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3447,Z6897,Z3447,Z3447⟩⟩,⟨⟨Z924,Z4956,Z924,Z924⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5438,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2769,Z5781,Z2769,Z2769⟩,⟨Z3725,(R (R Z7353 u28 28) u31 31),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R Z7364 u31 31),(R u1 Z6 1)⟩,⟨Z943,(R Z4966 u93 93),Z943,Z943⟩,⟨(R u71 Z2023 71),Z5445,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2777 62),Z5792,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4051 u84 84),(R Z7763 u28 28),(R Z296 u102 102)⟩,⟨Z1199,Z5040,Z1199,Z1199⟩,⟨Z2238,(R (R (R Z5533 u38 38) u93 93) u102 102),Z2238,Z2238⟩,⟨(R u57 Z2936 57),Z6216,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1472 u61 61),(R Z5155 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2367 62),Z5618,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3201 126),Z6708,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z679 80),Z4608,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u99 Z1794 99),Z5255,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2581 u52 52),Z5705,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3498,Z6920,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R (R Z7603 u31 31) u52 52),(R u65 Z32 65)⟩,⟨Z1056,Z4984,Z1056,Z1056⟩,⟨(R Z2079 u102 102),(R (R Z5462 u38 38) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u63 Z2833 63),Z5820,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4108,(R Z7813 u52 52),(R u71 Z326 71)⟩,⟨Z1232,(R Z5069 u84 84),Z1232,Z1232⟩,⟨Z2270,(R Z5553 u93 93),Z2270,Z2270⟩,⟨(R u121 Z2961 121),(R Z6412 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,Z4435,Z519,Z519⟩,⟨Z1606,(R Z5184 u84 84),Z1606,Z1606⟩,⟨(R u63 Z2417 63),Z5641,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3318,Z6813,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z742 71),Z4668,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,Z5273,Z1833,Z1833⟩,⟨Z2646,(R (R Z5725 u38 38) u102 102),Z2646,Z2646⟩,⟨Z3528,(R Z6990 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R Z7685 u52 52),(R u65 Z68 65)⟩,⟨(R Z1101 u18 18),(R (R Z5002 u38 38) u102 102),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2128 121),Z5484,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2875 u127 127),Z5848,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4180 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1361,(R (R Z5111 u84 84) u93 93),Z1361,Z1361⟩,⟨(R u76 Z2286 76),(R Z5578 u93 93),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u57 Z3033 57),(R Z6496 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4515 u38 38) u102 102),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u1 Z1677 1),Z5220,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2459,Z5665,Z2459,Z2459⟩,⟨Z3355,(R Z6844 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z800 80),(R Z4909 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1861,Z5294,Z1861,Z1861⟩,⟨Z2703,(R (R Z5744 u38 38) u102 102),Z2703,Z2703⟩,⟨Z3614,(R Z7044 u31 31),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3866,(R (R Z7735 u28 28) u31 31),Z194⟩,⟨(R u71 Z1158 71),Z5019,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R Z5515 u93 93),Z2189,Z2189⟩,⟨Z2912,Z6032,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5134 u84 84),Z1392,Z1392⟩,⟨Z2330,(R (R Z5600 u38 38) u102 102),Z2330,Z2330⟩,⟨(R Z3118 u122 122),(R Z6568 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z629,(R (R Z4548 u38 38) u102 102),Z629,Z629⟩,⟨(R Z1735 u38 38),Z5238,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2512 57),Z5684,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3415,Z6880,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z856 65),Z4929,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,(R Z5424 u93 93),Z1977,Z1977⟩,⟨(R Z2743 u61 61),Z5766,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3690,(R Z7260 u31 31),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R Z7576 u52 52),(R u1 Z13 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4970 u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z2053 u38 38),Z5449,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u62 Z2790 62),Z5798,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4071,(R Z7767 u28 28),(R u7 Z304 7)⟩,⟨Z1206,Z5054,Z1206,Z1206⟩,⟨Z2245,(R (R (R Z5537 u38 38) u93 93) u102 102),Z2245,Z2245⟩,⟨(R u57 Z2941 57),Z6252,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4399 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1510 62),(R Z5163 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2386 126),Z5623,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6722 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z689 80),Z4623,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u99 Z1802 99),(R (R Z5260 u38 38) u102 102),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u82 Z2590 82),(R (R Z5711 u38 38) u102 102),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3505,Z6929,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,Z7623,(R u1 Z36 1)⟩,⟨(R Z1073 u93 93),Z4988,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2083,Z5468,Z2083,Z2083⟩,⟨(R u63 Z2842 63),Z5829,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4121 u84 84),(R Z7852 u52 52),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1251 57),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2274,(R Z5560 u93 93),Z2274,Z2274⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6440,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4447,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z5190 u84 84),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨Z2431,Z5650,Z2431,Z2431⟩,⟨Z3323,Z6821,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z751 71),Z4683,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1847 99),Z5278,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u99 Z2651 99),(R (R Z5729 u38 38) u102 102),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3550,(R Z6997 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R Z7693 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1108 82),(R (R Z5006 u38 38) u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2149,Z5489,Z2149,Z2149⟩,⟨Z2881,Z5860,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z370 71),Z4195,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5116 u38 38) u84 84) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R (R Z5587 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u121 Z3048 121),Z6516,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4523 u38 38) u102 102),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1694 65),(R Z5225 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u16 16) u64 64),Z5669,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3373,(R Z6851 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z804 80),(R Z4914 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1893 u38 38),Z5299,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2714 u84 84),(R (R Z5750 u38 38) u102 102),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3618,(R Z7132 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R (R (R Z7739 u28 28) u31 31) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5024,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R Z5519 u93 93),Z2212,Z2212⟩,⟨Z2920,Z6060,Z2920,Z2920⟩⟩,⟨⟨Z440,(R (R Z4328 u38 38) u102 102),Z440,Z440⟩,⟨(R u90 Z1424 90),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2339,(R (R Z5604 u38 38) u102 102),Z2339,Z2339⟩,⟨(R Z3123 u122 122),(R Z6585 u31 31),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z647,Z4567,Z647,Z647⟩,⟨Z1752,Z5242,Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z5689,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3424,Z6889,Z3424,Z3424⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4933,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u7 Z1992 7),(R Z5429 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2755,Z5772,Z2755,Z2755⟩,⟨Z3708,(R Z7322 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7591 u28 28),(R u65 Z20 65)⟩,⟨Z976,(R Z4975 u93 93),Z976,Z976⟩,⟨Z2062,(R (R Z5454 u38 38) u102 102),Z2062,Z2062⟩,⟨(R u126 Z2807 126),Z5805,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4087,(R (R Z7774 u31 31) u52 52),(R u7 Z316 7)⟩,⟨Z1217,(R Z5061 u84 84),Z1217,Z1217⟩,⟨Z2253,(R Z5542 u93 93),Z2253,Z2253⟩,⟨(R (R u57 Z2948 57) u61 61),Z6276,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z493,(R Z4416 u93 93),Z493,Z493⟩,⟨Z1584,(R Z5168 u84 84),Z1584,Z1584⟩,⟨Z2401,Z5628,Z2401,Z2401⟩,⟨(R u126 Z3301 126),(R Z6738 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z705,Z4635,Z705,Z705⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5264 u38 38) u102 102),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2607 u122 122),(R (R Z5715 u38 38) u102 102),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3512,Z6966,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R (R Z7643 u28 28) u31 31),(R u1 Z42 1)⟩,⟨Z1078,Z4993,Z1078,Z1078⟩,⟨(R u121 Z2112 121),Z5473,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2854,Z5838,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z338 7),(R Z4140 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5098 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2278 76),(R Z5564 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6460 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4464,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u80 Z1638 80),(R (R Z5211 u38 38) u102 102),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2449,(R (R Z5656 u38 38) u102 102),Z2449,Z2449⟩,⟨Z3328,(R Z6830 u31 31),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4700,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u99 Z1851 99),Z5282,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2659 99),(R (R Z5734 u38 38) u102 102),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3579,(R Z7004 u31 31),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z160,Z3854,(R Z7701 u31 31),Z160⟩,⟨(R Z1126 u94 94),(R (R Z5010 u38 38) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,Z5500,Z2164,Z2164⟩,⟨(R (R Z2900 u52 52) u64 64),Z5980,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4211 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z5121 u84 84),Z1375,Z1375⟩,⟨(R Z2316 u61 61),Z5591,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3069 u127 127),Z6532,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z4531 u38 38) u102 102),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5229 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u80 Z2490 80),Z5674,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3382,Z6859,Z3382,Z3382⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4919 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1909,Z5307,Z1909,Z1909⟩,⟨(R Z2718 u84 84),Z5756,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3633,Z7219,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3879,(R (R Z7746 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5030,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2221,(R Z5524 u93 93),Z2221,Z2221⟩,⟨Z2924,(R Z6136 u31 31),Z2924,Z2924⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4348,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2346,Z5609,Z2346,Z2346⟩,⟨(R u62 Z3190 62),(R (R Z6596 u31 31) u52 52),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z652,Z4583,Z652,Z652⟩,⟨(R Z1759 u102 102),(R (R Z5247 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2544 121),Z5694,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3441,Z6893,Z3441,Z3441⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z4953,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5435,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2764,Z5777,Z2764,Z2764⟩,⟨Z3716,(R Z7341 u52 52),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3776,(R (R Z7595 u28 28) u52 52),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4980 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2075,(R (R Z5458 u38 38) u102 102),Z2075,Z2075⟩,⟨Z2825,Z5812,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4095,(R Z7791 u31 31),(R u71 Z321 71)⟩,⟨Z1228,(R Z5065 u84 84),Z1228,Z1228⟩,⟨(R Z2264 u12 12),(R Z5546 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z2957 121),Z6292,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4425 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5174 u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 Z2409 63),Z5634,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R u126 Z3305 126),(R Z6769 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4651,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5269,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2637 u35 35) u52 52),(R (R Z5720 u38 38) u102 102),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3521,Z6974,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3823,(R (R Z7650 u28 28) u52 52),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1097 u18 18),Z4997,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u121 Z2121 121),Z5478,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2864,Z5843,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z361 71),(R Z4167 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5107 u84 84) u93 93),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2282,(R Z5572 u93 93),Z2282,Z2282⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6484,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4488,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u80 Z1652 80),Z5215,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2453 u127 127),(R (R Z5660 u38 38) u102 102),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3339,(R (R Z6839 u28 28) u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4723,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1855,Z5289,Z1855,Z1855⟩,⟨Z2695,(R (R Z5739 u38 38) u102 102),Z2695,Z2695⟩,⟨Z3594,Z7030,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3861,Z7708,(R Z165 u12 12)⟩,⟨(R u7 Z1139 7),Z5015,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u122 122),(R Z5511 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2908,(R Z5996 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z421 65),Z4236,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1388,Z1388⟩,⟨(R Z2321 u61 61),Z5595,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6552 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4539 u38 38) u102 102),Z609,Z609⟩,⟨Z1720,(R Z5233 u93 93),Z1720,Z1720⟩,⟨(R u80 Z2500 80),Z5680,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3388,Z6874,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z849 65),Z4925,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u102 102),(R Z5419 u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2732,Z5761,Z2732,Z2732⟩,⟨Z3661,(R (R Z7248 u28 28) u31 31),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3883,(R Z7758 u28 28),(R Z270 u38 38)⟩,⟨Z1187,Z5034,Z1187,Z1187⟩,⟨(R u99 Z2230 99),(R Z5528 u93 93),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2928,Z6192,Z2928,Z2928⟩⟩,⟨⟨Z473,Z4360,Z473,Z473⟩,⟨Z1452,(R Z5150 u84 84),Z1452,Z1452⟩,⟨(R u62 Z2354 62),Z5613,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6668 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z673 u16 16),Z4596,(R Z673 u16 16),(R Z673 u16 16)⟩,⟨(R Z1763 u102 102),Z5251,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2551 121),Z5699,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3451,Z6898,Z3451,Z3451⟩⟩,⟨⟨Z926,Z4957,Z926,Z926⟩,⟨(R u71 Z2018 71),Z5439,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2770,Z5783,Z2770,Z2770⟩,⟨Z3729,(R Z7356 u28 28),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7389,(R u1 Z7 1)⟩,⟨Z954,(R Z4967 u93 93),Z954,Z954⟩,⟨Z2030,Z5446,Z2030,Z2030⟩,⟨(R u62 Z2781 62),Z5793,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z297 u102 102),Z4055,(R (R Z7764 u28 28) u52 52),(R Z297 u102 102)⟩,⟨Z1200,Z5042,Z1200,Z1200⟩,⟨Z2242,(R (R (R Z5534 u38 38) u93 93) u102 102),Z2242,Z2242⟩,⟨(R u57 Z2937 57),Z6224,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5157 u84 84),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2377 126),Z5619,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3202 126),Z6713,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z680 80),Z4611,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u99 Z1796 99),Z5256,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2582 u18 18) u52 52),(R (R Z5708 u38 38) u102 102),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3500,(R Z6922 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,Z7607,(R u65 Z33 65)⟩,⟨Z1062,Z4985,Z1062,Z1062⟩,⟨(R Z2080 u102 102),Z5465,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z2834 63),Z5821,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4111,Z7836,(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),(R Z5070 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2271,(R Z5555 u93 93),Z2271,Z2271⟩,⟨(R u121 Z2962 121),(R Z6416 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4439,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u31 31),(R Z5185 u84 84),(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R (R Z1627 u16 16) u28 28) u31 31)⟩,⟨Z2423,Z5643,Z2423,Z2423⟩,⟨Z3319,Z6814,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z745 71),Z4676,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,Z5274,Z1836,Z1836⟩,⟨(R u99 Z2647 99),(R (R Z5726 u38 38) u102 102),(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3531,(R (R Z6992 u28 28) u31 31),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3828,(R (R Z7688 u28 28) u31 31),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1102 u18 18),(R (R Z5003 u38 38) u102 102),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2131,Z5485,Z2131,Z2131⟩,⟨(R Z2876 u127 127),Z5850,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4183 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5112 u84 84) u93 93),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u76 Z2287 76),(R Z5579 u93 93),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u57 Z3034 57),(R Z6497 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4516 u38 38) u102 102),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u1 Z1678 1),(R Z5222 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2475 u64 64),Z5666,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3357,(R Z6845 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1863,Z5295,Z1863,Z1863⟩,⟨Z2704,(R (R Z5745 u38 38) u102 102),Z2704,Z2704⟩,⟨Z3615,(R Z7097 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R (R Z7736 u28 28) u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z5021,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R Z5516 u93 93),Z2196,Z2196⟩,⟨Z2913,Z6040,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z430 65),(R Z4315 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5136 u84 84),Z1393,Z1393⟩,⟨Z2332,(R (R Z5601 u38 38) u102 102),Z2332,Z2332⟩,⟨(R Z3119 u122 122),(R Z6572 u31 31),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z632,Z4556,Z632,Z632⟩,⟨Z1740,Z5239,Z1740,Z1740⟩,⟨(R u57 Z2515 57),Z5685,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3417,Z6884,Z3417,Z3417⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4930,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u7 Z1981 7),(R Z5425 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2744 u61 61),Z5768,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3691,(R Z7261 u31 31),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R Z7578 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4971 u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2054 u38 38),Z5450,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2795 u38 38),Z5799,(R Z2795 u38 38),(R Z2795 u38 38)⟩⟩,⟨⟨(R u7 Z306 7),Z4076,(R (R Z7768 u28 28) u52 52),(R u7 Z306 7)⟩,⟨Z1207,(R Z5058 u84 84),Z1207,Z1207⟩,⟨Z2247,(R (R (R Z5538 u38 38) u93 93) u102 102),Z2247,Z2247⟩,⟨(R u57 Z2945 57),(R Z6256 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,(R Z4407 u93 93),Z484,Z484⟩,⟨(R u62 Z1515 62),(R Z5165 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2390 126),Z5625,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6723,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z691 80),Z4624,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u99 Z1803 99),(R (R Z5261 u38 38) u102 102),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u82 Z2596 82),(R (R Z5712 u38 38) u102 102),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3506,(R Z6930 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,Z7624,(R u1 Z37 1)⟩,⟨(R Z1074 u93 93),Z4989,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2086 57),Z5469,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2843 63),Z5830,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z334,(R Z4123 u84 84),Z334,Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5094 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2275 76),(R Z5561 u93 93),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6444 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4455,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R Z5208 u93 93),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2438,(R (R Z5653 u38 38) u102 102),Z2438,Z2438⟩,⟨Z3324,Z6824,Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4687,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u99 Z1848 99),Z5279,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u99 Z2655 99),(R (R Z5730 u38 38) u102 102),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3572,(R (R Z6999 u28 28) u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R Z7694 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R (R Z5007 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2151,Z5492,Z2151,Z2151⟩,⟨Z2888,Z5869,Z2888,Z2888⟩⟩,⟨⟨Z387,(R Z4199 u93 93),Z387,Z387⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5117 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2299,Z5588,Z2299,Z2299⟩,⟨(R u121 Z3058 121),Z6517,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4524 u38 38) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1695 65),(R Z5226 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2484 80),Z5670,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3375,(R Z6852 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z808 80),(R Z4915 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1894 u38 38),Z5303,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2715 u84 84),Z5753,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3619,(R Z7137 u31 31),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3876,(R (R Z7740 u28 28) u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z5025,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2213 u35 35),(R (R (R Z5521 u38 38) u93 93) u102 102),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z2921,(R Z6068 u31 31),Z2921,Z2921⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4339,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u76 Z1426 76),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2342,(R (R Z5605 u38 38) u102 102),Z2342,Z2342⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6588 u31 31),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4568,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1753,Z5243,Z1753,Z1753⟩,⟨(R u121 Z2538 121),Z5690,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3425,Z6890,Z3425,Z3425⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4934,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u7 Z1993 7),Z5431,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2757,Z5774,Z2757,Z2757⟩,⟨Z3710,(R Z7333 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7592 u28 28),(R u65 Z21 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z4976 u93 93),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2064,(R (R Z5455 u38 38) u102 102),Z2064,Z2064⟩,⟨(R u126 Z2809 126),Z5807,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4088,(R Z7787 u31 31),(R u7 Z317 7)⟩,⟨Z1222,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1222,Z1222⟩,⟨Z2254,(R Z5543 u93 93),Z2254,Z2254⟩,⟨(R u121 Z2954 121),Z6281,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z505,Z4421,Z505,Z505⟩,⟨Z1585,(R Z5169 u84 84),Z1585,Z1585⟩,⟨Z2402,Z5629,Z2402,Z2402⟩,⟨(R u126 Z3302 126),Z6744,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4636,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5265 u38 38) u102 102),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2613,(R (R Z5717 u38 38) u102 102),Z2613,Z2613⟩,⟨Z3515,(R Z6969 u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3808,(R Z7647 u28 28),(R u1 Z44 1)⟩,⟨Z1079,Z4994,Z1079,Z1079⟩,⟨(R u121 Z2115 121),Z5474,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2855,Z5839,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z340 7),(R Z4151 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5100 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,(R Z5566 u93 93),Z2279,Z2279⟩,⟨(R u57 Z3020 57),Z6472,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4471 u38 38) u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u80 Z1640 80),Z5212,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2450 u127 127),(R (R Z5657 u38 38) u102 102),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3333,Z6831,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4704,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u99 Z1852 99),Z5283,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2661,(R (R Z5735 u38 38) u102 102),Z2661,Z2661⟩,⟨Z3589,(R Z7005 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3858,(R Z7702 u31 31),(R Z162 u12 12)⟩,⟨Z1129,Z5012,Z1129,Z1129⟩,⟨Z2177,Z5504,Z2177,Z2177⟩,⟨(R (R Z2903 u52 52) u64 64),Z5984,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4212 u38 38) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1377,(R Z5122 u84 84),Z1377,Z1377⟩,⟨(R Z2318 u61 61),Z5592,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3071,(R (R Z6533 u28 28) u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4532 u38 38) u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1703 65),(R Z5230 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2493 80),Z5676,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3384,Z6860,Z3384,Z3384⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4922,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1911,Z5308,Z1911,Z1911⟩,⟨Z2719,Z5757,Z2719,Z2719⟩,⟨Z3635,Z7222,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z247,Z3880,(R Z7747 u28 28),Z247⟩,⟨(R u71 Z1175 71),Z5031,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 Z2223 99),(R Z5525 u93 93),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2925,Z6172,Z2925,Z2925⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4352,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 Z1433 90),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2347,Z5610,Z2347,Z2347⟩,⟨(R u62 Z3191 62),(R Z6600 u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z657,Z4584,Z657,Z657⟩,⟨(R Z1760 u102 102),Z5248,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2547 121),Z5695,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3443,Z6895,Z3443,Z3443⟩⟩,⟨⟨Z917,Z4954,Z917,Z917⟩,⟨(R u71 Z2012 71),Z5436,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2766,Z5779,Z2766,Z2766⟩,⟨Z3719,Z7342,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3778,(R Z7596 u28 28),(R u65 Z29 65)⟩,⟨Z1032,Z4981,Z1032,Z1032⟩,⟨Z2076,(R (R Z5459 u38 38) u102 102),Z2076,Z2076⟩,⟨Z2826,Z5814,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),Z4099,(R (R Z7792 u31 31) u52 52),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R Z5066 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2266 u12 12),(R Z5548 u93 93),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z2958 121),Z6404,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4427 u38 38) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5176 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u63 Z2411 63),Z5636,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨(R u126 Z3306 126),Z6775,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4659,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1818,Z5270,Z1818,Z1818⟩,⟨(R u99 Z2642 99),(R (R Z5721 u38 38) u102 102),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3522,Z6976,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R Z7651 u28 28),(R u65 Z65 65)⟩,⟨(R Z1098 u18 18),Z4998,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u121 Z2123 121),Z5479,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2872 u127 127),Z5844,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4168 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5108 u84 84) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2283 76),(R Z5574 u93 93),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6488 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4492,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1654 u94 94),Z5217,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2454,(R (R Z5661 u38 38) u102 102),Z2454,Z2454⟩,⟨Z3351,(R Z6840 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4904 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1856,Z5290,Z1856,Z1856⟩,⟨Z2697,(R (R Z5740 u38 38) u102 102),Z2697,Z2697⟩,⟨Z3595,Z7033,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3862,Z7723,(R Z166 u12 12)⟩,⟨(R u7 Z1141 7),Z5016,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u122 122),(R Z5512 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2909,Z6008,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z422 65),Z4239,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z5128 u84 84),Z1389,Z1389⟩,⟨Z2323,Z5596,Z2323,Z2323⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6560 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4540 u38 38) u102 102),Z615,Z615⟩,⟨Z1726,Z5235,Z1726,Z1726⟩,⟨Z2501,Z5681,Z2501,Z2501⟩,⟨Z3390,(R Z6876 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4926 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1921 u102 102),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2735,Z5762,Z2735,Z2735⟩,⟨Z3663,(R Z7252 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z290,Z3884,(R Z7759 u28 28),Z290⟩,⟨Z1193,Z5036,Z1193,Z1193⟩,⟨(R u99 Z2232 99),(R Z5529 u93 93),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2929,(R Z6196 u28 28),Z2929,Z2929⟩⟩,⟨⟨(R u90 Z476 90),Z4364,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5151 u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u62 Z2358 62),Z5614,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3195 126),Z6672,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z675 u16 16),Z4599,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R Z1764 u102 102),Z5252,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2556,Z5700,Z2556,Z2556⟩,⟨Z3452,(R Z6899 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z938,Z4958,Z938,Z938⟩,⟨(R u71 Z2019 71),Z5441,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2771,Z5784,Z2771,Z2771⟩,⟨Z3732,(R Z7357 u28 28),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3741,Z7396,(R u1 Z10 1)⟩,⟨Z958,(R (R (R Z4968 u38 38) u93 93) u102 102),Z958,Z958⟩,⟨Z2047,Z5447,Z2047,Z2047⟩,⟨(R u62 Z2783 62),Z5794,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4064,(R Z7765 u28 28),(R Z298 u102 102)⟩,⟨Z1203,Z5043,Z1203,Z1203⟩,⟨Z2243,(R (R (R Z5535 u38 38) u93 93) u102 102),Z2243,Z2243⟩,⟨(R u57 Z2939 57),Z6244,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4391 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 Z1504 62),(R Z5158 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2380 126),Z5620,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3207 126),Z6719,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z682 80),Z4615,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u99 Z1797 99),(R (R Z5258 u38 38) u102 102),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2584 u18 18) u52 52),(R (R Z5709 u38 38) u102 102),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3501,(R Z6923 u31 31),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3787,Z7608,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1070 u93 93),Z4986,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2081,Z5466,Z2081,Z2081⟩,⟨(R u63 Z2836 63),Z5823,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4115,(R Z7840 u52 52),(R u71 Z331 71)⟩,⟨(R Z1234 u84 84),(R Z5071 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2272 76),(R Z5556 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z2963 121),Z6428,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4440,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5187 u84 84),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2428,Z5644,Z2428,Z2428⟩,⟨Z3320,Z6815,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z746 71),Z4679,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1845 99),Z5275,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2648,(R (R Z5727 u38 38) u102 102),Z2648,Z2648⟩,⟨Z3545,(R Z6995 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R Z7689 u28 28),(R u65 Z70 65)⟩,⟨(R u82 Z1103 82),(R (R Z5004 u38 38) u102 102),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2136,Z5486,Z2136,Z2136⟩,⟨(R Z2877 u127 127),Z5854,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4184 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5113 u84 84) u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u76 Z2288 76),(R Z5581 u93 93),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u121 Z3046 121),(R Z6500 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4519 u38 38) u102 102),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5223 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2477 u16 16) u64 64),Z5667,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3359,(R (R Z6846 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z4911 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1870,Z5296,Z1870,Z1870⟩,⟨Z2706,(R (R Z5747 u38 38) u102 102),Z2706,Z2706⟩,⟨Z3616,(R Z7105 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3873,(R (R Z7737 u28 28) u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z5022,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2202,(R Z5517 u93 93),Z2202,Z2202⟩,⟨Z2914,Z6052,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z431 65),Z4319,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1421 90),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2334,(R (R Z5602 u38 38) u102 102),Z2334,Z2334⟩,⟨(R Z3120 u122 122),(R Z6580 u31 31),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z638,Z4560,Z638,Z638⟩,⟨Z1741,Z5240,Z1741,Z1741⟩,⟨(R u57 Z2516 57),Z5687,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3420,Z6885,Z3420,Z3420⟩⟩,⟨⟨(R u82 Z897 82),Z4931,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u7 Z1986 7),(R Z5427 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2745 u61 61),Z5770,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3696,Z7266,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R (R Z7588 u28 28) u31 31),(R u1 Z17 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4972 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2055,Z5451,Z2055,Z2055⟩,⟨(R u126 Z2800 126),Z5800,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4080 u38 38) u102 102),(R Z7772 u31 31),(R u7 Z314 7)⟩,⟨Z1210,(R (R Z5059 u84 84) u93 93),Z1210,Z1210⟩,⟨Z2248,(R (R (R Z5539 u38 38) u93 93) u102 102),Z2248,Z2248⟩,⟨(R u57 Z2946 57),(R Z6260 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4411 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1516 62),(R Z5166 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2393 126),Z5626,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6726,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z693 80),Z4627,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u99 Z1805 99),(R (R Z5262 u38 38) u102 102),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u82 Z2599 82),(R (R Z5713 u38 38) u102 102),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3509,(R Z6961 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R Z7628 u52 52),(R u1 Z39 1)⟩,⟨(R Z1075 u93 93),(R (R Z4991 u38 38) u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2089 57),Z5470,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2848,Z5832,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),(R Z4124 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5096 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2276,(R Z5562 u93 93),Z2276,Z2276⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6452,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z535,Z4459,Z535,Z535⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5209,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2440,(R (R Z5654 u38 38) u102 102),Z2440,Z2440⟩,⟨Z3325,Z6825,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z787 80),Z4688,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u99 Z1849 99),Z5280,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u99 Z2656 99),(R (R Z5732 u38 38) u102 102),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3574,(R Z7000 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1114 82),(R (R Z5008 u38 38) u102 102),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2157,Z5496,Z2157,Z2157⟩,⟨Z2894,(R Z5918 u31 31),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z389 1),Z4203,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5119 u84 84),Z1372,Z1372⟩,⟨Z2308,Z5589,Z2308,Z2308⟩,⟨(R u121 Z3059 121),Z6524,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4527 u38 38) u102 102),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5227 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u80 Z2487 80),Z5672,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3376,(R Z6853 u31 31),Z3376,Z3376⟩⟩,⟨⟨Z811,(R Z4917 u84 84),Z811,Z811⟩,⟨(R Z1895 u38 38),Z5304,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2716 u84 84),Z5754,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3620,Z7175,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3877,(R Z7743 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z5027,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 Z2217 99),(R Z5522 u93 93),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2922,Z6080,Z2922,Z2922⟩⟩,⟨⟨(R Z462 u12 12),Z4343,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1427,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1427,Z1427⟩,⟨Z2344,(R (R Z5606 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6592 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4575,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1754,Z5244,Z1754,Z1754⟩,⟨(R u121 Z2541 121),Z5691,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3427,(R Z6891 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u82 Z909 82),Z4935,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u7 Z1997 7),(R (R Z5432 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2758,Z5775,Z2758,Z2758⟩,⟨Z3712,(R Z7334 u31 31),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7593 u28 28),(R u65 Z22 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z4977 u93 93),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2073,(R (R Z5456 u38 38) u102 102),Z2073,Z2073⟩,⟨(R u126 Z2813 126),Z5809,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4091,(R Z7788 u31 31),(R u71 Z318 71)⟩,⟨Z1223,(R Z5063 u84 84),Z1223,Z1223⟩,⟨Z2256,(R Z5544 u93 93),Z2256,Z2256⟩,⟨(R u121 Z2955 121),Z6284,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z509,Z4423,Z509,Z509⟩,⟨(R Z1600 u93 93),(R Z5172 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u63 Z2404 63),Z5632,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u126 Z3303 126),(R Z6755 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4639,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5266 u38 38) u102 102),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2634 u35 35) u52 52),(R (R Z5718 u38 38) u102 102),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3517,(R Z6972 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3809,(R Z7648 u28 28),(R u65 Z62 65)⟩,⟨Z1080,Z4995,Z1080,Z1080⟩,⟨(R u121 Z2117 121),Z5475,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2858,Z5840,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z341 7),(R Z4159 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5102 u84 84) u93 93),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2280,(R Z5568 u93 93),Z2280,Z2280⟩,⟨(R u57 Z3021 57),Z6476,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4476,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u80 Z1642 80),Z5213,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2451 u127 127),(R (R Z5658 u38 38) u102 102),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3335,Z6834,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z794 80),Z4711,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u99 Z1853 99),Z5285,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2693,(R (R Z5736 u38 38) u102 102),Z2693,Z2693⟩,⟨Z3591,(R Z7006 u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3859,(R (R Z7703 u31 31) u52 52),(R Z163 u12 12)⟩,⟨(R u7 Z1132 7),Z5013,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,(R Z5509 u93 93),Z2180,Z2180⟩,⟨(R (R Z2904 u52 52) u64 64),Z5988,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4227,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,(R Z5123 u84 84),Z1379,Z1379⟩,⟨(R Z2319 u61 61),Z5593,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6536 u28 28) u31 31),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4535 u38 38) u102 102),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5231 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2495 80),Z5677,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3385,(R Z6861 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4923 u93 93),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1914,Z5310,Z1914,Z1914⟩,⟨Z2723,Z5758,Z2723,Z2723⟩,⟨Z3639,(R Z7238 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z268,Z3881,(R Z7756 u28 28),Z268⟩,⟨Z1177,Z5032,Z1177,Z1177⟩,⟨(R u99 Z2224 99),(R Z5526 u93 93),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2926,Z6184,Z2926,Z2926⟩⟩,⟨⟨(R u76 Z470 76),Z4356,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5148 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2348,Z5611,Z2348,Z2348⟩,⟨(R u62 Z3192 62),Z6656,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z658,Z4592,Z658,Z658⟩,⟨(R Z1761 u102 102),Z5249,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2548 121),Z5696,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3446,Z6896,Z3446,Z3446⟩⟩,⟨⟨Z919,(R (R Z4955 u38 38) u102 102),Z919,Z919⟩,⟨(R u71 Z2013 71),Z5437,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2767,Z5780,Z2767,Z2767⟩,⟨Z3722,Z7350,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3780,(R Z7601 u31 31),(R u65 Z30 65)⟩,⟨Z1046,Z4982,Z1046,Z1046⟩,⟨(R Z2077 u102 102),(R (R Z5460 u38 38) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u63 Z2827 63),Z5817,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4100,(R (R Z7794 u31 31) u52 52),(R u71 Z324 71)⟩,⟨(R Z1230 u84 84),(R Z5067 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2267 u12 12),(R Z5549 u93 93),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z2959 121),Z6408,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4428 u38 38) u102 102),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1604 u127 127),(R Z5178 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2413 63),Z5638,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R Z3315 u127 127),(R Z6808 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4663,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1829,Z5271,Z1829,Z1829⟩,⟨Z2643,(R (R Z5722 u38 38) u102 102),Z2643,Z2643⟩,⟨Z3524,Z6978,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R Z7656 u31 31),(R u65 Z66 65)⟩,⟨(R Z1099 u18 18),Z4999,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u121 Z2125 121),Z5482,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2873 u127 127),Z5845,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4172 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R (R Z5109 u84 84) u93 93),Z1341,Z1341⟩,⟨(R u76 Z2284 76),(R Z5575 u93 93),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6492,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z581 76),Z4500,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1659,Z5218,Z1659,Z1659⟩,⟨Z2455,Z5663,Z2455,Z2455⟩,⟨Z3352,(R Z6842 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4907 u84 84) u93 93),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1858,Z5292,Z1858,Z1858⟩,⟨Z2698,(R (R Z5741 u38 38) u102 102),Z2698,Z2698⟩,⟨Z3596,(R Z7036 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3863,(R Z7725 u52 52),(R u76 Z185 76)⟩,⟨(R u7 Z1145 7),Z5017,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2187 u122 122),(R Z5513 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2910,Z6016,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z424 65),Z4240,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5129 u84 84),Z1390,Z1390⟩,⟨Z2325,(R (R Z5598 u38 38) u102 102),Z2325,Z2325⟩,⟨Z3114,(R (R Z6564 u28 28) u52 52),Z3114,Z3114⟩⟩,⟨⟨Z621,(R (R Z4543 u38 38) u102 102),Z621,Z621⟩,⟨Z1732,(R (R Z5236 u38 38) u102 102),Z1732,Z1732⟩,⟨Z2507,Z5682,Z2507,Z2507⟩,⟨Z3412,Z6878,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z853 65),Z4927,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1922 u102 102),(R Z5422 u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2740 u61 61),Z5763,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3665,(R (R Z7255 u28 28) u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z294,Z3885,(R (R Z7761 u28 28) u52 52),Z294⟩,⟨Z1195,Z5037,Z1195,Z1195⟩,⟨(R u99 Z2233 99),(R Z5530 u93 93),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2930,(R Z6200 u31 31),Z2930,Z2930⟩⟩,⟨⟨(R u76 Z477 76),(R Z4371 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5152 u84 84),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u62 Z2360 62),Z5615,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3197 126),Z6680,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z676 u16 16),Z4600,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u99 Z1792 99),Z5253,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2560,Z5702,Z2560,Z2560⟩,⟨Z3456,Z6900,Z3456,Z3456⟩⟩,⟨⟨Z940,Z4959,Z940,Z940⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5443 u38 38) u102 102),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2772,Z5786,Z2772,Z2772⟩,⟨Z3733,(R Z7359 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34890 ok34890)
