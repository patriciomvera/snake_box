import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33801 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 128104984289447) (lf 128654404042796) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449747535) (lf 7231790286609372577804) (lf 7449747535) (lf 7449747535)) (lf 1080994218401956012)) (node (node (lf 1216014783430770704) (lf 128654940913716) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 91880723694654925561987088) (lf 8486466143189543338036) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406036) (lf 8191264186018032074788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121147495)) (node (node (lf 118209782145171) (lf 8264916049926136627228) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362526773) (lf 8633995066380284166208) (lf 4362526773) (lf 4362526773)) (lf 794719) (lf 3227927)) (node (node (lf 15235080355) (lf 7822230227550390878248) (lf 15235080355) (lf 15235080355)) (node (lf 5704818755) (lf 8486511197877514797142) (lf 5704818755) (lf 5704818755)) (lf 108203214782563847118798886) (lf 3293515))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783114616866) (lf 8486511174787770613804) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 16040845519) (lf 7969876222341210996748) (lf 16040845519) (lf 16040845519)) (lf 131957436268750)) (node (node (lf 11879456909) (lf 117660629778496) (lf 11879456909) (lf 11879456909)) (node (lf 1080961228892078224) (lf 7822284278442500816950) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804250415303) (lf 8560199068592405823526) (lf 135804250415303) (lf 135804250415303)) (lf 8121147481)) (node (node (lf 10478020867438799962124) (lf 7084369465202851627036) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12752142506) (lf 8855491103254022799424) (lf 12752142506) (lf 12752142506)) (lf 1843297) (lf 3195173)) (node (node (lf 99517413499013) (lf 9150449844055423057960) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229559387799623) (lf 1103463281961631756) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 135805189808295) (lf 3359063))) (node (node (node (lf 1188972292932182020) (lf 94569274638376) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11068316686594672508940) (lf 9150404814656219037748) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 132506252353681) (lf 7969930269934786052116) (lf 132506252353681) (lf 132506252353681)) (lf 132507057856721)) (node (node (lf 12013707411) (lf 136353133035596) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 8265060179407863906358) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 8560289153779092930622) (lf 1777753) (lf 1777753)) (lf 210014640652382)) (node (node (lf 4228128799) (lf 136349911810076) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 131955757547606) (lf 1581121) (lf 1581121)) (lf 123709622460577) (lf 3522861)) (node (node (lf 127005875314855) (lf 7527082324569524437036) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206375243971) (lf 7231871349203642138632) (lf 129206375243971) (lf 129206375243971)) (lf 136905372803303) (lf 3457381))) (node (node (node (lf 112710479126669) (lf 112161729380396) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 131953475846196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 963886882651390098) (lf 8560262112390119358490) (lf 963886882651390098) (lf 963886882651390098)) (lf 2023669)) (node (node (lf 117108525670533) (lf 136354877866086) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309031) (lf 8634112154473037873206) (lf 4228309031) (lf 4228309031)) (lf 6375956507) (lf 3227913)) (node (node (lf 123708011454609) (lf 8855491083462813499420) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 8634085144969901506636) (lf 4765294659) (lf 4765294659)) (lf 6644342821) (lf 3277119)) (node (node (lf 7046766631) (lf 8855256905078282829868) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301387) (lf 8560199052099731406856) (lf 121510062301387) (lf 121510062301387)) (lf 130307900137643) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 128104447385737) (lf 8265060173910305767468) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989319) (lf 7969660049559096819724) (lf 6375989319) (lf 6375989319)) (lf 7584211047)) (node (node (lf 1140957193) (lf 1490998) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766697) (lf 8486511179185817124916) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 8781650068370359042084) (lf 1761367) (lf 1761367)) (lf 974935)) (node (node (lf 14362787991) (lf 9150359765465805717532) (lf 14362787991) (lf 14362787991)) (node (lf 8120705079) (lf 8486457142587358347328) (lf 8120705079) (lf 8120705079)) (lf 53332690001951) (lf 3195163)) (node (node (lf 3557072931) (lf 8855247895680004816936) (lf 3557072931) (lf 3557072931)) (node (lf 117111747289283) (lf 8634112172065223917654) (lf 117111747289283) (lf 117111747289283)) (lf 135805726957799) (lf 3457357))) (node (node (node (lf 9463472261) (lf 98966515908636) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 9150620983040286703660) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192781) (lf 7969714097152671875092) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489)) (node (node (lf 14026940553) (lf 131954281152576) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 8633941017687197483062) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 8560262118987189125158) (lf 122609976631447) (lf 122609976631447)) (lf 1121531563521933528)) (node (node (lf 86322065875085) (lf 105563585773596) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575925) (lf 123158993305676) (lf 4362575925) (lf 4362575925)) (lf 53332287299617) (lf 3227943)) (node (node (lf 810740302977712260) (lf 126455112319016) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023044291) (lf 7231754255613330292744) (lf 127008023044291) (lf 127008023044291)) (lf 9076843046387410583718) (lf 3391835))) (node (node (node (lf 145138219352073) (lf 1376296) (lf 145138219352073) (lf 145138219352073)) (node (lf 97318390292621) (lf 7896071253637961613364) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670224) (lf 7231862349700968775702) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1085498367919587536)) (node (node (lf 14161207443) (lf 128657088397396) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834773) (lf 8265096208204882935862) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769429) (lf 8560262135479863541828) (lf 66526963769429) (lf 66526963769429)) (lf 3162371)) (node (node (lf 6375596059) (lf 9150503880653881835548) (lf 6375596059) (lf 6375596059)) (node (lf 4362592289) (lf 136354475212896) (lf 4362592289) (lf 4362592289)) (lf 1013431976446263456) (lf 3260721)) (node (node (lf 1035927981128999074) (lf 8486313016404165951532) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128656686547147) (lf 7969741112153366380552) (lf 128656686547147) (lf 128656686547147)) (lf 136355549880550) (lf 3457383))) (node (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 8265060178308352278580) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 7969849211738563002400) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2023651)) (node (node (lf 954848892909928580) (lf 6346436651858344083484) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 9150666024534118629430) (lf 105015642841255) (lf 105015642841255)) (lf 190221820444698) (lf 3244301)) (node (node (lf 1008911880453062800) (lf 6715389554328785485864) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6644359235) (lf 8265105231896812109908) (lf 6644359235) (lf 6644359235)) (lf 195719646969892) (lf 3522881)) (node (node (lf 57727649128485) (lf 7822284272944942678060) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 8781623031379431981064) (lf 130306155323589) (lf 130306155323589)) (lf 129207851638955) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 8560081976655523119240) (lf 8265096202707324796972) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027448519) (lf 8191029985643268849676) (lf 14027448519) (lf 14027448519)) (lf 7449960495)) (node (node (lf 2214731785) (lf 123157516910646) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 8634112153373526245428) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 7969786164642314584102) (lf 52232641372183) (lf 52232641372183)) (lf 16712130775)) (node (node (lf 10537361555) (lf 7527082315773431414812) (lf 10537361555) (lf 10537361555)) (node (lf 8120606761) (lf 8265105220901695832128) (lf 8120606761) (lf 8120606761)) (lf 778319) (lf 3375389)) (node (node (lf 3557072901) (lf 7822239234749645635624) (lf 3557072901) (lf 3557072901)) (node (lf 116561454579844) (lf 9150639020528540401750) (lf 116561454579844) (lf 116561454579844)) (lf 135805324288167) (lf 3244369))) (node (node (node (lf 10000375941) (lf 112160655638556) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 100067638165556) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 7674584206371291693076) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1657386792662138960)) (node (node (lf 7674638256168252833928) (lf 1753174) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482931) (lf 117659958689846) (lf 1482931) (lf 1482931)) (node (lf 135804653068439) (lf 8191327239711350259754) (lf 135804653068439) (lf 135804653068439)) (lf 136905574121688)) (node (node (lf 121506572181645) (lf 8486367050803601473564) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 123159530176596) (lf 4094074909) (lf 4094074909)) (lf 1585320401054597152) (lf 3162411)) (node (node (lf 56628540153895) (lf 7896161319033439420456) (lf 56628540153895) (lf 56628540153895)) (node (lf 126458200121538) (lf 6124994647185017716744) (lf 126458200121538) (lf 126458200121538)) (lf 7584161895) (lf 3318163))) (node (node (node (lf 11275411588) (lf 123156577386536) (lf 11275411588) (lf 11275411588)) (node (lf 97318390243469) (lf 8855301945472603127860) (lf 97318390243469) (lf 97318390243469)) (node (lf 696403) (lf 8560036930209727168534) (lf 696403) (lf 696403)) (lf 1085497268139327664)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 9150539923744552026166) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930391) (lf 8781623070961850581072) (lf 136904298930391) (lf 136904298930391)) (lf 3252619)) (node (node (lf 1318945) (lf 9150539909450900865052) (lf 1318945) (lf 1318945)) (node (lf 11806208975238779502624) (lf 131957099724906) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 876643) (lf 3424565)) (node (node (lf 26940786663461) (lf 7084369473998944649260) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 8560054936911655288840) (lf 44535388921925) (lf 44535388921925)) (lf 136355549880488) (lf 3391851))) (node (node (node (lf 918828892453732493) (lf 100067638165556) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228243495) (lf 9150503893848021368884) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 8191102056431446442020) (lf 119311307530437) (lf 119311307530437)) (lf 1859763)) (node (node (lf 954862087519248516) (lf 8633832917002489233436) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505322663) (lf 123158187999296) (lf 135802505322663) (lf 135802505322663)) (lf 15101305037) (lf 3244303)) (node (node (lf 2885984291) (lf 7895981175048344272936) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 8634085149367948017748) (lf 15235326147) (lf 15235326147)) (lf 61029942616135) (lf 3162439)) (node (node (lf 3288670217) (lf 8633941012189639344172) (lf 3288670217) (lf 3288670217)) (node (lf 8707800064226900869260) (lf 5534689831825006821388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1062978719843958954) (lf 3424627)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 8560027917512914272268) (lf 14966972619) (lf 14966972619)) (lf 132507192058063)) (node (node (lf 5436088337) (lf 136351656640566) (lf 5436088337) (lf 5436088337)) (node (lf 132503030800529) (lf 9150639001836842729524) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441748119) (lf 8191237165519779430438) (lf 119311441748119) (lf 119311441748119)) (lf 16577650871)) (node (node (lf 33537051025429) (lf 8486313007608072929308) (lf 33537051025429) (lf 33537051025429)) (node (lf 1405189058732654632) (lf 8486511185782886891584) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 15034212566) (lf 3244321)) (node (node (lf 99517413499043) (lf 7822284270745919422504) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687883331) (lf 9150639026026098540640) (lf 56630687883331) (lf 56630687883331)) (lf 127008828350631) (lf 3391829))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898317) (lf 8264961099116549947444) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353743) (lf 7231979442191768993812) (lf 132506252353743) (lf 132506252353743)) (lf 132507192107241)) (node (node (lf 1812127763) (lf 1966192) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 131953610063926) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 8560262124484747264048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1941725)) (node (node (lf 990878240020267148) (lf 117658213859356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 136353669906516) (lf 4362592287) (lf 4362592287)) (lf 123710025113761) (lf 3326251)) (node (node (lf 10847144912192706764834) (lf 9150638995239772962856) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7181279307) (lf 8191093033839028895752) (lf 7181279307) (lf 7181279307)) (lf 8121098345) (lf 3514795))) (node (node (node (lf 42333143932933) (lf 98967589650476) (lf 42333143932933) (lf 42333143932933)) (node (lf 792728653582860428) (lf 117659824472116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 8191327228716233981974) (lf 14295916739) (lf 14295916739)) (lf 811091)) (node (node (lf 99516339626131) (lf 128657893703776) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751380) (lf 9150548930943806783542) (lf 134152566751380) (lf 134152566751380)) (lf 136354006221012) (lf 3482023)) (node (node (lf 10625756967207516225552) (lf 8855446047466539712540) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953567392) (lf 8486466156383682871372) (lf 12953567392) (lf 12953567392)) (lf 15504007331) (lf 3277113)) (node (node (lf 3288670247) (lf 7896026213243641315372) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104516) (lf 7674728314962298044424) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1630363545429098538) (lf 3162479))) (node (node (node (lf 647185) (lf 116560312827956) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 8634031088580233429044) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237781) (lf 8191237164420267802660) (lf 121510599237781) (lf 121510599237781)) (lf 2007253)) (node (node (lf 1252047977422446610) (lf 7084324429206577840156) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1107989974220161190) (lf 136352327729216) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14832738461) (lf 3522835)) (node (node (lf 12013838499) (lf 9150359772062875484200) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 9150621005030519259220) (lf 14161633475) (lf 14161633475)) (lf 65428391780423) (lf 3293511)) (node (node (lf 97318121824421) (lf 116559775957036) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 6124985642184786214924) (lf 1695823) (lf 1695823)) (lf 15906726061) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 128104447402121) (lf 136350985551916) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214727) (lf 7305577262904345001996) (lf 5302214727) (lf 5302214727)) (lf 1957999)) (node (node (lf 1695889) (lf 131953475846196) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 8634040095779488186420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9002984002601856041108) (lf 7969930278730879074340) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147479)) (node (node (lf 12215050386) (lf 8486276978811053899804) (lf 12215050386) (lf 12215050386)) (node (lf 3691421737) (lf 9150503900445091135552) (lf 3691421737) (lf 3691421737)) (lf 6510338079) (lf 3277079)) (node (node (lf 12013887651) (lf 8264952085320225423400) (lf 12013887651) (lf 12013887651)) (node (lf 5704884293) (lf 8634085150467459645526) (lf 5704884293) (lf 5704884293)) (lf 131407277777123) (lf 3375437))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966160048171) (lf 8634085127377715462188) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8781650092566125297862) (lf 8191327223218675843084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 131957436235982)) (node (node (lf 14026940557) (lf 123158187999296) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564863632) (lf 7896071254737473241142) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311441649815) (lf 8191291208715307974694) (lf 119311441649815) (lf 119311441649815)) (lf 8121032793)) (node (node (lf 10478020865789331144716) (lf 100066027552796) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12752142490) (lf 9150639008433912496192) (lf 12752142490) (lf 12752142490)) (lf 53332690018385) (lf 3227941)) (node (node (lf 6641602578041397330052) (lf 112161460944936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504854511682) (lf 1103512765488545886) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9076870068535266394310) (lf 3408215))) (node (node (node (lf 145136608681988) (lf 98967321215016) (lf 145136608681988) (lf 145136608681988)) (node (lf 11068316684945203691532) (lf 105565196386356) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1080987069898670284) (lf 8191327227616722354196) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507057856689)) (node (node (lf 14161191059) (lf 117661971955796) (lf 14161191059) (lf 14161191059)) (node (lf 4094074931) (lf 8633995060882726027318) (lf 4094074931) (lf 4094074931)) (node (lf 53332287348821) (lf 8781650082664010203198) (lf 53332287348821) (lf 53332287348821)) (lf 210014640652350)) (node (node (lf 6375612447) (lf 8486421093999130017820) (lf 6375612447) (lf 6375612447)) (node (lf 4362592317) (lf 136353804124246) (lf 4362592317) (lf 4362592317)) (lf 1013431976714764496) (lf 3178801)) (node (node (lf 127005875298467) (lf 7822230229749414133804) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509461699) (lf 7305658325498614562824) (lf 129206509461699) (lf 129206509461699)) (lf 132506789404841) (lf 3506533))) (node (node (node (lf 112711552868493) (lf 116559775957036) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 136351522422836) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 7010510433512864399392) (lf 1744981) (lf 1744981)) (lf 2007267)) (node (node (lf 117110136348821) (lf 131957099724906) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309015) (lf 9150620988537844842550) (lf 4228309015) (lf 4228309015)) (lf 5570650139) (lf 3260681)) (node (node (lf 105563922071696) (lf 9150638988642703196188) (lf 105563922071696) (lf 105563922071696)) (node (lf 5033730115) (lf 9150593979034708475980) (lf 5033730115) (lf 5033730115)) (lf 7046996005) (lf 3309887)) (node (node (lf 57727112241161) (lf 9150404810258172526636) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849541) (lf 7969930263337716285448) (lf 121509793849541) (lf 121509793849541)) (lf 131407411962059) (lf 3375473)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 128104984289417) (lf 8486421102795223040044) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449731143) (lf 8191020978444014092300) (lf 7449731143) (lf 7449731143)) (lf 7584211023)) (node (node (lf 2214731789) (lf 112162400469046) (lf 2214731789) (lf 2214731789)) (node (lf 97318390276241) (lf 8634085131775761973300) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232775721031) (lf 8191120071929467584550) (lf 52232775721031) (lf 52232775721031)) (lf 974903)) (node (node (lf 117659959222418) (lf 6715425576528734748700) (lf 117659959222418) (lf 117659959222418)) (node (lf 8120623145) (lf 8634031095177303195712) (lf 8120623145) (lf 8120623145)) (lf 6510338127) (lf 3244315)) (node (node (lf 3020234789) (lf 9150395800859894513704) (lf 3020234789) (lf 3020234789)) (node (lf 117111747289221) (lf 8855473100950141190230) (lf 117111747289221) (lf 117111747289221)) (lf 131407277777095) (lf 3490125))) (node (node (node (lf 10000343173) (lf 100066027552796) (lf 10000343173) (lf 10000343173)) (node (lf 15771984035) (lf 9150638997438796218412) (lf 15771984035) (lf 15771984035)) (node (lf 62128917192721) (lf 6493992585651732906004) (lf 62128917192721) (lf 62128917192721)) (lf 62129856913457)) (node (node (lf 11879587985) (lf 136352327729216) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 8855301946572114755638) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 8560289140584953397286) (lf 118211661586583) (lf 118211661586583)) (lf 136905708437736)) (node (node (lf 121506572230805) (lf 7822284264148849655836) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575917) (lf 126457528238156) (lf 4362575917) (lf 4362575917)) (lf 1585320401457315920) (lf 3260711)) (node (node (lf 810742502000967812) (lf 128654135607336) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023109831) (lf 7453115184498247565320) (lf 127008023109831) (lf 127008023109831)) (lf 9076870068535266164902) (lf 3440987))) (node (node (node (lf 92368641532036) (lf 112161460944936) (lf 92368641532036) (lf 92368641532036)) (node (lf 130304007577771) (lf 8265006135112823734324) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898653840) (lf 7969732112650693017622) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1085498367919587504)) (node (node (lf 12013756563) (lf 131955623329876) (lf 12013756563) (lf 12013756563)) (node (lf 4094074917) (lf 8486457137089800208438) (lf 4094074917) (lf 4094074917)) (node (lf 1549304248956297302) (lf 8781695121958818873412) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3187075)) (node (node (lf 4228112407) (lf 8265096193911231774748) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 128658296356966) (lf 35738356162593) (lf 35738356162593)) (lf 1013430876934635680) (lf 3309873)) (node (node (lf 126456052383911) (lf 8633886968994110799916) (lf 126456052383911) (lf 126456052383911)) (node (lf 128656552321218) (lf 8191102041038283653128) (lf 128656552321218) (lf 128656552321218)) (lf 131957033582760) (lf 3228009))) (node (node (node (lf 774704907479523460) (lf 128654404042796) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3154468903) (lf 8486421107193269551156) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 8560262115688654241824) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2023635)) (node (node (lf 954862087519248530) (lf 6641584557038233780252) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642841239) (lf 112163071557696) (lf 105015642841239) (lf 105015642841239)) (lf 190221015138330) (lf 3293453)) (node (node (lf 123158188531856) (lf 7084324435803647606824) (lf 123158188531856) (lf 123158188531856)) (node (lf 13356277955) (lf 8634040113371674230868) (lf 13356277955) (lf 13356277955)) (lf 195720049623076) (lf 3547567)) (node (node (lf 2751766537) (lf 7896071249239915102252) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323533) (lf 8560289124092278980616) (lf 130306155323533) (lf 130306155323533)) (lf 1071986469458690250) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 8486457131592242069548) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966989007) (lf 7231862344203410636812) (lf 14966989007) (lf 14966989007)) (lf 110620845065368920025317422)) (node (node (lf 3288473609) (lf 126456051843126) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 8855473082258443518004) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151126) (lf 8560081975002093977638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712130743)) (node (node (lf 10470252690) (lf 7822230220953321111580) (lf 10470252690) (lf 10470252690)) (node (lf 8120705065) (lf 8486466149786613104704) (lf 8120705065) (lf 8120705065)) (lf 778271) (lf 3391773)) (node (node (lf 88253503491431971867082756) (lf 8264961092519480180776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 9150666042126304673878) (lf 954875284410613892) (lf 954875284410613892)) (lf 128108608413863) (lf 3293521))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350187) (lf 7527091336166825705524) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716473473078771728) (lf 8191093040436098662420) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1657386792662138928)) (node (node (lf 1204243) (lf 1835104) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 123157516910646) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 7969849220534656024624) (lf 135804116066455) (lf 135804116066455)) (lf 3113020)) (node (node (lf 720662262378037388) (lf 8633941003393546321948) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094009373) (lf 126458065109076) (lf 4094009373) (lf 4094009373)) (lf 123710025212121) (lf 3195179)) (node (node (lf 56628540203047) (lf 8634031081983163662376) (lf 56628540203047) (lf 56628540203047)) (node (lf 126458200178887) (lf 8559964864919107715080) (lf 126458200178887) (lf 126458200178887)) (lf 8121032807) (lf 3408225))) (node (node (node (lf 11275468937) (lf 128654135607336) (lf 11275468937) (lf 11275468937)) (node (lf 130304007577765) (lf 9150449850652492824628) (lf 130304007577765) (lf 130304007577765)) (node (lf 712787) (lf 7010555464011580047382) (lf 712787) (lf 712787)) (lf 974947)) (node (node (lf 46732801122323) (lf 128657222615126) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363464594523139899412) (lf 8265105215404137693238) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136904298930389) (lf 8560289168072744091736) (lf 136904298930389) (lf 136904298930389)) (lf 3318163)) (node (node (lf 53330676293663) (lf 9150548916650155622428) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 136355146301546) (lf 106115691323553) (lf 106115691323553)) (lf 7181492323) (lf 3522869)) (node (node (lf 2751782949) (lf 100067101294636) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 7969786148149640167432) (lf 44535388921869) (lf 44535388921869)) (lf 1925227) (lf 3441003))) (node (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449468967) (lf 7896161325630509187124) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 7231889378995314442276) (lf 119311307530389) (lf 119311307530389)) (lf 1728691)) (node (node (lf 1237015) (lf 9150341751067296202780) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 126456722931776) (lf 135802505322647) (lf 135802505322647)) (lf 15101304989) (lf 3260687)) (node (node (lf 2886000675) (lf 8264916056523206393896) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 8855446078252865290324) (lf 13624729795) (lf 13624729795)) (lf 61029942616103) (lf 3211591)) (node (node (lf 7046832169) (lf 8855301941074556616748) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132620) (lf 5682263784414951669772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1071985919098699946) (lf 3473779)))) (node (node (node (node (lf 106663500726404) (lf 3383707) (lf 106663500726404) (lf 106663500726404)) (node (lf 58827026571307) (lf 8265105209906579554348) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714443) (lf 8191102043237306908684) (lf 16040714443) (lf 16040714443)) (lf 131407411994831)) (node (node (lf 5436219409) (lf 1572928) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 9150666023434607001652) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881991) (lf 8191246172719034187814) (lf 122610110881991) (lf 122610110881991)) (lf 1117028512710705334)) (node (node (lf 33537051025421) (lf 8633886960198017777692) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819259563) (lf 8634085138372831739968) (lf 12819259563) (lf 12819259563)) (lf 15034212558) (lf 3277089)) (node (node (lf 99517413531813) (lf 7896071247040891846696) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757849154) (lf 9150639029324633423974) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 135805726941383) (lf 3424597))) (node (node (node (lf 13221798021) (lf 128653330300956) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 8486322028001467220020) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353741) (lf 8191237155624174780436) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107185)) (node (node (lf 82814444134824463330082835) (lf 2031736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 8781623053369664536624) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16376496348)) (node (node (lf 990879889489035404) (lf 123155772080156) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11732417495893667069982) (lf 123159664394326) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 123709890961617) (lf 3375405)) (node (node (lf 10847144912193109426215) (lf 6715425585324827770924) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12175328513094859710530) (lf 8560027915313891016712) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 7584161833) (lf 3375461))) (node (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 123157382692916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 8560262110191096102934) (lf 14295916691) (lf 14295916691)) (lf 811059)) (node (node (lf 117108525670547) (lf 136354475212896) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098977826827436180) (lf 8634085132875273601078) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 136354476007638) (lf 3514795)) (node (node (lf 106113677893777) (lf 9150593952646429409308) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115624206496) (lf 8634040108973627719756) (lf 106115624206496) (lf 106115624206496)) (lf 15772442819) (lf 3309881)) (node (node (lf 26940786663433) (lf 8264961094718503436332) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104460) (lf 8191246156226359771144) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1630363545428901930) (lf 3244399))) (node (node (node (lf 385055) (lf 117659824472116) (lf 385055) (lf 385055)) (node (lf 62125695672361) (lf 8855392017465150701620) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 8781532974780047196196) (lf 119311307415701) (lf 119311307415701)) (lf 2007221)) (node (node (lf 1252047979033059346) (lf 94568469331996) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1107989974220161174) (lf 7822338327135587500096) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1008927826794610844) (lf 3227925)) (node (node (lf 15235063971) (lf 7084360464600666636328) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 8855491114249139077204) (lf 15235375299) (lf 15235375299)) (lf 61029808136231) (lf 3342663)) (node (node (lf 92919941079177) (lf 117659287601196) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465227) (lf 6272559594774731063308) (lf 5436465227) (lf 5436465227)) (lf 16175177933) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 97318121808009) (lf 7822338316140471222316) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989323) (lf 7453151215494289850380) (lf 6375989323) (lf 6375989323)) (lf 62129856929895)) (node (node (lf 1687696) (lf 136351522422836) (lf 1687696) (lf 1687696)) (node (lf 91882494649641645491159056) (lf 8855401024664405458996) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002017000365523092) (lf 8191291207615796346916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147447)) (node (node (lf 14362534034) (lf 8633850931400998748188) (lf 14362534034) (lf 14362534034)) (node (lf 8120623157) (lf 7896161332227578953792) (lf 8120623157) (lf 8120623157)) (lf 53332690001999) (lf 3293463)) (node (node (lf 15235113123) (lf 8486313014205142695976) (lf 15235113123) (lf 15235113123)) (node (lf 5704818693) (lf 8855446079352376918102) (lf 5704818693) (lf 5704818693)) (lf 128108608643271) (lf 3391821))) (node (node (node (lf 4630618117) (lf 92369446043676) (lf 4630618117) (lf 4630618117)) (node (lf 1342130966160039970) (lf 8855446056262632734764) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1712209) (lf 8560262104693537964044) (lf 1712209) (lf 1712209)) (lf 131407344877774)) (node (node (lf 10805715081) (lf 126456722931776) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564830864) (lf 8265006136212335362102) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 135804250415255) (lf 8560226090190170095654) (lf 135804250415255) (lf 135804250415255)) (lf 1693419988264484952)) (node (node (lf 88521223397525) (lf 8486322014807327686684) (lf 88521223397525) (lf 88521223397525)) (node (lf 12752076954) (lf 9150666030031676768320) (lf 12752076954) (lf 12752076954)) (lf 53332690018337) (lf 3162407)) (node (node (lf 810742502202319010) (lf 116559507521576) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 118211393151171) (lf 5460866824533992112136) (lf 118211393151171) (lf 118211393151171)) (lf 9076870068535266394278) (lf 3277145))) (node (node (node (lf 1188972292932182020) (lf 100066832859176) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11068316686594672459788) (lf 7527136372163099492404) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1008921229322190992) (lf 8781650059574266019860) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507057660081)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (node (lf 3557187621) (lf 9150503894947532996662) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882133) (lf 7969930296323065118788) (lf 66526426882133) (lf 66526426882133)) (lf 210014640521278)) (node (node (lf 2080595991) (lf 8633995046589074866204) (lf 2080595991) (lf 2080595991)) (node (lf 35738356260897) (lf 126458870415456) (lf 35738356260897) (lf 35738356260897)) (lf 1013431976714764448) (lf 3211569)) (node (node (lf 100066833784994) (lf 7896017206044386557996) (lf 100066833784994) (lf 100066833784994)) (node (lf 113263389532354) (lf 7453232278088559411208) (lf 113263389532354) (lf 113263389532354)) (lf 136904835915945) (lf 3359079))) (node (node (node (lf 95118293049477) (lf 117659287601196) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 7822338320538517733428) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 8560036935707285307424) (lf 46734814781461) (lf 46734814781461)) (lf 2007251)) (node (node (lf 117110136283269) (lf 136355146301546) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691307031) (lf 8855491097756464660534) (lf 3691307031) (lf 3691307031)) (lf 190221820510282) (lf 3293449)) (node (node (lf 123156108116112) (lf 9150666010240467468316) (lf 123156108116112) (lf 123156108116112)) (node (lf 5033746499) (lf 9150621000632472748108) (lf 5033746499) (lf 5033746499)) (lf 195720049868868) (lf 3350935)) (node (node (lf 3288670245) (lf 105564659515436) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849485) (lf 8191327221019652587528) (lf 121509793849485) (lf 121509793849485)) (lf 131407411962027) (lf 3408241)))) (node (node (node (node (lf 1161964990027153412) (lf 3391869) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 792726454291169416) (lf 8633995055385167888428) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449862223) (lf 8559955859918876213260) (lf 7449862223) (lf 7449862223)) (lf 7449960551)) (node (node (lf 3288473613) (lf 116560447045686) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 8855446060660679245876) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 8560054953404329705510) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 1269787) (lf 7084360458003596869660) (lf 1269787) (lf 1269787)) (node (lf 4362510377) (lf 8855392024062220468288) (lf 4362510377) (lf 4362510377)) (lf 6510338079) (lf 3293467)) (node (node (lf 3557105701) (lf 100066832859176) (lf 3557105701) (lf 3557105701)) (node (lf 116561924366530) (lf 9150621006130030886998) (lf 116561924366530) (lf 116561924366530)) (lf 131407277777063) (lf 3178833))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (node (lf 128654404575394) (lf 9150666019036560490540) (lf 128654404575394) (lf 128654404575394)) (node (lf 12396644407632502292496) (lf 7231862348601457147924) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129856716849)) (node (node (lf 14027071633) (lf 1671244) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 112162400469046) (lf 3557187603) (lf 3557187603)) (node (lf 135804653068487) (lf 8781650069469870669862) (lf 135804653068487) (lf 135804653068487)) (lf 136905708437720)) (node (node (lf 88521223348365) (lf 7896071240443822080028) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575901) (lf 128656551526476) (lf 4362575901) (lf 4362575901)) (lf 1585320401457315872) (lf 3309863)) (node (node (lf 810742502202318980) (lf 131952670539816) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117661570228418) (lf 7674476113383164837896) (lf 117661570228418) (lf 117661570228418)) (lf 9076870067985174806694) (lf 3473755))) (node (node (node (lf 9664798852) (lf 116559507521576) (lf 9664798852) (lf 9664798852)) (node (lf 95119232770189) (lf 8486367063997741006900) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 7969741119849947774998) (lf 1728595) (lf 1728595)) (lf 1085498367919390896)) (node (node (lf 14161240211) (lf 136353669906516) (lf 14161240211) (lf 14161240211)) (node (lf 4094074901) (lf 8634031089679745056822) (lf 4094074901) (lf 4094074901)) (node (lf 123709622509781) (lf 8560262136579375169606) (lf 123709622509781) (lf 123709622509781)) (lf 3195139)) (node (node (lf 6375596055) (lf 8634031075386093895708) (lf 6375596055) (lf 6375596055)) (node (lf 4362575921) (lf 131956831289446) (lf 4362575921) (lf 4362575921)) (lf 1859683) (lf 3326257)) (node (node (lf 126456052375714) (lf 8855247897879028072492) (lf 126456052375714) (lf 126456052375714)) (node (lf 128656686538946) (lf 8560036922513145774088) (lf 128656686538946) (lf 128656686538946)) (lf 136355080093864) (lf 3309929))) (node (node (node (lf 918820095555379332) (lf 131952938975276) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228243499) (lf 8633995059783214399540) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 8560289137286418513952) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023603)) (node (node (lf 954862087049461892) (lf 6715371533333206204444) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (lf 1558297153620230170) (lf 3162383)) (node (node (lf 1335331) (lf 7527046293573482151976) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 8855401042256591503444) (lf 13624713411) (lf 13624713411)) (lf 1892455) (lf 3178821)) (node (node (lf 7046766629) (lf 8265006130714777223212) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 8781650052977196253192) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1071986469458690218) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957384) (lf 8634031084182186917932) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040730831) (lf 7969732107153134878732) (lf 16040730831) (lf 16040730831)) (lf 132507192090855)) (node (node (lf 5435957257) (lf 128655075131446) (lf 5435957257) (lf 5435957257)) (node (lf 106114751733905) (lf 9150620987438333214772) (lf 106114751733905) (lf 106114751733905)) (node (lf 122610110882003) (lf 7969849215037097885734) (lf 122610110882003) (lf 122610110882003)) (lf 16577781975)) (node (node (lf 1286173) (lf 7896017197248293535772) (lf 1286173) (lf 1286173)) (node (lf 1405158271735988264) (lf 8634040102376557953088) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 123710025162959) (lf 3522845)) (node (node (lf 95119098552483) (lf 8633895973994342301736) (lf 95119098552483) (lf 95119098552483)) (node (lf 116561924366468) (lf 8634112177562782056544) (lf 116561924366468) (lf 116561924366468)) (lf 131407143526599) (lf 3342673))) (node (node (node (lf 13221601413) (lf 117658213859356) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 7822239241346715402292) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085573325) (lf 7231889370199221420052) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792661942320)) (node (node (lf 1543675923) (lf 1884262) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 126456051843126) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 7969930285327948841008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007277)) (node (node (lf 990879889489084564) (lf 8855301932278463594524) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564735) (lf 128657088397396) (lf 1564735) (lf 1564735)) (lf 123710025179345) (lf 3244331)) (node (node (lf 10846928735012546469922) (lf 8634040089182418419752) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1035945575865442498) (lf 6125039683181291503624) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7047274537) (lf 3440993))) (node (node (node (lf 92368641532036) (lf 131952670539816) (lf 92368641532036) (lf 92368641532036)) (node (lf 130304007577741) (lf 112162266251316) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 7969849206241004863510) (lf 5839151123) (lf 5839151123)) (lf 974931)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 8634040096878999814198) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159866687700) (lf 8781695132953935151192) (lf 123159866687700) (lf 123159866687700)) (lf 3350935)) (node (node (lf 53330676293661) (lf 8486511165991677591580) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624206496) (lf 136355548954736) (lf 106115624206496) (lf 106115624206496)) (lf 15772475619) (lf 3178809)) (node (node (lf 22542605918217) (lf 7527091331768779194412) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 8560081958509419560968) (lf 42336231399437) (lf 42336231399437)) (lf 61030076604459) (lf 3457387))) (node (node (node (lf 253969) (lf 1474612) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 8265096207105371308084) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 7305793448880598712356) (lf 117112149942421) (lf 117112149942421)) (lf 1108019663920054450)) (node (node (lf 47830836371475) (lf 6641602571436743295004) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 128655746220096) (lf 135801968320663) (lf 135801968320663)) (lf 14832804045) (lf 3293455)) (node (node (lf 11208532131) (lf 8486276985408123666472) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 9150593983432754987092) (lf 14161600707) (lf 14161600707)) (lf 57731273252903) (lf 3227975)) (node (node (lf 57727649128457) (lf 9150449846254446313516) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854107422429315212) (lf 5903624713299868942348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177963) (lf 3506547)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 58826892337187) (lf 8634040091381441675308) (lf 58826892337187) (lf 58826892337187)) (node (lf 14966972615) (lf 8560036924712169029644) (lf 14966972615) (lf 14966972615)) (lf 131957436268774)) (node (node (lf 9731940489) (lf 112163071557696) (lf 9731940489) (lf 9731940489)) (node (lf 864788446778294416) (lf 105565330604086) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 135804653084887) (lf 8560181054193896308774) (lf 135804653084887) (lf 135804653084887)) (lf 2039929)) (node (node (lf 33537319477269) (lf 8855247889082935050268) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819259547) (lf 9150593972437638709312) (lf 12819259547) (lf 12819259547)) (lf 123160269340878) (lf 3293473)) (node (node (lf 95119098552453) (lf 8265006128515753967656) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468229558850871362) (lf 9150666050922397696102) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 135805726941351) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 131951865233436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538124849165) (lf 8633895980591412068404) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556881) (lf 8781532965983954173972) (lf 123709085556881) (lf 123709085556881)) (lf 132507192074449)) (node (node (lf 10134659219) (lf 117661435084876) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 7822338321638029361206) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061472918) (lf 8560289146082511536176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986864223)) (node (node (lf 2214846491) (lf 128653330300956) (lf 2214846491) (lf 2214846491)) (node (lf 12953575607) (lf 126458199326806) (lf 12953575607) (lf 12953575607)) (lf 123709890961569) (lf 3391789)) (node (node (lf 10847144912193109418018) (lf 7084360466799689891884) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 113813212455107) (lf 6272640657369000624136) (lf 113813212455107) (lf 113813212455107)) (lf 8121032745) (lf 3391845))) (node (node (node (lf 9887652997286160605188) (lf 105564659515436) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1062946280693907596) (lf 126455917625396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 7969732114849716273178) (lf 14430134467) (lf 14430134467)) (lf 679987)) (node (node (lf 117110136283283) (lf 128658296356966) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566636692) (lf 8855446061760190873654) (lf 134152566636692) (lf 134152566636692)) (lf 136354476007636) (lf 3178761)) (node (node (lf 123705863938193) (lf 8634112140179386712092) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953452704) (lf 9150548943038434689100) (lf 12953452704) (lf 12953452704)) (lf 15772442787) (lf 3162431)) (node (node (lf 57727649128487) (lf 8486322023603420708908) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495237412451287052) (lf 8560181037701221892104) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1630361895557480490) (lf 3285391))) (node (node (node (lf 647199) (lf 123157382692916) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 9150539922645040398388) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330671253) (lf 8191246171619522560036) (lf 121510330671253) (lf 121510330671253)) (lf 2023543)) (node (node (lf 1252047979033116695) (lf 7527046286976412385308) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1107986125593821334) (lf 7896125303430559924288) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1826911) (lf 3162391)) (node (node (lf 11476983971) (lf 98967321215016) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 9150639019429028773972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 65427854647335) (lf 3162443)) (node (node (lf 128104447402149) (lf 123156845821996) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 6493920523659648335884) (lf 5436465223) (lf 5436465223)) (lf 16175177901) (lf 3408249))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 7896125292435443646508) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449731147) (lf 7674512144379207122956) (lf 7449731147) (lf 7449731147)) (lf 7584211051)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645356941328) (lf 9150548929844295155764) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9003002018649834291348) (lf 8560289139485441769508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 974951)) (node (node (lf 117659959222418) (lf 8855211860285916020764) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362526761) (lf 8265096213702441074752) (lf 4362526761) (lf 4362526761)) (lf 6510338135) (lf 3326231)) (node (node (lf 1351717) (lf 8633886966795087544360) (lf 1351717) (lf 1351717)) (node (lf 11953868503918561476612) (lf 9150593984532266614870) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 128108608643239) (lf 3440973))) (node (node (node (lf 4630683653) (lf 94568469331996) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 9150593961442522431532) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192783) (lf 8560289126291302236172) (lf 62128917192783) (lf 62128917192783)) (lf 1974385)) (node (node (lf 11879456905) (lf 128655746220096) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 8486367065097252634678) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 8191327237512327004198) (lf 122609976631495) (lf 122609976631495)) (lf 136905775456473)) (node (node (lf 88521223397517) (lf 8855256896282189807644) (lf 88521223397517) (lf 88521223397517)) (node (lf 11946770586) (lf 117661435084876) (lf 11946770586) (lf 11946770586)) (lf 53332689952801) (lf 3211559)) (node (node (lf 774711505958748292) (lf 117659019165736) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127007486173379) (lf 6124949611188743929864) (lf 127007486173379) (lf 127007486173379)) (lf 8781695141208057757862) (lf 3359067))) (node (node (node (lf 145138219294724) (lf 105564391079976) (lf 145138219294724) (lf 145138219294724)) (node (lf 97318390292645) (lf 7822284277342989189172) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823360118928) (lf 7010483406417541988374) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132506789224625)) (node (node (lf 12013723795) (lf 126458065109076) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 7896161326730020814902) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 8191327254005001420868) (lf 66526963769431) (lf 66526963769431)) (lf 210014103650366)) (node (node (lf 4228112411) (lf 8855355975473992138780) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 128657893703776) (lf 4362592305) (lf 4362592305)) (lf 1013431976714698912) (lf 3244337)) (node (node (lf 126455112851618) (lf 8264952087519248678956) (lf 126455112851618) (lf 126455112851618)) (node (lf 1053955576194228418) (lf 7674593206973476683784) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 136905372803241) (lf 3424615))) (node (node (node (lf 112710479093893) (lf 123156845821996) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 7896125296833490157620) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 7969786161343779700768) (lf 48933972254741) (lf 48933972254741)) (lf 2007219)) (node (node (lf 810733704834072708) (lf 136355548954736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307581975) (lf 9150639002936354357302) (lf 34638307581975) (lf 34638307581975)) (lf 190221820510234) (lf 3326217)) (node (node (lf 123158188531868) (lf 6641602578033813061672) (lf 123158188531868) (lf 123158188531868)) (node (lf 5570617411) (lf 9150639015030982262860) (lf 5570617411) (lf 5570617411)) (lf 195720049868836) (lf 3408193)) (node (node (lf 26940786647049) (lf 7527136367765052981292) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301381) (lf 8560262102494514708488) (lf 121510062301381) (lf 121510062301381)) (lf 131407411765419) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1044931881915957412) (lf 9150503889449974857772) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027448523) (lf 8781316788803793485836) (lf 14027448523) (lf 14027448523)) (lf 7449960527)) (node (node (lf 5435957261) (lf 117659958689846) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 9150593965840568942644) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470535) (lf 7010555472807673069606) (lf 52232641470535) (lf 52232641470535)) (lf 16712130791)) (node (node (lf 1270031589472165906) (lf 98966515908636) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 8120705077) (lf 9150539929242110165056) (lf 8120705077) (lf 8120705077)) (lf 778327) (lf 3326235)) (node (node (lf 3557138469) (lf 7527091329569755938856) (lf 3557138469) (lf 3557138469)) (node (lf 112163408068740) (lf 8855491115348650704982) (lf 112163408068740) (lf 112163408068740)) (lf 135805324288199) (lf 3211601))) (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 7084369478396991160372) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540220432) (lf 7305649324896429572116) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129454063665)) (node (node (lf 14027202705) (lf 1736788) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 116560447045686) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 8781695105466144456742) (lf 122609976533143) (lf 122609976533143)) (lf 1121531563521933528)) (node (node (lf 121506840682645) (lf 8265006121918684200988) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094074925) (lf 136353133035596) (lf 4094074925) (lf 4094074925)) (lf 1585320401457250336) (lf 3326247)) (node (node (lf 1368103) (lf 136350717116456) (lf 1368103) (lf 1368103)) (node (lf 126457663250626) (lf 8559919828922833928200) (lf 126457663250626) (lf 126457663250626)) (lf 1908841) (lf 3490139))) (node (node (node (lf 92368641532036) (lf 117659019165736) (lf 92368641532036) (lf 92368641532036)) (node (lf 130303739125925) (lf 8633941016587685855284) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 8191102048734865047574) (lf 5839167571) (lf 5839167571)) (lf 1085498367650955440)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 8855392018564662329398) (lf 3557072917) (lf 3557072917)) (node (lf 136903762043093) (lf 8560262142076933308496) (lf 136903762043093) (lf 136903762043093)) (lf 3219847)) (node (node (lf 6375858207) (lf 8855392004271011168284) (lf 6375858207) (lf 6375858207)) (node (lf 4362477601) (lf 136354877866086) (lf 4362477601) (lf 4362477601)) (lf 843875) (lf 3391797)) (node (node (lf 1384489) (lf 9150395803058917769260) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8781397851398063046664) (lf 1679437) (lf 1679437)) (lf 1117024664621465768) (lf 3359083))) (node (node (node (lf 918828891648401540) (lf 136350985551916) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449468971) (lf 8855355988668131672116) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 7231871364596804927524) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1859795)) (node (node (lf 7822230220957683957892) (lf 7084306414808068325404) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 117660629778496) (lf 105015642742935) (lf 105015642742935)) (lf 15101305045) (lf 3211535)) (node (node (lf 2617548835) (lf 7822194198753371848744) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 9150548947436481200212) (lf 14161584323) (lf 14161584323)) (lf 57731273482311) (lf 3293509)) (node (node (lf 57727112224777) (lf 8486367059599694495788) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 8781695088973470040072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1071986469458493610) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 1044931881915941000) (lf 8855392013067104190508) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13893198023) (lf 8191093036038052151308) (lf 13893198023) (lf 13893198023)) (lf 132507192090831)) (node (node (lf 3288604689) (lf 131953610063926) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607913) (lf 8855491096656953032756) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311441748167) (lf 8191210143922015158310) (lf 119311441748167) (lf 119311441748167)) (lf 16577781943)) (node (node (lf 15944730714125) (lf 8264952078723155656732) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405189058732671016) (lf 9150548936441364922432) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 123160269340878) (lf 3178785)) (node (node (lf 99517145063587) (lf 105564391079976) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 9150621011627589025888) (lf 1630279) (lf 1630279)) (lf 131407143526567) (lf 3375445))) (node (node (node (lf 11074183301) (lf 123155772080156) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 7896026217641687826484) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 7231916391796985692180) (lf 132505178595533) (lf 132505178595533)) (lf 1657386792259289136)) (node (node (lf 1812111379) (lf 1917034) (lf 1812111379) (lf 1812111379)) (node (lf 1499315) (lf 128655075131446) (lf 1499315) (lf 1499315)) (node (lf 8191327264458147414166) (lf 8191327243009885143088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007261)) (node (node (lf 990879889489084556) (lf 9150449837458353291292) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592311) (lf 131955623329876) (lf 4362592311) (lf 4362592311)) (lf 123710025179297) (lf 3309867)) (node (node (lf 10847144907794660253730) (lf 9150593959243499175976) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1663051) (lf 8560009900915381501960) (lf 1663051) (lf 1663051)) (lf 66528037642343) (lf 3490145))) (node (node (node (lf 1155085) (lf 136350717116456) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 116560312827956) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 8191210135125922136086) (lf 14430150867) (lf 14430150867)) (lf 974899)) (node (node (lf 10182836931262867980292) (lf 126458870415456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566751396) (lf 8855401025763917086774) (lf 134152566751396) (lf 134152566751396)) (lf 1117015867454570708) (lf 3416479)) (node (node (lf 10625612834976808796176) (lf 8634085118581622439964) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953567408) (lf 8265105227498765598796) (lf 12953567408) (lf 12953567408)) (lf 15504007363) (lf 3227961)) (node (node (lf 57727112241189) (lf 7822239236948668891180) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 7453367386077380771848) (lf 44535388872717) (lf 44535388872717)) (lf 1630363545429098570) (lf 3506539))) (node (node (node (lf 385041) (lf 112162266251316) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 8486457135990288580660) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 7674728330355460833316) (lf 121510599237829) (lf 121510599237829)) (lf 2040053)) (node (node (lf 1252030385236402194) (lf 6715389547731715719196) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 855784546461073558) (lf 131954281152576) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832803997) (lf 3326223)) (node (node (lf 11476967587) (lf 8633850937998068514856) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 8855473099850629562452) (lf 15235342531) (lf 15235342531)) (lf 56631493189671) (lf 3260743)) (node (node (lf 7046766601) (lf 112161729380396) (lf 7046766601) (lf 7046766601)) (node (lf 8707854109071898083468) (lf 6051198665889813790732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726093) (lf 3539315)))) (node (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 1342097980676988962) (lf 9150548925446248644652) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 16040714439) (lf 7674638245168773726220) (lf 16040714439) (lf 16040714439)) (lf 1080995317913796814)) (node (node (lf 10805715085) (lf 116561118134336) (lf 10805715085) (lf 10805715085)) (node (lf 1080969475564863656) (lf 7527136373262611120182) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 122610110881943) (lf 8191264187117543702566) (lf 122610110881943) (lf 122610110881943)) (lf 8121147497)) (node (node (lf 33537050976269) (lf 9150395794262824747036) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819194011) (lf 9150620994035402981440) (lf 12819194011) (lf 12819194011)) (lf 14967029966) (lf 3326241)) (node (node (lf 99517145063557) (lf 8633941009990616088616) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468229559387742274) (lf 9150666053121420951658) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 131407143297191) (lf 3490133))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672508964) (lf 8855256909476329340980) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 132505178579089) (lf 7674755343157132083220) (lf 132505178579089) (lf 132505178579089)) (lf 132507192074417)) (node (node (lf 10403094675) (lf 128656551526476) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 7896125297933001785398) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 8191246185913173721150) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7449862207)) (node (node (lf 2214846487) (lf 131951865233436) (lf 2214846487) (lf 2214846487)) (node (lf 12886466742) (lf 128657222615126) (lf 12886466742) (lf 12886466742)) (lf 123709890896033) (lf 3457325)) (node (node (lf 127004935774371) (lf 98967589650476) (lf 127004935774371) (lf 127004935774371)) (node (lf 129206509478091) (lf 6494001586253917896712) (lf 129206509478091) (lf 129206509478091)) (lf 13282196226605860044840) (lf 3424613))) (node (node (node (lf 9887797112474236461060) (lf 1409068) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1062944631225090188) (lf 128654940913716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 8191327230915257237530) (lf 14430134419) (lf 14430134419)) (lf 1666396739890462770)) (node (node (lf 99516339626117) (lf 131956831289446) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 9150593966940080570422) (lf 1499191) (lf 1499191)) (lf 6376022091) (lf 3211529)) (node (node (lf 123708011454621) (lf 9150620974244193681436) (lf 123708011454621) (lf 123708011454621)) (node (lf 1597507) (lf 8486511192379956658252) (lf 1597507) (lf 1597507)) (lf 1053968771877191842) (lf 3244351)) (node (node (lf 2751782921) (lf 8633895976193365557292) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082885) (lf 7674755336560062316552) (lf 114912724082885) (lf 114912724082885)) (lf 13355938164155175485482) (lf 3309935))) (node (node (node (lf 647215) (lf 126455917625396) (lf 647215) (lf 647215)) (node (lf 62126769446953) (lf 8265105214304626065460) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406084) (lf 7969903257133114802212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 991351)) (node (node (lf 10256777044239291965458) (lf 7822194192156302082076) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1107989974220062870) (lf 8265060184905422045248) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510338135) (lf 3211543)) (node (node (lf 12013854883) (lf 7527082322370501181480) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 9150666041026793046100) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798918) (lf 3195211)) (node (node (lf 97318121824393) (lf 126455380754476) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 7010429357724455305228) (lf 6376005711) (lf 6376005711)) (lf 15906480301) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p33801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39e624483ac9cef00040214e75892203e201ac03500d539ce0b88237043d39c60e781c69cdf149c6894e6d85c603da735c1f51c0939a637680808e971d2c02487b10dc9399e0b98e65835a06da3bac7f90ee91fbe40787ef0cbd398e049872c9cc3191c1524e5f83aa00840204e5d83ce008414080411cb71b843a34da19b42012272cc36b0759395e0108e5583d60102729c09103b609943964e518046010a727c34b05093936248839a9c9715b41ce4db78a4e10ca396cdef0f621cb40da8007000636da6f7c6e50e0a37ba3b0c7dd0ec1392632382a08e2f020438b81588e6f1ec439b4e47893e0412386c1470e191dee3b2877a8e1b0cec08787630f621c32689c0810866344c3764e459c46055a721c08900ba010c37086e89c83114c27f84e69c7f029c02747758eea0e72375c05d0e6e1ec43754e3d8b260eca70ac0a104a2385236ac6d50f2920ee46480d510751b6e36d879e9c7720743d4c80f0f511ffe40087fe8deb1bd40404799901e1e6271cc1c105f138de34485070d89367e1ae809f1b3d206640d88191b1538d601680509c6702940424e31814a38be016804c9c5b02b4715c415010938a6210851a9baf05346eb4e27805601426eec09d1bb91cc640387309aab00b46aa4e2582e615ec0de47298ff21ca2711c7190dc31fe437047458102378c07f46d38e5a1b4c3bc839c8e671ccc3a282829c43368c1414cf98cbe1acc67c87ec9c3f386c3624e1d9b16386e3598cf91031386667387ba9c2f34fc2b3481190221aca70ac03300d5384e16f81ba9c2305cc6ff82210e4e383e40487329c1b10440424e0b82be0d72368c6d11bfd3776014806a8e4b1dec36ac0810daa1bda365c7250e5a1b2c36986dd0ef23772704c045000606da368c72902921b44703c6f10101381604086ed0de21b2c36886dd0eea37766ee80449c0702041ce86f11c031fe43ba4dff82e606da6fec365073937ee2bd8365074537e61b28491074537de017804c9beb15ec1d04df3805634926f8c09303e2020437686f10d961b4436e87011bdf010400080f69a2f00b468b4ded805a013a3a2c8090e8937ae20780849bd3378c0404de19bc202026f3c7f90e01379604b834f1b49378e38087f90de137863798d4701ed377e369874a9bbb00141ce4d9f825a367a367c6cf0efe0eea37ec8070df9376e01080911bb301046d0c0811b421b726ebc49101fd375604880409ba70fe40424dd1839e07146e7c2df01ed36ce6d987249b9b051407b4dcb869e0a026e4c8070e491c2640487089b8f201c3b846ef8dde02026e2c0971b8536be6d786f49b87055c6e0c0810e2f368438b4dbf8052013a6dec6dd008136ee05e81029b731b4437080488e071c0c3ee872a9b6f03dc0208db58dfa36ce40386dc9b63025c6d24daf836a36b6369872c9b57175c6d4c81d0fa3203c3e841ad8e5a020436986f4834b069400881ac9b4f05cc0da4da58502368e04087431b43201c3764d9f806201aa6cec1750389366e0ba81c69b3320843f4c6330db31b643f44d97805e013a6cac67f0d8633a667486a49b2714042954d0b805e342a6c8c41d0a3d1ab633c84cf0d59363e0bf81810ce91b6e36d88049b1b19e435d4d87852e361a6c5c67f0d89362635286d70ff91d3e407874e901b19ec4064d8782a20d72405c80b0d6534f62e3829c901b0abc16c452f8d6614bc69e880c9b0b1a4c6bc4d838a5a36063d986d78dae203435946a98cee1aa26bfcd3b003535ee33b8457099e35ea6bec68b0d8935ee07184809a7b203c3d947518d6634f43a84d798cee1ab23f8c7f10cbd35de21f864c8f3720043cd4d75810a02b41ae4d738cee170434786aa9ae31e5c3d3c81b0f4d35be3d3881b0ff51aa62e086a89adb057c2a54d6b8cbe1eac40087f08f43206c3d04d6986460c9415e822c9acf20043a84d65853602126b1c185045935863318d008edb0e1c006876d100e1b226afc6c10c621ed640c881b0fc5112e29587ff10021ed2221c4430106112a0bcc17902ee0c9a6aec3271ab705dc1164d59895e129c0674d5789de05926aac20900a1354e27881649aa30dcc25e4d4f882e0dcc1e642d78cf60b5a6a6c725100e1d0a3aec8070eb9352e04181649a931ddc6a3c7dd0e0535161d785850b1e19d26a1c2b105ad35062b58d3f8d661efc69ec801102134ee0bc817b0ce934e620b83ac9a6f10641e64d358d221462699c6491a6310840424d2f89e20fca696c6690cde12e2695c68f0d5d34a61fd84309a4f14042974d25814a0132691c0bd01d1348627883f69a3f17fc35d46b18cee1ac268ec4130891346e2e885cb0d1e1ab268cc0a7040a013a68bc209009d34563b88d13900e1e3225ec417078912de25e866b096d14fe29f86ba9a2312e425b86951a1d34161b68d049a1f1044686c36b075d342e054804e8a7314e4209851a9a1310441d74d0781520132682c3df081e0f12681c4110759340627c86ba99ff0ee467ec4e519f71acc3d38cf99036202a67bc7fd0f7b203c3de4cf5847e33ce359873f0fd6204a678c6650bfe33be27886ba99db0ee42754ceb8b3e337a674c7fb19cf206c40c4ce5819a044a671c32d066627ca670c9350656241a661c45908b6006a65fccc3197e15ec64b4cdf82fa073266ec4ff08a6139266dcaef098e2bc266ccab1098e2aca66bc27d047d) (ReplayFast.packedGroup 6 0x3c400780ea9f3b181c3614f9b866a38da7ccc5f50d753e5e1b983ae9f2b11fc7c9c66b1af13e462b28f8f8f7e1f4a1cac18705ad0e361c6801307293e363f986d90c6d028e051806e9f171e7c3fa4f898d2235e27c3c5010a593e163cc87bd0aca196423444ed8a1e13b27aec0691eb93e0e15882d89f031a6425f4f7f852e192a7bec45709053dee67982429ef31fcc7bbc7d50bb93dd622b84809ee70abc16d473b8f9e1cea7b8c67b0d753dbe11483269edb13042a145db8c0e176a7b5c15f06b13da63e7878289d314042744f678f563d963cd846a9ec70a5c1ae4f6183363c527afc4c908d611a4068837f1ebb04ec1fb8151084a14c20aec15d01093d6e07182da9eb30a441ae4f57845217b27aac22906413d4e15883209ea30a443264f4f81c60b727a6c7ff0fa53d2e1448356824305540904f498826110622080849e8f15442ee4f4581c612027a1c5f90d753d0622884ea8df316043e486f89e7f0f241e6836d1a41307e04a80890126307a79ec3651e770e7479cceab00893cde20e84a719ca057428b4f35892220246a480fe9e67099c1a5833a9e6315542f54f2f84ce0d2c37a876306753cb6279813a9e57008c1ce8eab008500a6014806c9e53031408143f58bfe0fd2793c0830c4615543104f258c5215c43094e49840e3922791c29d054618fc1094055814e015276ec1a5034e0acc16c47338d4616fa2cdc23102e21cca2aec55d1db916562ca859b0ce9363627a8d8c9e4313dc35d4f1f895e04121bbc37706ea19d278ec4f107d936ce2ba80471b6606da78dc1df1b4d3c663d584e49c8b0d247224f17883e0eba78ac2af05ad39860578e608ea31d441694f1388fa1aea788c1df00913c3e373879508653c362fb85f09e1718fc1504f098c8a1aea783c2530d753c1627a86ba9e070cfc15b83269e0303a407880c105ad3bfe1b0839a9dfb185c0424efb9aae0e4277cc103001e013277bc1b700160e72179c4210c450bae17982eb0ce93bd638181ba9de717d42f84ef185ca3732777c6270b953bb625783ac9dd7190435d4ee9810e0122773c019071d3b9669d81a69dc719dc35d4ee181b2065c00d4e69802a06aa729c36107391da63b486b28e67098c39982209c9f005406382d9035538463d384e49bf30dac1c84ddb8bf2097202ec05d1cfa1ba26dbc0ad02c9355e1b8836f0ce9095e12b86ba9aa701046da8dcc8e47064c39187349a9b386c3604ce38f6e14aa670cdad0dca010266dc0ad08890bfe082869905f10bde17b866d05fd335e3518316903700ac026481784ca353240ac13f1bb5204e1ff8db6901f099c7274809880a37e2403c4f91aa5200627b8d568ff3336c57c47f7827e03e23f8c13f1ca51fae1fe839c8fc309ac70847df99c633823eec32b19ad1f6640087f08f8f20043e347bf90021efa3c2c80f0f091cf6407873c8e27203c38947cb8ff21f2a3abc7f90ead1c8e3fc87228df71fe437d47b9900e39a2364c8070d911df640387d88ed7201c3be40bb8ed602ea3b4c76b0ed11d4e3b587528e831dac3a047158ed61c523dbc7b90f6d1ebe3dc87ae8f3f1ee43cf478b8f721e2a3eac7eb0fa91f263f587c88f131fac3c447c18fd61f02366c81b0d991f3e40d87ce8f8b206c3e247658eca1f823cac7650f291ec63d887de8f9b1ec43e6475b8f621d6a3d2c7dd0f491d663ee87588e371f7438d400d90120032390c8090e411ace40b86b28feb205435947f390261aca32fc7f70cbd1fb63fa865e8df31fcc32f46cd8fda197a05dc6f901750036366800c8d931b240064e45812239126e6c0b91b9936fe04e8dbe9c7b104471e4d7b89ee35ea356c6910d5934ae33b8d2a85b719ec16d44818cf21202243c679090d120e33c848288ff19e423f44858cf2121216cc67b05b10b7633d82dc8d5719dc35546af8cee1aba354c68f0d51350e33d8d429a730dcc69c4edf8152345a692c02f1a49391672280409c4714a47114edd8ab6006a76dc5f70d751cfe3f5873e9db3003c6924ed78a6e059276ac53702cd398e0ed8e628ec71ec43b14ed385ca1cb2768c0a700a534660168d189d9f013c0e24ecd82ea069a763c6471d8d3b2e02781c69d93164c0e34ec7814e07fc1ac82a49d8b0fec1b28e029d8700bc6834ec18a42056275fc68b19f1138e2718cf88de700b468340818de60202027c011009d3af60578e0c9d77114c67f4eb9815e3a6a75bc1cf009d3ad620f80849ba3191c2e54701814e021202ac02f04160152376c6ed01011bc6316842e8ddb1bb437888070ff21b743808dd09d6712446f14eb18d9606da752c53709751dc675287709d5f15b41d74dd19ba20102756c04307363aae6e386dc9aeb10546ba4ea9814601c2753cea707390d9e1b38cf89d4f1dc40fb8ea5900e1b740244ea380823a8600181b49b4f09ac6d3477f90121dfa74fc0810dda201c36e804500063992149c29301093a7605581649d37104c0424e99817205146f1c0811bc603e274bc043000a0e6a711c0491c46056274ac52108653a4e01081e700893a46173872c9d1f0d941cd4e8d81560212745c00b1cc93a2605780849cd7024c2018e6a9a9b076c1428d4d1b4d37f61fd8dfc9d0f020437688070f1a10ba742c39b1d0712240824daf9b5e0202740c43f010939fe04f80849cfb1b8402246f78dee020273dc0b9021d)) (q (ReplayFast.packedGroup 6 0x388a727c0bd1c9d3eae2d88faa8aff1a1c2bf4e97812a3a5a83ec26720f93b4e0ef8ed2a0c7099c8314fc781363f1a79cc0951e71372e04b8dca9e6b053479a4f2588163c92731c2651cc5446e054881a9d8b025476248178126205a85ac5f921693eee3038fbaa09f19e482741938042064a6fac40b1be93fa62d98fe89fd702bc7f54e49815e3922736c14b1cd913b622984ec90270264409480f812e203a712c26f1c49390e00f8e42a1a700ec869508f89f2423a88cc5b11f5d445e19b8d7ca167161c8594d638bca358a88ac5fd0bea17ec88a808300de004c1e551158bea17ec1e4511386da1212888c57b1d61443e214852aa21b19b4190510b831e090a884c15f209109066798240a20f0adc17c4f958d723e52882c2cb0acd440e34486c0a203171462b50ff8b5e1aaa806c5b5201943f600a800f035143ee0ba81c8a1f30b9487550f79e7606e287ac6710b5143ce0498eb0a1e30ac419150ef83f23672876c41b0bce187a758cf3b1d6143ae0b781d3036943a61c18fe6a1cf0cc419989cea1cb035443a50e389de12025a5c6090c0e2d2a870c327048e357286fc89b21bb0c3c43a50db81aa3e8a4d1c383134543662d885b9169d017600f805c9b23129c6c850d78fce18ca86ac07f00fa06d4381c70301f902760b78271036900a604e8028a1a7081c12390d182ee069a867c6751aae43362ac801a99d319fc67486c0a1970dac68150c98b163c5a0aec15d0a2a0412863c17d04590176044805ca18b029402950c3840216340e550c18832146a85fc5f70ab60f042f548e991d2062c0c688f491d323a40c788eaa17b0a742fe82a4a17702ac0b1816b053a0a9485cc4f317bd39160a08e44a16f05d40e650b58452096a859c6690cc619bc10090b19b1e071a857c0a7210142b61548cf8a0eb15ec83a50ab89f204ea854c4f50909429e22884689b033604298453b8a761aea852c13f012e378a851c21f0e6e3fea850cd49074539d60a68e74a13f137426d909d89ea115c24244318daa10c22bfc6090afd37fe1358dfe97bf17f435d4bad97be0f545d6509b8d9a1fea84cc66f0cd212ea748c67b1a0116ae1388e908b4f16ac33485a6a12f13d47ba5095827e2fc2849c6fd01ed424633f86c0a11f17fc03483f6a11b063c2b54f3b8016000c79d508b82a2360a844c6891c3d421e34886aaa10b113c2344f2b86c23caa671c6c519c6208a841c6930d55420610580529d9f07fc7674e978dc61ddc74b507f8bce17a42d14f3382823cca83ec34703b20a1283dc2b7064541e62518104a0ef05bc83ac273036d41ce2168e7d9cfa1e42838c02f00a141be2c98ff8a0db020c0b5506b82fa092c11685f5054141a60418624a0cf0db41e24dc382820d246e150659b1e07123c0c3bb0c261ec43c05063868e07cc1425061829a1bd282fc45d20bb0dec33a505b8cf6347a82cc161087a151a82bc43d02ba412282ac7f30faa175a829c5b31125414634086a4a09f115c826c6990ce9412e2a88564a09313cc2a34fbb8a023eec32c86550bae411e6d486c09f7714047dd903aa08b159c32c846aa08719fc35244658cb211942b450418d7204dc09a803100dd40fe3c587c2a07b1a6425a4f918c0e15447c885d6a077140427250398bfe01a412e503786ae40d613b86328fcf1efc3f350339a7e3eba64bc3831a81315e34786aa9837315c1728c96982330441728c1aa06317140e6502f85420d72816c4d11f1140ae1c18564a0530e0c813c7ed204b1e7c234502389fa3872810c6030d85407e0688138a03b13bc2668f748e2b1acc38a8122a03715442b3501988a211aa80bc4fd09cd40562c18674a0271fcc36c8630a0231fa43f9500f8fe61f042b2500d83163eba79ec4031e79386e70d86c2a0171fcc36c8634a01334641ae50078a02139a36dc6db08d540163ec881e9ecb3d944084f8b9f1611a2801c17d038d40060fc8ecc9fff05d40fc81c68307060c0c286749ffb19d40c2832689ff337426384ff0f521ecc2964ffb84c61bd27fcc17503fa071a7fbc5370a391b260b786c89bf7101c6fd4ff5880a1ee27f9c271029e381a0c9c1d502de064a7f8c0a1049201ba7f7c6870d853fb620f83b29fd7191c20884469927005c7ea8cc301d12f567f58bd503be324a7f5c1f303b207c45e64fe98b722d3240cc8190ff53d1627984cd08ae3d127f3c5510ad1084666f82109fcb0f4c1e88c009fc718cc36c88029fc31e6c3e94fdf9c76139a7eec0ad013e301a79cc3fd1e720e822cdc5d50b351ce63b287389fb700dc0764fd98b3e073273dc1451cf502d605a80b917e53f5e01d801a9fab155c34b86749fa7020c3104fd1851e17fc7e7c06304b93f361318171046208827e5c40b0ae20e727e4c0831d953f1e31682849f8b03140854fc389363f0620e83b29f2f105c7cb4de9827e37a407e4fbf8bb23ef619a821906413eee3d788230f5a1f5430385d71f73194c360425584aa3ede050806e8c1f0cf415b83208a23144430786c09f6b13e4034813a93173ed42dc85bb13153ed654d85bd13113ece1ae8fb19d72152a626c2e318993ebe2a785669f5b113c261846a9f57153c30485670b021f143dd4fa3889e3e8a7d4c7bd0acd3e9e26185071c6e3e9629687b710453e8e2618e3708d61e6c40f4fa18b7a1a927cfc4ef0d7503c6277847e81d7) (ReplayFast.packedGroup 6 0xb0c678822f0d6e44a44a5891314f629f419685db0c0e19fc2a885b90fa61f543e887bf10421f942b390910a221b0c31886330a2625624a5ccf1045e25344a5891f224a11442a885b90c0e19fc3e987d70faa1f443df87af10421f942b38f4109ca144436186310c660d0c0a48959813607941338da4929733c44a585db0c0e19fc3eb87d50f5e20847a090470d85252e22885db0fa61f5c3cd87af1e82139408c850f08d6252c543494d923a11442a885dd0fa61f5c3cd87af1e82139408c850f08d62a144a5c4c109691ade54c8a97123629e433f85b908a21adc8bb86a50ffa1e643d491ac8d6f130426284b515050b0e4a5894d0d6e447c894833112b625642ed867f0aa211443e982c30fb1258e3cd8961859a11aa4a6c96116f62dc45be894d066216e4405915b0f4e1304263903b16d60c14226903d1599258646c8961234644844b1496192c22e7c896c92d08a213247b3494ba25a252c88f887ca35f15442dc85dd0fa61ffc82151ad9e820464235512d95322a5c5458a79224319fc26485b9224124d68958934926744b44994fe19fc211aa8d5d05f0799411e19a8b77821a0c8a477c03d11dd157e2af8b770d0e177c2809046a3530a9c19151a58d0e182436048ef8cee1aec2788219076e23bc8d2494b94f63eec53a48efa3521adc88f88ee8d6f44a419886b7129546a652d8fbb14c146961db86770d7613c452f8b47166a24f48d1c3311eef3ddc3fa519b831a26aa8ccc4c11b09464e34785a2a2cb0cc48aa516386620ca449a51498cee19d41918693067d25864b080d516f52d36303860d16990b461689128a28b1aac358869109a923be894833112751ade7dd894e8abf181c3068b76849b0de400b86770d2212fc82f82b702050926303860d152500f610c83b7230e093421b83bd0836092435b84f107ca0f8c3268649051a16bc01e855f11de467458d8b23044e2c2a890c6a508a2468a2afc5af051a44842af91492336447e2a885dd0fae3dde3d7892d88a240ea2afca471496294c113c451207613246b79042807b0a341238083044e08641db85c10abe00f48a2892d1eed32fe2878cbe9eef2bd418689aa807b1a440758053007a267e00d82bf0ccb117c33a424988360ef421b8083230e09240b1c1630a8d0926326828d1dc6461c6a78219076e05a4332824911de267a3fcc4510ff23d024cfc28d1dc646744cf424984920fdc1468ee304320dfc8a4915d1eee0cfc7c091652246466488f4f7786fe45248ae82bf064604347bb916322ca448c8d251639f02458c8c951a5a2c6247c620c8eb18823d028aeca8b15321144264903b0ff335c4234466584920fdc1469187044e353c10c83b70036044c01c915d1dc61aec32486650cce198433185cd064616b419a833f05de12fc3fc912b1f4d457610c91449f1f15447c785649703143c5c050db817a0bf2540d11d14c619fc3528d950ffa18343d48cdd15013e9e8ae90db22d20c3c7d34f8188be04047c050dba1b62c6a8cac0d51059310633f9194925f00ec1c8424d85260932496d12b125e154489485dd06621f5c49687af19b909368c38c41049a462c0b3824d079a004c11381a9234a021265fc337197d469e3368322a34b10fc05882090ca131066208260a34735bc81d51a18a0205546c15165a2ca245a27fca8b153213fc541519f81363a1a8cec30d061e26e28cdd163122d4666894832d123e0c4c4754c29a2520ca46145197843223be895914711dd46566b78fa0a327247c475830b121546468948b0a925f451c4975145910245148944c29a28e24a23fcc4db0ff2227c4168c291145463e4898a7514fa29cc0aa84fea31b0c4c4c15149925645227bbcf77148d462e21d8f3e9eef3d042a88f770f59461e1489185079a0de41bd836d230e462435b83e10c9a194489e831b0cea162431251899d020fda8c3c2911882461621b91838836193282bd057010944865279121153146061888852a2ff0ca43b4c76906a13e3e7c785dc8bbf154c30685dea2fb2d2c5a8517b81e6124a8bcc4c11af145de54b86d70b72453a8bac6071b29436e49990db162945ce06a8f6495530c3c5545171964645be1808ae69f4f258c86d8b909f4724741968a50823b292c4868a491f4604747d3515da2ba2c2a8b6c6091fdd45ae1988329125d45a65cc9167861e2c6a8b2ca4b22c715441968f78a2c32e648afc30515b545761878b7ca2b71b5c3fe90429e9b3d3482851599f1e159a8abc5510bba1f4c3df8567128216e449f48ef926e0c44477499f96460c444cf5155865224a28a9c331065224ca8a8c30b10e1453e3fe86a4a29b1e643e884690cb217728a5c30506222112495d14b06620ca4495514b92260cb45235149a25229e28a3c331225145165219143865a243a8a0c91b065a293a614c0d5185144fe0c68d40a27b0a441ab513b860a2b3289cc305111944de26484c3168544d626188b0a267294451f83091535310e46684c711853106031808486b70cd41ad4c29985231042938c42a2632214897c873061221c2896c30f12c544ae194912990161f3c7a351278662035438a4aa9860a2aa2892c5db1239448e26484c3150d44861898986a23f294c88f85bd12f5447e5298a4f208615447a685dca23b13244425073812a41ca3c0c4070f013b860cf8ee09b67078c6d94e23812a))) (q (q (ReplayFast.packedGroup 6 0x16bc8ad51d5802a08b28e9c9cb14da47461c1805b0fea1e2c1ee514d806601b21f2ca7d07ca2c3a7d6cfad229926860c3818d04b60a344d050518b66414225ad03d09692676188899c896b12d4886c33f2219473e3068a4ca39b180c8e5c4250b5e19228e4c56519ee410a8e3c79f08dd40fe81f83dca38b0a3432751c38d2e137425a51bf94d646ee3069054a3430adc8a4519d96062b161808ac4953f0c1454f4a33948a0c245195183881e460a8c9c33d06ad1e1620783c6823f1e143cc811ea31f35cc535516b8c1a3fbc8b2c33506ad44ae1878b00a24f17048c95089898a2cfa48ac911122a42161c190849f1f24441c18f8e9f9f113c7d3c3831f15047e237811f07b935be15b8fd4930f16f44c34c418a0e360a540c373082e0f1a4dbc41b0c490f961808ad085a30c344db411d807a095c08e83e504ba097c14690fd05a21da60898f0285a30c8419282bd225606a208ec03d04ae0edc771811d0876151c2a186bb02a2130433383270642043419a8fcf0836193432482770b5e0b44495876922fe456c58742d185a245945b542d18ed20b4482188f39ade3d023b4c769237513fe3019054824335ac496411d807a047419386670d750476771803d04ae353c1db810d2256044c15f8321066a0cfc7c0811d125604844798b7509fe2da2479c8f3061e2dbc280908891e747045874121a31e291a08ec017079a106c21b8015007a0edc08e812122d645a44798a81051a06a412f8057061e449c4ad48f3a3462c42090c3b7007a005c1e684370836047400a8fa718820ca45408277051a06a412f805702420c3c18688f298832dac1988963126d2a0612d864f030e46fa08ec11d1496245c5478a7f065a13fe33f919c823b13fc8918a81051a04748d082d1065a31028d0d1a1238319fc389c5011c3d04860aa81210e260d428d0d1a1123d047652485010d12047470f4a8184b6193c87e85af0b862a0212bc29104b609748c283e504ae0f34333801702260c9a8dfc5af23791c4e3898766a37b154470b51bba2b6294a82ac55120a93f3e1498fcf010946e634a85aca36f330c23f848106da036c00d51b5860a0c444ca44ff89fe293a8d9c50f09c946c62dc8a60a3471a248cec50f1c3d444e00d80e72225455e8ce8b22a2a7337458a5141a2a6450227fca8b1236055427f512b801e044a7c8cf7717312dce7af8a4a8abf0c3c7af8b1a807b00f410c83b71f2244148d991b70abe46d48d18b729f5b0c3c1828aa096e744ac586455fa36e46cc6a78219076e455c7d6806909f208648d1821916e63d1c33f855f0a021f5c3ea87af104240ec2748cdd0d8a11340868b6d066a46c409c51b7a3663e4427c8219076e46d48db912b1dc62c3a8dbc4f9076e3b8c8ab8b7f1f762dd28dad1b304323eb28d9cf912312254459a806922ae0edc7af88d8a35b0a24130519188ba006a882c03d1f22353c10c83b7220a46446b891ad1f5a01a427c82190aa244a42ee83290fa61f5c3ea87bf0f5e20848d98b070876423c324837f0b5e15928d9c501207613a466e90911b1611340868b050c1a0cd409c8b09236341ec34a8dbb097d46b66b884f91dc60edc7d6912b161d3eb61db8fad1e8d35c68828d70a32300f488284f91dc63e4410c83b7235a2df46b8919106522c2a8c8c30f232146b6882806909f20edc22891ad231610ec1de908f0a860dfc260846907221e5c01c87a7027246be0868f40a35b13e47718069076e46247af8d7122d1462627c8ee311c93ed6296846b02a203447da5125861229327c8c219076e449444091891e8e1f447d687e514f629f42dc8f90a34716e42ed8f910f9e1f8a8c4c4f91dc53eb6228806909f20edc3e987d70f361ebc7a0810d02720344236837f211e103c7d64f918c0e3e44318837f084a423a8bbc68b066e1b0a8abc4f902be41646f59048a29b291c1848a34a28f03b409c512589f208641db8ee3110244148928a7d0aa235c42ee8a470fa61f5c3ea87bf0f5e20848a38a750876423c324837f0b5e412a8a3c50109d2362c88b810d066a41ec51a512589f23b8c1db91250876423c324854306fe16bc260914d0ffa410c531512589f23b8c03483b7223e3d7c43e511fa23e2a3a890c1c10b4d441620d83cd06da3a048474fad879a04e400b801301d93d767ae8a789ebf114427c892d0f561ea43cd87b31ebd3d7654c84f915164574264892d225a0dfc3d480d10f663d726b8c06909f20a447a8918507be4622678c4f11dc52e8e2688b7b8d2212d25b8c79f0f852dae67d8f4092cb0f8c35d496388a2132449689630f55254e48c832d1499254618788a6929f0314089494b860a2aaa49eccdd1ae23eb249cc0ad089123be22887d30fae1e6c3d791ac85870c2451f403d91de00f46a783b7129a0b0a49ac331065224da35bc5b90c650b4648f832d14a50b0e10c82c309e233c435d86670cc21adc49e893505a244a419889510bb615442dc87d30f7e4412168c66105a2451c8d784c1098a12d449c42d18cc244a419884510bb6181c3e98ba30f36143c4a984b5098211ac1689156926b08644a5893522520cc44a749358432451c49a867f0aa211442ee87d30fae1f643d782a91e82249c0868959867a41ea4a6c41b0c41252e8a38964927b232449e84f10662035422888110f3611ac2608543087b10f421a80848d6f) (ReplayFast.packedGroup 6 0x103c20d8f510ed201648a0801301de044c1b6837b06f20edc08b80d50fae460c14691572292468418d8979070630f461d86bf187125e6561830116011f5e1db8059022a04741e4840f08363d448a08951022f29b422883831022202c3f9879b0f4e1e242368f41022e0f7227dc2191b01016602c811509f604743eb905906620edc4bc91cba0aa063c30191bd0b5e1924325840f1ac9462e086832492f30cc41db90550c1a180c198921307c225d63268649052e16bc8de818d12f217044ba5185862225ca08dc4f10876046c35d8547230a199c1a98d69064247540895059866203541db90591022359c3cd91eaa0b30cc489482190c1e304618289d28faf1f5c08a84fb023a016419883b7182213c421d8cf110221efc9148a0298230cc406a83b720aa204440586030c1a359c3cd87a71822063c8de82d30b5e197423584c10d6224b45a44c119a9e280c69e83cd06f6449c4ff4967925a289a477c18f23791f5e08a84fb023a016419880d524191e16260915a89f7016419880d5022a0f241e5840f0836006400b81130fae08b44088d670ffe1e6c477864d0c9235a419385af06a60a9c33382d30d7613ec2a484c108d61954352818f0f0923be08a87688faf0f2c00b83c90836103c02c8331022a0edc7a88663a3b61da208fc6910ce9046e1e6801309e2462c82c806a8233016c6084059822a353c1db8059023204742a8811b0666047c87383e10fae40842eb921f1391046e1db90550c06046c32483e10d76482433086630b45046e3068a5d0b82298a08cc1151a9e0edc1e483cb081e106c00b801306f6044c07781191ea225646b4833512cd046608a83c901060f2c009806d06da005c1db811880b304541db811b00b2047490391ca8faf0ccc3eb88ef0f5e130491d920589e248128e5c5512252204440582190f4e19fc91e91afa35e0c9a8e4ccf91b030434153832680b304541db83c90796103c20d91830032005c3248f51045a044c2d78325066a0d4c02c85490982154452a83832391046e08a83b70236047439190550c06290c6c08a5b09e2472a91ec2a708a21f6291dc92d138d046e08a83b707920f2c041801700260db403680ef0233046410c876882333d1c89487d7065a1ebc7a08a450232046c1c18c008ed3044c3b45239a04224b454447698ed20c9291bc73f0f121f5412283db0bae09dc21286030c9d48d63e987bf1f5d47d618789d0a3a308647a351c786624742237c33101aa47d42374e738432183a375d1c70f850f661c190550fe644a430887c10f1243a41ee83d9032239cc04786eaa4670a5c32751bf856e183c19e8693218e0be28b5c3830fa61f5c3df878b21d208f41ee49158bf615448df8383246a48cc48c90210fa61f5c3ea87bf0f361e2c410856522d616bc35586910d62130448a5235a46a46fe2fd8911066646fa91ad231121a48ce1998236a4630cac11b522f8a0e1b02916c69305f145ae806855322d60e0c2b283dd0b66016c48f516b8bf625fc14b916aa45717f44df4a818bf62a042fe85a72456431c307522b8d2e17ec54085fd0b46169c1bd81c1078e020c207829d0c9d274618289d0a453063c39d522798ae1892912c33d24470a5c1ab52218d2e0bf290fc6030b82192290eca8f1c6e2a1a4aac5510b5e17042b389550f761f3c810521b866a387a90cc60f067a475a39dc5511fce159c1bf85af07ee192432880570c0609dc2eb873b0489451e0309146a42f0c1444a5215852e1932909cee3140548466b2835ca41f10ec7b6520d9022359c3cd91eb061e2792905c69323dd48267719202a40f0ccc4df52058876150a901c60d1529480621d8648a3ff0a6404251d7a18e441a8e5c43b0a86192426091d69b030cb4264815522b6472c6c051cd8aa21f043c487d520960f648e685d6a3fb10943018648a3f726ec18489bca3f31efc87f8566a3ef00cc0394943a042250a81fc2a91d7d3da633686aa91d724441c18551046e0cac486903f0b5e16f447582971efe194430184250bae3da41ec503f92220e0c2a88f8f0aca08e481f423787061fd440891290f161efc1ee823721d11d4606a833115020edc23791d116ce1d4433b860f056e1a4c69e83c720bb0de482e446f941a28ac1c187f50f3e11bc23684c1089a113c5bd8a1ca25747443a8860f225547d606a8331141a0e0c3fa83050f3e277c237846d09821314226903d143947ce8108a28a3e346ec5b24d3d810634f28f7c5c70d5547b687f91bc8f0b0edc3c387f30faa2a041db8a0f20aa40843018a0b0b82449c324837b0f0947ae0c791bd05a619748f4c6a308d5479e18789ec8f0f0e0c3c350218aa618342eb49678aa229541c187870666439c4dd868b12ce180c306912713911e1e2a887f5102241543c587bf0c060f648e58564823f3b8c87340598aa229541c180590666271c33f878709920f6408f91c9084a20746d5c5af2042192202cc0592251259e6d586c28f0f19fc3c387830f7e339c2b286c30b5e16f43018f7f12cd1c8e199832d137901661c185510fea204482a878b0f7e09bc1ee90e90aca016c02c81711ce616f439151e586520cbc4f451e389821ac28f0c7bf21d1477e18288f68ea32834561818f05521d428eec697220d476e10c9128a3a7272c19991d2a3b300641164d3d881e106c8c18d3d0c913dee02d8f7aa3af)) (q (ReplayFast.packedGroup 6 0xedc3c386490836489a3c3c5510b5e171c47489550ace30c43dd411b9a9e0edc1e483cb081e106c00c837b224e192411685af023615444778511070615943dd87cf204227fa288ca0b09f711442a9860d0d0e408427d87d3103a1f644d086c2816f009c33b8059076e1aec37d83c90796103c20d80171ea2192428885af09e602dc3b4821922aa44a237dc4f9023914466a783b707920f2c207841b06f63d4489386490b5e046c2a885110f0e0e0c19485650f761f3c8108af28a2314444968b5f13262bfa288c7af0fea0ca4575411b82361eec825838314a9046e3d387cf2471045e3c291090235009e08b878500b2009c37d85108f0b103c61746fb8df613c42a38543125e1304041841b230619242d7878511de280a3c2c5af076e19fc82187fd061e1e140af829d0b8613ec4524785823623bc47c46fb876e0f241e5841b2306006400b822d04ee19242d786fb0f0a44244a4896312111e163c284f320921aec0a8866706420cd48bf88ef13e91e164a48909246224da37dc5af0df644243078113064a0d4c8ef8549065e1e1237dc6fb0982150c27987688a23009c08b8059076e1444278843b0a8e150c260892f0106106c8c1864911e6247c4e7815f14a60a7419585c324064152497c3cd1e7e004c04f905700d523ce32485af20861ff435d87a90fa2199c7a0810d11d747441934511804e045c02c83b707920f2c041840f0836005c009864900de16bc288870b923e273c53890492462057c52945118a2213cc2a180ed098204e4821810d11e5144647588f4804f045c02c8027125e0edc1e483cb081e106c8c18017051a19242d78f510e1611444bc8329160624dc28884f31ed925e63fa897922511c2e37d84c10a8613cc8cb87688df71144164c67f22b6410c3fe879908d60b242a887ee804f045c02c892f076e0f241e5840f0836005c7a886490b5e02dc27985430982009c53880d788a2144205bc76904323e3a013c45120861ff43cc87a908d611a42728f41016e009c289810f0e161bec06b492f887600f601e811d211e01a41b6892f04bd25e610c87af1e82043478183248bbf0edc4bc85df16322c744c98b96963324b428087af10461af458f83290fe9177e1db8979096a479c19787f30faa40841878b1889f7154c22887a90fa21fbc7a084fb0bbd264e19491ba92f325e4496850113261ebc54a8adf90461af24bcca4b138e25e45444993899224b428087af0f52208c3d990911b1614b41a491ce92f30cac8dd42c78fea33e43cf82c708d51af630686870d81086e2288f8a822f01641db8117043625e44c9855108a230ec49684e51e82259c086832f12b241544058adf0d7a0aa43664c3b8aa21eb43d787d50fea3d1c19782190c1e278c154868b0fd9264e1db867f0aa211445b98c3b19e20cbc4779055225233e42d785bd0c0608641548f7f0c1e264a678c90109f21aec3309219187b0c144ed4c3b8792103c20d91830c920a5c2d788ef230930e61c18f8498670cf40e091dc92f30edc6198a8f223e1544228892d0a0208643d587af0c1e208c5208d7d0d160cd44bc87d898670edc52d8b7388a2154433f892d0a021eac3d687af0fb21f5441182a71e8e3ef46c5499d8aa2410c3fe87bd0fa2159c11a8f4691df0cbc4774511870647343ce84688437045c02c83b7043614444ce89f5163a2bc61978f76933b114433f8551096a27b4197920d058e33e2288c4510652154482a9129101608643d384e51e821af48e4421b933a26f45298a4b0cfe24b428084c90f5a1ebc3d487d510461ecc7a385111b1614b4295821b0132370a4cec99d139e2a3c1958f76933b114433f8751138e15441958f79101633e410c87a7054e46ba4b1c32f046d256e19587f48ea324b428087af10461d443fa47d79e0635a208bc1170522460c1e482d1823a00f481c411780b2045c3eb8963133a256c58e910520720a34168499d876e24b43d787f506522be24b1c963023a00f481c828d061e26724d0c33512f30a9c1904963876e04740348f5e8faf08bc1db896312f22c743eb8b6292f324b43d587ad0f5e1efc3ea87f51e8e0ca410c8b03134243a24b1c4b5061e2bc23ebc32907b112d64b18f76822f0edc08b811d096a2a3c228892d0a021eac3d4879b0f6644747da44b5876e047401e806920720a347af918d16e5045e6a783b707960de43eb8a71151e114488f81170432130425a91228faf21f42648f7708a224b428081170f5e291441187518686362a08bc38308d21e743e087890faa43a41ee8f47030e015c10c825e80b3045c02c8979022a0edc61980d506621f5c34e91bf0ea2046c500818f1022202c6b387a705a60aa44968ada8ea30f2c8ec87508faf30cc19880d5022a353c1db87d702360f2c2378019045a44ac3a847d79f221f5c0c788111ace1efc3cd82d30cb619748f48566986704541db89cb23a60ccc08d880b151630c63d3892c985f10ec1e44979822a01648a083b7022e297c4bc8d3d079a0f2400c8017002606ac0778c2f0876202c3d3892d168d30be69e83cd06da0d7c06a8d4f14020aae0c78811186230bc6168c331ace1e6c1ff838505a6197415682ab08d6003424587731dfd288e69e8cf1079125e606a83b712a228ac8e3845110223ddc5b3879b173211ac278920e8faf44b45114117822a04741e580170792) (q (ReplayFast.packedGroup 6 0x1c8a3c3c4ed16091c2e53b8a730a1e11ba331c4b50836449c33b83b70bfa1aec52b870b09e624ac331470b8e160c0457644b58cee0adc349867484af29d42ef8a76807b00f401383b70f0e17ec25a82571076286419791ca9077095c013883b08360f3400c8e810bf608b430788e91aca1942474c5af11d120ee41d840f1d0120ee2fd8257004e19242d7883b11d30c14391483b856e183c4ac833d045a431c00a81131a02198417c42578bf620ec8c38256907717ec6b847c3933a456a3c3c03d004e353c1db83c90796103c20d8019002e004c1bd836d0a2208b43078a570f0e144450c832f20aa23bc30685af16f2193c2d3829703891e1e207841b0a22183c52b87872212044c193866d02360c144eb8acb0b6623ba3c3c40f0836183c52b80830a2201bc0d58305157a2b244eb818f0a02321463c875187ae305a391c8ef13ad1c2e5658ac90bbf140423745118bfa3d4201ec027113e177c3c28027096a0ca4385851109e217ec01383b70fe600f43e09229143114466a783b707920f2c20d837b2252415410c860d16f2144432485a315024432385c30f096900f62fd803c8bbf009c25a83b70aa2177c5878b070a0211bc58487230c061c2a225c44b20851c8e2eb8da921211c2e0138d4f060a0c4455089990b8644822efcd4f076e0ca41878b750a0211bc3fa880b16f21ebc6738cdd2076445c5b7844d23862b42288c5af0b8646f40c689a489f740842d98f4c896b009c52b446fa04236a435e42ab973233745c840efa04a1f0a06bc18f031a25aa069c72311ea0cac48640b786520cc419788f8804f353c01385fd222a17ec1e483cb07f2103c20d8019002e004c1bc836d035608b405b80ef174603b408280d714be089c069818f10d5034e6168c7318f231d46098c4918ee31ec069826f011e053475940d7804e02dc07780d70bf60f2c00980170792103c20d86b90a8613042a385fd003208b488a83b70556177c88481131ad20d4c32785af11dd0aae1db8d4f004e1ae42fe91150bf60f2420783cb002e004c00c80b706f6106c077912701ae150c2608547045a14442ef83832212044c6b483530c9e16bc82587bb0f821f3c3f9902102430cc448140d78bf60f241e5840f1a9e0dec20d91270bfa006411683b70bf617f406b84b522122452077c0270bf60f2420786b9016e17f41e58019002606ac1b6835f002e44546a783b70242220427d80ef107611bc19782aa88df11bc48244fb8a8613040768139021a1fe47a083830f5e283419787f48243048401386b90bfa44542fd80b70792103c2a184c107960064116801306f2005c6a783b709f6177e3b480ed027204342ef832f16d5177e7a087f90f5e0e0c3fa832913cd04861db8d4f004e17f42fd83c907960064116840f0d7202dc2a191150d6a0de400b812109f74424307811302060c9c33684bf09b104862a88013002e1da406b811508a235bc38580ed067e19fc09c8321021a0a9c6b58f40816f009c2fe85fb07920f2c00c822d002606ac1b6835f0836103c6a783b7016e297c090838314020f66197818f18f631d463b8c731a8209bc7e58f250f621de2090ca0d15e22d8205bc0270bf60f2c1bd83c90836353c05b91270bfa00641168017076e177c2a883d9237e1d444b1845109f6277451082a90d1604821ecc769022a13ec3a8896307b20ca44f7475189f614445788b5e8bbf13ec52e44b589f6272206bc4fb149a27249188a6a816f009c2fd85fd076e02dc25a80d7168d12d68ae838314d902de1db80270bfa44542fd83c908360f2c1b68013003206ac11680b70d6a12d430785df08a230ec4b3892d065e08dc5b145df8aa219fc2288b73187a0cbc11b855f99f20aa456044b5803208b41bd83791a9e177c146cd6f067e0c8411cc66d0237168c2d685c3038902de05b8a8f14e2273c88f8501070608dc11a8c78816f02dc5b98a69070608dc8b58f47046a08e460940b796e6271a02cc5af2465009e25a8785016e009c02c8d4f0236288c08b91bf22120f241e5891b120a251420d91830032004c1bd836d031e0e0c14b81c50356449c63a8c7b18de15ec4ae411b896a1e1405b8677004e016435d86fb09e60f2448d841b23063d44324828d0b5e046a25ac027016e19dc02c83b70abe1d4468084b48ea3255c48d8af1120912d66a783c9079634f48c1801900260db414b81ab0969157e01380b70cee353c35d86fb07920f2c8c1801900260db414681a9096b297c11384b50a1e14041268b82896b466c63c422787062cb205bc059004e02dc11388e50f0a2204168811722120f24482894508360cbc0c783830c9216bc6a042d192a22202113c027016e2394440822705a20a348c042278f0a0f2420d8f5112a1046e8a0894511e20e0c89f40b7804e02dc1db8a5f0236035c5cc411b968e19fc49685010992089c3d787a90b5e208c3d986c123fa14aa06bc4b515e228aa05bc02701ae0b4414880b681af0f24207841b1ea2035a05bc3b7004e016405b8f5d00d2157c8c440d7876e035c8b480d7125a1ebc25a87f506522c8a06bca4f15321d4454540b79266246a013c02700b2353c1db80b702361e14511811722120f241e5841b2306006400b837b0c92449c14b822d022616bc47483270cda35e426085510ace1eec3e780d71285046e33b811b1a021e1c1f08ee28f0f) (ReplayFast.packedGroup 6 0x243410c8335231613b2497c453236524ae15b892e89db0cdc2768ad2921b181c2eb86530d85241619e860f0d32475a479c8110fe6359c39f82d30486015c80f48f18b8a34aa3c2c6910b5e1aba3a8c18f065e35021edc42900b60f6a331c2b70d2624ba1ecc01b057a433a155c697243108e619e8358824316e45a84059845a183a013c0270cf208e4012888111e20f2c1bd837900320f2420d840f1a9e009401383b700b217f4288812107b20aac3318ee309ee450459f8cfb19b90aae1e4841b081e14441e5837b076e2c8c194880b0f4e0aac48a916e87b32c6c5cc8663224e12d45c18b95067e2b6c0e68cbe824323c41e4841b081e0164288802522ce0f2420d840f0a220f2c1bd8025004e0edc0908329114d0486288880b061e1e9c8a989151551016647883cb06da0de41af801300320f2420d840f0106353c0128027076e01bc0d5822d00b22d1c0908663167e33743d786fb0fe904865158b67031e0f642808751190901664788025079600641168017004e0164307915f0f0a044c6b48335024247023c2c3cb06da0de427b848511e60cd48e086fb865e21aa2efc329065e27c210ec5fb1dc50486198832f120901664a88025804e016401284ef09a61e142a1402580b2009c6a788e907920f2c041840f08360064009837b224e009435c84f70c9201b42e381a9076e0874207841b076e1bec090851104be08646144121881e106c32485af11de1a741db8d3d0bbe04844ba46fb92761bec19891db04bd0096013805911d20f2404183cb00260de41b6804d0032106c33c86bb0bfa06ac88a837b1a9e449c25a81cd076e009410eca5b0a0211bc52e4025921a177c28089ff065e063c4779055225231e460b8c7118fa2ee4137821d004a36ca486cb450c1a415419789fc91f30cbc4f6470b865e063c41d46fb965224ec198870b20aa18345104663899e2dea02cc0270cf2016411cc4ef0f0a151c47483cb0032005c009837906da243437d911280b323c41e5837b06f200641e4841b00b2353c0138679076e08e4547850108de2a546b7811b148219b434a8a8719ba1eb43d787d510463d1c7de8d7c8473009c11c86630ed317f433c8f208cc723c41e4841b081e08e428883cb002e01641db8769043224d489444ff9ace0a3632d82d2847323c402c802704720f2c1bc836d09ee121400c8013236e0f24116837b0836020c6a783b7051a183c479833511f213fc1978663145113fe2a888110fe6202c27f87d50f4e24ac8f9818f0ad10a3627b801300de006433c816b026e0434146891910161e9c3f987d5102215448f891f3031e15a432e8cec91e735a40928358847323c402c89490796005c1e48113003208b41bd841b1a9e0edc479860f047224ca4a4c33112870cbc48449338dae1fcc8f884ff103a1f548f9870b12be140435e492fa3ae0c82495c65d20752466194832f13e91f0e34b85590ce913ee19f8d6882c700c4035c0a100d5045e2878501170d016647883cb06f60de4009801700320f2420d840f00b2353c0138679076e045c288890d045a183c0b184f7236e1aec26084fb11f248ac3e185af0b7a193c14b898482c70f241e580190836103c288822d0c1e0dec00b8d4f076e044c6b48239066a198c4e4891915120ccc8e0411791e20f2c1b6837900320f2420780270cf2058c02c88f107960dec1bc801300320f2420d8d4f004e19e41db811709ee46dc26084fb10fe35bc47cc11b0d2a136a08bc55107960dec1bc801700320f2420d8d4f076e044c47c81171256254a08bc11708de140452543f789ea0fda496c9c70656292a11cc23904990fde033838b07ed0936116832680b3009c02c824c921b13bc884911280b323a41e580190792103c20d8511045a183c28883050622216c422805911dd1f5e1878305110d058e277854702c61bee24281250d7617f411687d6849b23c41e5837b06f2004c00c83c90836103c4868d4f004e0edc49684f7236e1304187824d065e217437d8311125e1ff482185af238a211a497c0190cf21f447a38219051a2bca496c017003219e4089830f0df624c4495cd6f067e469c08d491b8cba15a248ac2b7209d24361db81150662154447883cb002e23e63b482191ef123d60868325866a0c920b1c4ef02c523ce1e58019045a005c3b448f1804e23a633c85fb1e0920ee40885699ace1efc169811d0ad11e1e1bf84848e470c1449146fb8c1a1bec16590548e170cc43f9855111de016c0c785af246d1bee2d99235204113fe8dd8b9687c30dfc7f342578d2a19d2126c8110ffe1304828867f22b63e842d78305132e2bcc8908a9c82c7020c2078162823b0dfc0688484822f0d0c331403da08e362a013c027166a045c08e803d004e35cc385411d849a17ec01e86770df61aea08bc24d0bf600f433b8d01004e0edc489811d13860ccc27f8ee3022e0f8412b921f20a913fe013824d0bf600f433b8d01122604744e183331a9e0edc69e83cd06f61c8c27f91268e47009c01e824d0bf619dc6808913023a270c1998a77076e46ea126c03d004e093452b8d4f07920f2c20d837b224e103c288870b876e2ccc81087d50fe60cbc4fc46638c1a40846d48fee849b0f2401e83cb06f20dec25a833f0836353c89380170032009c1db8663045a35a4190810d0cda093438591e50fea1ebc3c390ff0602))))) (q (q (q (ReplayFast.packedGroup 6 0x23242288383185211b227dc0db09f61e1643589571f7513ee1588c2f1f21118e4f3896b13e10f664538fbb07722baa120c5010dae257440e8fb881b713e410e824111c613e410e84fb04821e1445480db10da118c2a885010656256c36b832512ba1ebc40e85d516f6445c0868ac9054e0adc4798a3e81b713e410e886d0a021a4427c821d0cee0cac36b87f3103a1f0435e88cb08ae133c49a8f7501b603841bf83891fce0f640c78a928f0b13e410e824110da13e410e84fb1af60ac4120878512b61ebc46589a1985e2dea3c2c4f9043a22a4120c4f909f61e141208501190a3d1c4e585df0dae202c40e87a7222e46944ef82b718f2268450a4f4784821e146c08d718dae202c40e87a70f9e257a642c2410f0a0cac36b880b103a1e9c3e7895f0a0213e436b881d234a445c40587a709f631e44648b7b021a2b2463ec2b7112931e634884f90cee115c26789351eea036c070838907b223724afc5010aa2181c363895f0d81090627d87851af6217c15884f906561b5c359880b0ece1d043d38c8502a231e41208b7a98f323247dd839500ad1e163c2885c934331d45644785914e13ec3c289a10aa2181c4ae8c73865e290a4aec5010dae202c40e87a70f9e1b1c5bd85d9066a25724d0caf50d2213e433b8aed08ae133c49a8f7501b603841c483d914862bcc2d888ee8f0b279445384fb1af6140457686070f0a1b5c405881d0f4e31cc36347858a020ac43038bb913421e1411dc5510c6608cc11d91591eed1e163c284fa9343181c27c84fb1af61404576845105621a4433b84c11342043463e49a193420c9c7af80d1043211347f08f7680af0edc13e832b0d661d0412280570fba1fcc3e08fe70baa0dfc7a38c788483043419381370432015c1204c3d80ae0dfc1db8f4693d70cbc67d44fb89f6043427c821d187a27ac436850110ca1a2472087af1046445c71b86c1066a181c33189de93d714044f58d7113e530f627d810d09f2087461e832b0dae202c40e87a71f22140488b8e4109ce2b5c32a921b0cc53e46195880b0f4e1b5c40e8501222e390427386551c3e1b0419a86070cc62b5261ec4f9043a22a42808c3d0dae202c40e87a71ae2139c58a86550c0e1b0261ec4f9043a22a4280832f187a35c44e24c3d856214046b88c3d05b2038c5824d718d1239043d788230d82181c4534c8584fa0d446428d710fb933ee67d8e40946f1a243458a3691e7063c4794f8f841a40c410b4f79866a35a227dc4fb049a0c9c0c29149049a00543358327218e3db45b14f778aa217627b6c10505f913ee15b84fa9ebf3ff41264f5d9a7e412a120c32b04fa09027a8c18b10853d3611d86329e8f10941f741b183623292782c30111192b26564824c9e07106c82e83cc987b114461e4c7d98fa139a61ec4e70f561ebc3cd87f5187a130c432832b114130f62288c3c9d6711b45b8904a940b2814197818f23f2204271cce3915e93a06197885c9c732adc1808a5e9b6747844084d8186520cac4df4963916e290c44e83b912c627926b8c1871a8523ae0c58cf08ff30ee41c190a70ff21e7408687d511d535be6ab838e9ad7291c47789e89a7b2a5c10dc383043529261948a48830709341938015030534461bb83b483070064230818299e30e0c8538b710ad5305e0088015182d03b609a8137006203b265fc30b110d321619a82191ea531f663587aa98f71e7c61e4c7984fa0cac8054c7788ba19d263ac10d16f531ce6378b7a98e3140422882b1099231ac3d5881f16f6362c637c10d066a43c2635c79b187931261bf83ec985f04346174c438692387a61ecc2908d530ee13e901098630ac4617cd5d1a8530a606882d895e3297c5218af1137d305e07681389827141c8d24b63867e0c8a56fc7af15bd2b26008801516c52676564845113392ee63f287e30fa2339c36086c70ca63efa5d1c32b14a52e66303868b0d812e5e20c83c685870b0c5284b9592d629225c4c45109cd04e609a8139013e01ba5c3c60f218e2564088833d220e0bdc34c8104970711446764b7b88a2401a5bac91914a60cac4e74b73899222ca5b5cdbb1a212d8e07689a096c3296c88e8a5696bf437c45d4b51861e0c444234b47861a215a5a2c9f722612cee71b8d7d15b12cb67208b6c963b333c635852719a52c6e4fe832096332c6489b8c4296332cc45a484c516752c1e1d685a695ff0cf408282f695e30cac5404a4993820cac52249c5938a0cac52446838d0a1a0c51b4adb937e0cac5214acb85622af607182d8952f272c1958a4e949b29bc54b8a4d15030ee41924a23944621f2526c9cd06562942511c4c710f528864fe8322941b131c4584a0b822209324ffce41143d27f615e82bf003527de4fb83410fae0c0444c49f78fae22aa4f6c80b0f4e39042758afd07722c524eec80b0f4e390427588d3077222f24d0c1350272027c0b548f9865223e24cecac11333202c3d38cec93270db41e349798c0e42424bac305112125ae1dc8fba8aa7154c3068fbf1fdd257e32a83350bb2139c4aec2192315255e1dc89f692ab2564307810d218e390488386990d2e2e224a8c6971c71252619e91069277143c881493588ae133c23f49338c1216dc318490d8b5216942edc41f075913a619a8662864b202c3d387f30faa1404274903b021a196432a85dd1c3e086419244ed8bb6) (ReplayFast.packedGroup 6 0x18d215ec68908a6143c15e44ed8aa222f427689c71436229c4ed44ed865621a44ad880b0f5e339c3e784ed0c0e015c8bb818f147122f65888a4b154a229e344845311f242b244ac2b1157a0ac406d88a310ce0cac44a869305ae061c8de85af1179225606d82b1114e228c4ad832b0f5e22540868b62912b202c673899d112a2e0c88b850f16ad225644a8b68914f0ac455e84f9043a036c45189571862229c0868a1113b6286c512860722ee11442878fde92af0ac433b869303060b5c16c8111006e041417e8ecd03fa22f626a86ae914f036c27c821d114613e419582b112b61fcc40587af0faa339c45382d7030e015c27648a795ba2e1444ac50f222d21a656e8301151913a651c8b991519130e6d48f7682ef228c195886681b7130c0bb80db237e13a443491bf0dae202c40e87a7112a1ab446448958a022dec44a810d1ef235f2434c5510d2221a440587a70a0235c454088bd08a22dec08688a7112e0f6444548bd8aa2281427c821d119513a606d84c307c222042a880db09860f840bb91bf10d2202c3d385011ae22a04274845116f6043451888a78dae20743458d7d19f20cd48d444e994f60f6453244c382ee036c27484c28f3711342b444e989d213dc45388d310161e9c36b881d1c8233743cd810d09c6086432d88f310d5229e2a88d7115020c9427188d507b222f2274c8a711a646fc36b881d0a0213a419a880b0f4e39040868d68914f154436b8811103a229c1ec850115020c9435e84e316b2281c347818f23f1229e2a891bf1ae20c942718b6d15ae114481f487b85521a343ec44c382ee036c261850110f60f64440855115020c942718a6690f746fc51b86d7101620743d386c1110215443038a850df7114c271903a857b0aa415e417782ee0cbc42f417781b605dc43a83e18d2219dc1588d7b18620b5c16c86ab0252037c092812b06ba1aec1038e490c86069c30082a10032020c1c891ab07dd05de06d8519098605dc1f08501237e1bec197887b004e255c0c6896313b225c434588a692c7140434488a71081255e2808957140e27641dc868b1902229c0d249578a021a2445381a512ae320243dc6770c023c844b146fba37e140451b86fb12d6229c421818b10b11bee8df8a370a0221ec01388a7034a1bea453cf63052e171c0a883570d620cd42608fa50d891bee64083b910ed05de261817707c31bec44041778986146406d84f9043a46fc4c48176857b40145cc417789f208744b18501237e21ec19788a722021874436850109f2181c64482cd188a03840d582bd02f205dc190812502520cd41ae827707c1229e453886c92c746fc4b18989859625ae4b58607049227340c59101131125ae51b85010d8220743e88f77046a21624b1c501237e21ec197886d0c0e229c880861d19120b346228fdb006e39a2453c8a712e2276434586a8914f1a24354884090f714048df8a37114e440430e824919121b0440e87bd0f52406c2d786ab0cda35740868e4110f5229e51b884311061aa630385bb0d8213ee70c901a8987036c8df8677056230c416b82d9021a061c09580e3024a04a435d835906ba0cd427d84c30c02190c8a244fb8a0213a440e87a917122322274ce371afa2b52261c21d06ba09dc1ac83350a020f84261881d0f522e2459644c39c6e35f456b43e18a023eec30383b70d8e2ee431a881d084a1ef41f083ee88df130c84243d989f208721a2c3b707dd090e2a787ee81b7036c2748243068a22b454088b6868b29241948af08487036c1ec84e904860d142378a81114d11be580886912c62bea1a2c0db09d23a0457889e7065e2912121c24309f614041a28a810dae1acc405881d0e821e9c88b846f15062b545c782b711ea482c10c89b5143a063c4b5446f90161e9c36b881d0a021a2471b879b19ba39043608335218e138c08686030cc615342a7832315ca2b8433685c10b490d16280832906562a5c4e28a4d077211bc66e89c90f5e1ea435488230f66130471b83450a5925ae13c823e89f7090c52486d7103a140488b84fb0aa20c942718abf140e1a4c52486d7103a445c27d86bd12d6257687f88ee89c7202c3d386d7103a1a2471b8e4112ba138a4b5d18f1499090e4b589e50a0204544ee8a810dae1acc4058a4f162a1ecc40e87410f4e063c3448e370d8233743cd8275080e086411f8243011a0f4c6e18d2693bb0cbc54b89c50aa20ee4344845319ba1eac3d687af0fb21f5441182a70bba3ef471b496b8a022c044f38afd148a15443448453065e387c4f68cf912bb0cd408691a890d31a4427b84cf126a1abc1bf85af1eb913a61ec80db0562226c2748d7b0a0222b445b83b9150211bc195886910da218c35484c10ff122fe1dc823689d3140445f84e9065621ac43683b908de35cc43444e98a021b5c540881d11a6445c71b84e9112922fe28088bd10c21a24229832b13ba31bc70f478581a2061c16d446383fa1aaa1ecc0db07b2118c45f886b0a020cac36b86b3101620743a087a7222e1e140c787dd043231f447ac50106420c9c19a810d1c3e238e32a84e68f0b140419586d7103a46943d9827d14da10a42958f8d098216bc3c248bf9ae20ca45ca479b9c8223d471b47859a562a4227dcb5b158613a471b446388c62bd46b8832f17290f6606d83d909f635ec3c282b1065635c4408879b117e)) (q (ReplayFast.packedGroup 6 0x140474081859c3a27dc19a81848d7b27847b18968864b140433f818f065e1b5c35983251c3a20743a083350d820d542ea88d889c71eb449684e30d7a3042271c551065e0c9427188b08f5b0c3c4f2855106221404197830511de0c9470e85b309c60cd4589899b12a22a8a3cdc607125d1e16228803d8ffa1fec3d48ce7007a139a37dc2190fa23dda374c18b11291af630790c715fd119623288748d530c24521465d8d4623ba32bc26701363692267c46501b6017c267867908ae13dc2808a630cba0434501818f065e20443fa87af0cae139a32ec323064e3d7c19a82190cfa1a543628e1f103a0cbc3e88a2b145218347bb455393ee2212267c05f09ee036c23284cf0aa6183c4ac90c7021a252433586970a021aa435e87af13fe139c0c7832f0cb2197441d46bd90461fd41978a2b0d7a28a2354c50115322a1c54a8adf1c81154e02f84f701b61194374810d0aa61aa45c88ad9143e1544154868b031e0cbc408879b19f1154e2808a8710d2390419a87ad06421f5410c85528dd314041918327066a086459d881d103e1f4436b8553065e28ac4f18a1f0aa2114c11f4553953229042a885dd12d60ee42a98a9a8d53114c3c2455391d229c2267c05f09ee036c23284cf1232204440587a70a0223d410c8553021a27fc273818f089a195e32c891a8aa71b5c40e8323066a468c3628a1f0cae23ca267ca99139e294c54385511312256c3d786fa88cb2af402f8c71115d0e1658b832b143d0aae0cb819f003509066ae812505b1061634c892a811b0cd4495405f81b62d2426780db0d52061402f89cf145615440468667056e278c228823f0f561f4c40f896712be0ee451684c3141d023606d8a2b08a21404046810d16f61eac3d687af0faa208c2a98a29047e0aac4f1423f85521a2c3ec408d92b20c8c4f1833505521a2c8028d7c80bf1aa4267808d056e199c15380db047e23940c7832f0fe61f04359875305a6119408a85511b6633e4343805f064a1754120423f81b62a6452085510d16114428087d90f561f4c40f84e512be0ee454d84c314e102360c286a9099e036c0468a99065e140436b880b103a1e9c5bd810d12b20c8c57383351af9023608a88f9065e1b5c4058a81103a1e9c3e7855300be086447a405f831e0cbc3f987c11fce0e1440587cf0d661d0447785510bb2442c11f8607011a017c37487cb03e616fa47cc0db14c5236613b823e830b036c43780db0d52133c0c282a7056e23e44c4880b0f4e2dec08684510aa2236467c84f9064a090434585d511e629020c2c0db11ca036c35484cf1312202c3e787a70dae20742a98a81138a23645388b6504822dec47a88ef0d2e180c08690c70b5e16940c2824c938b036c35484cf1312202c3d38c7501b6133c4968327049a431c4e248d9931222fc46c8b02938b15444c4880b0f9e0c9c10c85d90c061b5c40e8323066a061400884f9228e02142808e1f0cfa195c479921d24060eac2d6498992322e8a267c4cf131227144b8c2b1125a25c24e2c0db11ca036c35482b10cf614046a181871aba04345bd87ab0f5e1efc41190e911322e6446084c311cd26d61c186eb21d1268630385bb0469262635480db10de0ac44c4895b0f5e26824cec45d1fa9262606d88aa930714045bd8e3b1af925c6307833d218e24ac34c8afe92d7181c5cc8da90bb1258e1ca91bc92af47d48fd492f8b7208d247cd171153123665628a70846b08d436b880b237a1f943e7863304623dda11dc9d7060a270a11ac23b0fca1ef43e8901b046a3dda45ec5b91195229e13190a2912b16f4276473b87da0edc39d47858f0a15444f58a2a8f0b33ec19789ff13c61c3643d87aa8d53036c4664611831e0cbc54f8db31551157e84d86a489db1a9467b901a89d316e435287fd0f7a1e6480d878508d5133e06d88da898717ec68043e196e23f9a11bce110f7505de19a886881b705dc06d88d882ef036c11b84c3046e036c1f082b10d2205dc16b818723d9130e43384c310fa063c34891ec89870cbc43e42bd899e1aba156c05720a908de2a880db09da46fc15682bd098613a450d8ad314fe2d5c0c7868b05520ee44088cf9046e11345b484f70ad113a62a8868908a6143c67f855f14d1130e2618a1b065e29fa261d1bf0aa2143c43e8453065e28244ed83b910f63c6215ec2ad09da036c33b82b118620b6408680e30256049435d835d06b2180432183350d6213044348b570ff22da2156c0db09da46fc27c821d112a0af408a83410aa2202c67382ad15a629fc5c2868b0552181c5cc8cf909be4152156c80b0f4e339c34484530a1e468c67c84e90d82139c15682a90c221c3215ec551057a271c53f8a8d0d52143c3038235098613a215ec32f1436276c15e8a248d5329fc5468a370a1e13a4354881d13061ef488091191511225627c821d09da46fc06d82b118620b5c16c810d030e0344071812506b20cd44348ad3170a2da4345860708a21b0c40e87bd0f32406c23585af23c521a634484530a1e3f7c36244ed81b6225443484ed0cc60cd445344ed81b6225443484ed0aa222f447c880b06021e9c5608ad3077224ba47cca3914fe0cdc8d144ed81b6225427c84ed0cc60cd447c492d802a282a47cc869114f468c467486991f224b2276c21d09d91cf62a8881d10421ef439e87d10db23f9c12285d7187a) (q (ReplayFast.packedGroup 6 0x2dd41f2845114062d5471c818315f108d627986bb07d641220c2c2b70cce0a9c02f84f3046a1aec15f8b5300be057c279855112ea061436687ed0f2e1ebc23580d1215604d41f5810d202e442215fc2b116de2df40c2850f0e7508d615b82b1054e08d415b89f6846b294c53e8a9915362a1c52085510c0e113c344823481db0e0c456405980be40b402f82bf01da016415b82b11c71016602f82bf00b203b60af80ed063a0d6202cc2b705620a9c02c832508820f844f244418cda2572192c325137d0f8619484510aa220444fd887b13a50c96228855114b228c4521868d065633e202cc2b70562016211ad00522ed016643c8f0515d9015e02c806711ca08d402c805700ce0c921c2c43908810cde30086ba846b016403388cc80af01640338b53046a015c59c823f88a215445018a63065e204411f8905157508d65a980571672280c02f89710cf6130c22884f31ee2057c11a842507d642ac068846b0f3a1e7c3ea86d90fea2d54303863504663dda11ac45100be057c27991090a9613f424a849d1ebe043427387af10462d545cc8aba80af2d4c50188cd00ae017c21d85fb1d222dd42798234855b0f84853423588a21b0c53140579406233402b8b7500be13cc57c845116aa060e303823480af015c501417788a21f4a02bc05f09e62be4228895b0f3e1ebc23580d105b6061c6ae810d1e82015c5aa411b86561a2c19b82ac80cf40b402f405980b2019c08d8183064a2e445b3844f0706143c23487970f4e139c0868176864b1fe4460418380b2019c466417780be057c279824d064e04dc0088ff106b9046e08d818502ee1fe43548a2a82ef283c5ae89671605046e5b78a1912ce2c3a033c05f09e63b8c300806702be46fc7b1811b021a05dc0c18451064a089c85387970f4e139c28788d28307060c4d98a7906062b320c1c183136229cc1818ac68307114c28784e70f5624bc52b417780ce017c2798ee30c02046c086815f1ec619dc1ae82d905ae0d64784864301a2061c19a91091ae61aac27e867d02ee11447b384e682ef23240bb881f0d8905de3df901b134a16d4599411b80be057c2798ee32082020c90840678236019c08688c9044e429c3cb87a702ee25a450e417788a6143c273411b80be13cc7718601023605dc1c28b0514e60c04563920b061a26c20bbc067021a05dc3fc8aeb149221a20bbc18302ee198a0c1c50f08a6060c27387af1046445c4ad89d683071c34523411b80ce043402f84f31dc6180449681050236060c46183858ff22c9a0c1c183064b1fe4456418388a6143c27387af1046227c88b832513ad046e34986ab05ae0bf42e08ff880cf017c2798d5d049a0b5c60b405980be13cc0c1838502be1bec21d85fb0a8e147c20c8421083a0fb41f9805f087617ec326829709e6057c2a384c30cc2358403380611a660e442e6801900b2046a37dc8e50df62d0a39dc6890aa22dfc53e86070d82207440f87d110f63ddc7398ad08df71a244c086fa870b239402f83850bf63a445ba843b030a13cc39d8a8716de287c361c18f0d851cee5ba88688d8717ec7c587f306fe1f0439d438580be13cc44a8185070a2c94516896717250e1630383850d121bea1c2ca1f162e0e1411a42ad8c0e09f436183950e7908d61568f8b0ac608d24c0c60716a925d6344868b15b1225602f84f316de28645878b7f0d120cac2878895030e063c16b8a7c92d717ec21d8d2f004a106479f4183916e017c279821d0305257e28f84350a9503b602f815f09e630c40764345887a0d124aac4fd087a44220c1c1830cfa1a3c4af8b41169a1bea0c1c6770306043445c860712aa22c24b4caf5167e259e195886892bf181c37d89fb01b62cf237dc50f12aa1b04086881d0df60c9a4aac6890a1e114c7ef86c092a3020c28f49498c0e386a497c55110f62aba386cafb16162a845828ced0aa21c32438c7c122311aa65be8b2316ce0cac7d3432589ce1ebc4ad889e830b11442298b6e81b716c4302823480bf036c0c282b1056e0c9402f91611515017e438805f064a061415b8974864b061419286a9125e0adc90b492f864a036c472491ba27629e248cc67f065e362418285bd0b7226545728e1f0e170a5c8b246a9830a0c941588880864b061415b82a70ce6017c43883250e163042192c87100be061415b8325099244e2192c8710d52017c0c282b7064a3042438c871030923e64c08f6314f521c615888748d7b0c4435e46a980be061415b80db13ee0adc158887105621aa2385c4f70aa21c2a47ac62f1c41017e06d886f01b6061415382b10aa2017c339888509ee1c2a434c50f10d123ce34a867511b3155c86648958c0e09f439e86c090d3114c3fa91a30f5e0cd45bb84e690b71f0c00d4185830a22ca3e9cc7b12b51eb61c48484899f00ec1c784658032069a0c2c4cf08ca06143d6850110d619fc0c7832f1c3e20443fa83350f7e1ebc191810d09ce196435185668f5b133c0c284650cba217a271c85d0612216a0c2c465099e036c27187d30f5a14042ef81848f5b1eb43e9c86b0a020cbc182915b1c3a1fd46c183110b6616e419a87af02a225544ca8f6315c91eb62ef8501061e38743fa8b15066a1ebc5bb8e4089c7119426780db09c61eb419287d2907725bc7b18a168fa7241460843258a020cbc84583248e3f1e5438f47ad861e) (ReplayFast.packedGroup 6 0x8d410d855309ce438c09c810d0585139e02f86270a42045409681251aba093462e8c151896006473d838507961c3c6418c7f0f2a023c1e98d28858f017c15682c9004a0b1c2348d85070111a602f84f30a8a152c21c851e888310f42a543e589e61aea164c2c91175015e279895f00ad0e060928b6285930ab409a82ad1b0a017c2798ee30c020ab40128b630592407449a8125068b0fa42a542c980be00942798ee3055a18045b180570a3e10d42a58125058f3e4c87142c3856e089c226899911810ab6046805f004a134c5af423b8d121a1c5c64235950e143c5438ebb14e1086e5ba821a844f21a45c8421b831e060e4348a1e8273017c279824d002204e20bbcd790aa5015e2798057024a151209ac66d1af1048610a8e2f041d0236565802480c316f42dc89ac80af121c1f48542804b02345c3808d00c20484313802500be057c02b867f123605dc88484fd026a0a9c10d8f630305086e22886a519d21ff43fd87a91f0a1fbc67384e507060e042a78d8b04ea1e020c1c5bd130e24644bb41778876089c853879f100a3e847b189aa826b114401e90431ec646d44c34121811a0184012805f02be015c33d89711ec6130c090817713be2b0c09a899482ef0c2c42941358b7a23aa090c97100be057c7b18acd061626ca030c08d170e009402b8061156e0c1452f4061804a017c046805709e619ec1588f710c0219fc464845118d61eac03080d108d61e7c40281210d4901860af84f3026a04ec0869017046900962a8805f011a057c02b8025054e199c15882b70306130c10d80610cfe1144813838313aa0c144e0406189861544228817708a2154433f86e9204e0e0c030421b8562057c31382b70586270c188883a8307009415b82b1054e154402b8183043619fc22886cd19f226fc3cb896084371544228821b02ef0cbc33f8cf8804b017c046815f00ae05dc1568627170e0b1c11d80250d7a26ea012c30506160092163c55100be0b0c228867f0dd2009419782c6804b1fe402f815f004a01867b1897e804b19fc02f84f30bf610ec4b59109004a018435285af1a650b0e0af867f0dd20b0c7b189908587189c0af830511f10ab6046817700ae2e1c1568c11137d0ab65c382ad0f362ae2156c30504371e6c5304183830608ea0c2c15f0471060e0c28acf030628d20c2c3050f3629ea0c1c18f0b7219fc276417780be02340af80570cf625c40bb84c31ec6060c0c287f913aa0c2c4b6418582be3d8c33d84c30ff2086c0c2898e8437057c7b1867b09861a14374884a8307017c0af8f6312e2060c4eb830b12dd060e02f815f1ec625c40c18991030b19fc374418382be3d8c34286e9109905de046805f09e63dc402b860102ee017c279845118d61eac16b81871aba0b64156810d02520dfc1a284ea82ef218c4b881770f362b3a0bbc05f02be1a140bb87fb19ce0d6419a89550d8905de34288bd0d49023602b808d05620adc2ef81770aa2023415b82b10cce0a9c02b8183098606141878551030a28cc1c1821b13761144342902684370cac45f4185830a18444e84185945e291422886852051060e04682b70562015c0c2830f0436060c4e6421b861e1e6c161418582ee023415b82b1054e015c1f28451030a23bc2dc894a830b15445288a2f0b721a142af417780ae023415882b71f59023602b82c9119205dc0468185061e34f45364185949e27c4580832f043502360c28057059223240bb805f098617ec21d8661088211a4195808d09d1110652789f109ce0cbc046417790d605dc57a42c9830a015c45782c90cc611043fc8635061e270231ac05f059213cc2fd843b12d60184187802520a2410c31a89c8804b17ec22887fd007a1e6427e90a7004a3122220c0570cc6061445782c906561fe4220830f14aa017c26185fb08761984046c6d7011a1aa2331c9e500ae0614457866305921fe444e805f098617ec21d866112560cd43548c730dad1aa633f87fd103a36ac352466385920f94164805f0cc61fe43088a328cc71144279843b14860cbc36142c98cf6130c16481770ff22182164c67b09860b2231ac5af0c92186404245df89ce13a6184830f1479139e5548a4e88830c241878a3087cb27444de42c98ff222720c2c057030a0b241f284df06560c3c33f91b11b110f965288b0d164227cc19784510cfe154416342c980ae0614164818307ca11a2192cfbd1eed0b262dc832508a211042dc879b059226f226fc30f139911a618789ca8883293c2ef915a864b2c3458585b91ad5061602b832503090cde15582d6864b0cdc192886d02ee0cda192c32514020f962dc832b22b50cde19b88a887c3117482f837c866f2bd4192c67f08a213a20c2c185119108fe3038fe32085061602c8a1713d2060e2dc915b068645d202cc79b1195015e02f8057054e199c15882b700b2060c261818502be2ce411f832515ce0c0c7b189b8864b154422882bf055a409c0c7868b13c50afe1c18b2e847f29c454c8a4107061544228868b204d061633384c3056e0ac45ba83e5030a45c42a88451047e40fc4f1418596ea061211fc18f055a0e0c8ce418380ae0164333805f09e6060c19b418594e22a6445f89ce83070adc15882a7030a060c15f823f16a50afe50c8b7d14fa2b445bf832f0aa23afc30386d720aa207426f8b988307017c15b82b109e6)))) (q (q (ReplayFast.packedGroup 6 0xcd43f29036923319b416b47e792323e7235bc60922321f9c35b499185c224b24c7c5550b4926263018d94930f460c30b85ea8caf0ffc0a7865693030cd40d782f88f931f244104919866a24624bfc289216924b68b68e1922311f562a887c10faa24b42b3497784ca43ca4bacae3163e0c0454a46f181361bc249ecaaf156224f455949718b2634320d1cf83034525be1728f1a92db0ff42468efe92d702a474d496988063a3a4b3c5e70c41258e049804492c31554482495f8112007c6a9495d84e20cea4adc40b02de1b4a4abc3b70bd525562e9861e92970d4c10a494985c60b8462747858a021e1249dd119066634fa49ac6d920691b2601086c91b791b6e36d86a4925f1244461492d9eee061c10c825a923717f4148864a923309dc1ab49058bf23d5a47cc59f038d06a640681a891df1a1c7d548eb84d23f1a3dac2e51cc5134634884d081a717d43da40b7816e034a472c0bd0209234e00c8c9287e3050479743ef87e21ae41f7409d85c20272466c2670dea377c83146d38af61b4c83a48c98e561b8c70448c39d2e351c3fb800900023ab2147c28f0109134626886ae917f066c16b48bd815e0d72455c2b505b122760cd8d4290332064821484d90f20c444264895820212ec36184b889bf137c2a9487b8cd619b4067486b82be3d8a1f5c3eb19660d3c63448698ce219a417d423b8cfe08ea429c59d0ce920ee0af8f2c902f1a5c2d444e3852e138c0ad8f628ff3006c0888a208d9b11741be43258d3231da168c3250d9a2d4416847ed997e211a3ebc2af1fa91f4e1d7851b097d1ed630a85ec8ccb1a5433247af88261472046c5a7011a34e23d5c08d160d1e6e041829c8f030db400d473d8522098239dc4370c991c3e2ea82208e1b0de41e246fb890a1ba633982d8814710ec05146cd96a221ca361c41d075d1af62488e988d0b0abc826468397ca32c465b8817194d0bfe17f82f68cc7342478b864e8cc32abc55984c91575138e32884e30c95197634b84df0ce918d61b584e88c23283445945df85fa157e06486748aa71a6433244eb81b2006a274c2b3056a006a26fc2b909bd139e834864c894b129424cc4990ce9138e20a844489bf0aec00d44698c4a193a220cbb309222f7221acb73115d016602c88aa87d70d1c1a48c6687d3140428788ce877b44d44574325910a2d1c45542d18626210a164c8ab11320c1c42b42c386120c4c422424197aa07dc0f981e1177d08d62798ee284370304061867482bb2f9c7218c2480cf090416b405995da13144504057804a015c02f84f30982057c2204057804a130402f84f300ae0adc49680590bf610ec261854b0a86198411a8127064e431c0ae82fc80b3015c02c80670436060c168421b804a130402b80671b0a2392033c05700b2019c0c1821b13ca0c3c4df4067804a130402b8059064a0adc16182c91b0a019a192c679056e017c27983bc84370adc10d879b061e298210dc21b0cfe290c0c7901b0f76339c3e78af70c0e0c947ce42c980be009426080590cf2015c15b84f305920ef680e84570d323d7c09284408593015c1de82c911cd0ef61de832b0586017c02b84f304fa0b24531818f0c0e2d0c39e893a877b015c57c82c9a3320092161c05900ae060e15b8abc80b322dc02b8059056e060c16183bd13ca137c4f286990cfe0b24495833512910ef6436885d0b72258c164c6070cfe0d341a186b70f6a3e72161c79b1171060e01282c300ad0166012805900ad019e5ba818280b30b0c113806700b213143cd88d4858713046c288ba827304e46974057804a130402f84f300ae17ec21d84c30a96150c3338b63024e08d61f981399e7e0ef469b405780ae04e44ab813900ae00942ef879b0cba298209cc13909c6015a09cc05f09e622dc1588138844f27e426289fa80cf422459a405780ae154c033885e82370e2400d406780be40b402b8025116e130409a84c1046a23bc2d786b080af009402b80671406009402b806711ca0ac4012805700ce017c27988e715f2046c55d408d8d2a169202bc4c100ae017c046843509e6147c2a241399172222408d889a811b017c279854b00af0ac41c082db067e356c7a9402580be13cc0128679011a04e40af86bb0586015c3008239044e017c0af830506223d8c422422780be057c33c84f307d21334341835d06b23d8c7848335221213f4362881f0ffe3e844be405780be04e40af823900be009409c867900ae1334161808d044e0b1e1828888844f130c02f815f23621a0c35287fb19ce22041ae835904ee0cd411f82271b150b0e02f813902be08e409c805f09e6009433c86bb05860b1c300815f0592017c0af84d31ec622641818856858f017c02b84d311750b0e02f84f3004a19e409c86bb011a0b1c30082c307d3017c0af84f30593152c784835c8587017c012808d05850b1e163805780be13cc33c86bb02be152c1f483eb08fe04dc22b8056858f017c161c4d311090ab608184ba846b290c52c8d8110d1089e2878a84843716e457b41778fae44ba09cc1390d3a02345af4139811a0ab409c866d056e05da09cc0250cf2017c16484c3055a13cc09c901d08ae038423f821b0d3235ba10dc08d004a19e4164805f098604e480e80e109e60ab422b847f0aa61a446b74139804a19e402f82c9098624b4156808d08d204141638b75044e) (ReplayFast.packedGroup 6 0x122e2658c0106c2122c57fc02d14fd132e017848b06ca3014265841b1c65132e01784c10b5e0ff41cb8c0f02a615c45fe86a309960e84244848d17e204240288a8303fe169c47044cb8c5215c405287790f9a3adc399448b8916303c0a985711f9618a45fe87790f9a1ccc0e781e103da2fe45fb90ef02ea06a2245c0a507fa132c1cd848b0f4b34c460544cb814a02143bb87a50842302c24585230d46132a57ec09b0c5e10ca4adcd2518020d840a98c0d0af243122eecd25180115e64ad85791749142620587eb1bfa0e841198c050a1217746054afb83ee011a39cc26f04421ce43094af7854a0a74339824705b6009a1bcc6bf17fd009e114802708320de257ac49f0a392bc60ee81d103b630345fb8ba515da3b7c6034aed82a630345758d5517492bae04d827303b628024c9cc0107be264a3edc09702861f6a4f9c3fd12d6301a3edc62b0ae607743e5c2651cca1bd4710816d02e61ec41178bfb0c260c7c2e9831b04991ed630983cf0ba60f1a286c50d08651e261fd8e9e8f071ed45f8477d82a204fc09e8bf117e642ac4a7476597421aea2eec3fd0bba1f6c3be8e010f1a0e743788361079e27cc60045dd84d218b404d83fd0c26174c2ee839d1c021e442198521218117761af8d3684670d946028361180200140a98c0d04d218b404d83fd0dee3a1c3ca8765079e08cc309856d0af62fe42ee89f31815177604d862d04d2204c5fa8d25174a3fe46ec83dd83ce2fda119c36506c20da4005809b07fa0f743c187890f9e1fcc2ee8233114d054e575815303e623aa0a9c1f315d615c4134862d01360ff4141832b02a61f2c1ce41538c5a09a404d8aeb05060cac2b883fd02a60e843e5c7791c021f343c88e070b7e10cc19c850d1c39054e316826901362bac141832b07fa054c3c88e070866142434483391c3d054e1b08c0100160014316826901362bac141832b045e15c41fe86e10e521f2c02281b70b7e2e945fc802f15da2fdc1188bfb218e174c79287650efa1bdc3c6843302a614242638d8295db07ec7664aeb8ae209a4316809b07fa1d1c3a1874d1c021df43ca8fcb07423c94378843306be0d9428385d3079e30145cb8c0a937b2ff4134862d07fa073c04d8579181a2bac5768ddf050608bc4de4aed8ef21b947e58005008926f65008bf902ea15c47958c011f0626f2575cbfd0af200fc10b457984d2026c0e78a0117f218b41fe81fd17ee008402286dd0dca1b9c3be8ddf0f2a0a0c1428433045e0cac118834717f6431c2e986131bb215e42868e1e92b7073c101820917f2256c5fb4ae7850a2b961a78bf495c7341c5d24ae19a322b7e0e98bf695bb18a43158c071d7a2ff256cc57b06c2102c1d14ad78d7e302a56acea5097d2b4e2c4901495a30a6432880a9042d2b3e21a88ba907f20cc41b84c9107d2b3616b880d159300dc0744ac7985a30d41188c36958b128424b8674895b129c2568d8e9587072c85b82169133414c44c482790c6209c06a88589583167c7f64abf89f20fb21eacabf187e0f546034abf87ae0f446024abd84ce3762558c0951cfa2712554c41f11f2167c00c83b4954b04fc24680fc8f1f0ff429484328d9f0f444e285d50d9e1e3a551c2df1c492a861e7838c938b0f444e24a9fa0063ffc12f498f8c2a263a54cc009073525264a48c1a952f19c42f2832689cb11447b384e49527214442381551049035e06b897a95230cac19688fa9517115c12b4531885214c2544c5ff1a012a1e33686710b452a160e0821495071a4c3574a818cda43d253fcbf70ac6300253ecbbd0baa2f3a047c08f1c0529e62fe8ee294e708a485a825f014201b2538c3330dad29b61c1904a94d3149c0a181589183236c21488c093d727ac4444a6783821722532c5ad0b99297e72d828494ab05bc0ea81b894a70c4442442cf859a0b3c8194a5182be1512527c2290c1d2936872887894973aac0234a49839a0832523c54f201d29162dc88b89483040c00a81cc93d3026c4f444fb89f63e7251fc2290456069a51ec4f5133109861458260947316b483282e90ce90de61bc83cc946f19e417e85df209e041251acf85229d28ce0088ee689bf137c00d4a2f88423a32515c09303ea18bc4f04a258a024242510c4f302250ee6125829e846f11442a883830aca0ee411b4a1fa03a13bc2668a1d807211fa2ecc6070bb1286e210862081a715540694a178c7e43b250ac4f7090928462d886090d0e357a506c43b1e39282e30a8f3094130b84503c271037528162ba88349403102c8884089811201124ffc14101321bda471c41107651e9e0e0820e8d83140467387a711c61b024fdc5c70d611b4e6008bf91806102c0b783610da527e60fa804893ef19e47cf48c983b623224f9c41920cd27c62c681c69327103c4c949e7801e279a4f6c305110527ae182887493d309a46d188ea93cf005c1c749e384c608c46d249e184c60a124efc0a900a527762fc823493b705f40e249d9814e0a924ebc0c50209275620b8373076927460d28ecd11430abc01b82d8906b1c94745839c8c1722840aa88348a571034200852a8a17182c28586c0939702f408349c587f610ba4dec03b035526e67b482d693670ac433a49b19b12194c70b499b8d021834360486f8ce619b425c4227844e21ba3ebc67b0fad26662fb8ee2932b18247d7892d0f7a)) (q (ReplayFast.packedGroup 6 0x80c53f8c0c970f00440e38aff181a164c2c68c030af2303a57fc02f15fd2dee77a80fc8137026c719495b8ac63032281c0a51c5a301c52080848137026c5fc82030b263f2204dc417082210741fc80a51d6a303c04d895b17f9026e13980a51a2e2fdc0b781af180a302c60381d9013618b46928fe516f606d439787290f2a381c2818d28970715d42b98c0316fb3ad46074b7b85be02945fc82e51df22fc2003c14b05ce381c3a28729000e06f25bbc62d233d2db609f814116af2fc41778bfe87bf167c601858d181a021c04183df174a02a40528701180e2fd45fe83fd0c5e098c11881e91c420a0c0a1874d18161e5424f878f18110f7e0c3859f18061634606856d010e020c01081ef008a3cf436e86e5180a1cc45ab8ddf17fa098c1188fcd0506174c53f862f06da301c1ef83c696af02bc6038b5707fa1004601859f181d2d5e0558bf5015e301c04380830dfa371c010856d17422d5c6018f390fd62c0424480090dc61c6c5b6807b04da09bc5ff8c0f0b2e16745ba8bf1092203dc60582df067e14741a08ec096eb0bbc085855f818e157a5b6c8150f722fc409e814117e62ffc1778fc496af02ac5fa80af180e021c04180210b3e303c13788150f722c045f8814316ae15b40c386dd1b922db45fc8593181a396453f4b6d82e209ac0ea81b68bb702bc60383fb07fa0ffc2008c051806302c6078373095e176a4eac0a7174a00840558bf5015e301c043813f16da2fe45ba83fb07fa2dbc6028c03038e07344ea81cf05be12240208db501f92dd604380a7174a02ac5fa8b6d17f204fc010808317422ddc6018b75038e07340e782df0082205436e826d0dfa2ffc07e82e905e212246884b7781562fd40538ba5027e02bc60380870106230c2488e570912302c36e86e70f721e541378c0f05e6189c74a851c96eb006404183ae96df2e841fd83fd07fe30146018c0b095a27525b6c13f04d63b4a5b4c10317e1087e1318231043d2d9e20d840f181e301c2b88c0d0402080c4de8ba48a9312242488548954b05340a48aa496cb2e8400a80cb16ca19d42a9869503992d960598017002a12242cb81cd05be03ec383877b1e2e300c7c08d3120d2178c4b48c0496b7371c37e8b5b05be0bbc5aec0fd17e12d6e6758cdf180615b41d04b59981216bc35786a310ad2d5e2578c0a96a30ffc7374b479da62fe25a0c48904e62d1c5a08573181a3b7c87c8bf6968f1cac6a382e501f92d0613982e503752cfe00381b695bf073c0548ded15bd2cf62c98fc9075d2cee87b8b358ada15d4311863f18192cb616f82ef1b9a2fc2593c5e71e052c8e1368e06964309947448bfc962f14d428e4b159aae3f5a588cba11d2601045fb801d02ea008c00d8d5718012af66988c0e893f04fc09e8bf117e6127c4eb494f813205441fd90af17fa27c455e87911c0e050c09f813d18162fc45f980c5129e1e3c7238c08929f18b4607894f1e5a38a255ec3fb06ca38041ce856d013227c45888c0b0286149c3dc878d10262af4313862d0106188c6074b119c0225a424487291622050409f813d17fe2fc45f98fc505be0bbc5fc81d91b4e2c4e18f8bfa96232c446aa8bf6962327c41fd80990f721d0c1b28e01073a15b41a781e513d20a14607862705e527c6131826504d22fec5fc8c0f02fa080c4f84a4183a205bc13283fd0136020c210841b181630145208bf50286149c3dc878d15792c161a78158957b0ff42168df71fc929061fe8a410ef238046d68e07036a05340a482df154b2fc47948bf294830d94582839d0aea30320a3cbfd0136079c01080450dba371c6e4814717f209940b78aeb036a303c16f84210836302c6028ff512d205340a4848917e23f145f9414797fa026c0f38021008a1b9c3ca86e51bbe1b746e383f9154a15b45888c0f0842106c6058c0512d212242488bf11482275c1778bf317fe051c55e4b1197fa079c04d8269137a18b4801828304622fea552c3f9013637f4602841b181e18b4284c50908652a660f7897380423cf22a4c10b17e1013e0ba8bf7009e132e5d08011003206040bf84cb02fa061c04180a50152029c5fe825902fa2fec1188c09180e2fd4294801917420eb41d784ad0b26152460681e912e5132e56283ad0106012a245c17503f6071a03ac1e515322fe403a848b00fe098c1348bfb181e25a41d08c050ada179c4db40758eee1dec6a386e7154a03ec07e8bf5000201d40a6804118162e940528b1112d634c460684cb180d122e54c8bf909162e940498e930dba1bf407d80fd001201f41cd448b96260ff404d8de917ea2c442458c0c9627301c58989f3881227cc6054b139dfe30044b48d0518092a6613282e502de43ac86a872b0e5e351c3bd8a9901f52c462bc8c0f014a16341018eca8af3256c2bc8bfc92b7082c8624579814a37dc600836112b6341c0258579180d256e0528df71802256c0168bf716162fe41018052961b174c7e68bfa9617074456c857b0ef236b483b4b07a15e2ff24adc0a50912256c5f88b0b1bee0d84600495b89222c1c60590af08262ff44ad8c0696170294082800f1a0e012c603857904162ff2582c365080625a41ce8b05181e15ec5fc820321892c165828e32960f1224246849118123fdc6054b0589121084605849117e23b640824b01812a0112265cd25181e054c5fe8d1914fd) (q (ReplayFast.packedGroup 6 0x400c5fd4c178132010a60ac14b01320014000802101ee2fdc3838de71ffe1dec2b687eb1806167c6078c11880209d47034bdd81323c424b1c1db12c52e8e20f87008da702645fc8c0302de41d4397879501362fd4369878f0c5a18a45fe805518192dee0579080968302440214563841607fc2d341098132102c1378109029e050c5ff8bf5157a3a342b181cf14022fe410081f9154730341b38bf68ac72e8485d41098132102c13787b90dba2d04084857b17f23ffc5fb80210ac60112084c26f08162d0404c86f51b5a1bdc3bd8e050ec20e845f884890ac62fe455181089683026437b877b0ada38143b083a1039e2fc42448105021207ac5fb880d21f92af61a0809906a62fd40a18dc103c9088e10082a1045e10641108c051bfa1dcc7078abd17f609bc2ea8222957b10646028dfd0ef61b9c04c82470e6b395c5fb470f97f605b4253c26f0e1d088604c856d094e2e9455e8bf904023ffc8018085038e0a845fb8bfb084210640b6822f0042303c602826f0baa088439a86e11ca92af62bd8abc894f026c5fa894f180a1064380449b8bce41a20ebc1d706e60dac6008ba307de0f5445641d7883a026c5fa86c3075a126c2578c0917e2075c5fc859f0b26303c6068703094e2d0460344a78802129a381c26917a9129e09f80990a5218a468941d7883a0eb42578bf1094e1224361856d17422e8c6038b7b0132075c606858b1a8a303c1398e99000e2fcc18e8bfe83af2dec5d18c07083a026c5fa81d70e0609945eac70117f91c0e361856d083a0eb424484af17e204fc3818bff0132399c74c8bbf97f62ee618f8bf296f72e8c603809b17ea10741d684af17e204fc24486c30ada01fc2008c0f219230340eb82e516f51c0e1738703140d075e0eb81dd17ee34645fe4ba3883a2d06054808495bf026c5fa8bf1027e2b7c5a04b99a19230325cac0490dba1bf47784b8789462fc204cc09501322e1a5c9c1df1d612e467618a7e971f303c602837321912e361238e489713025c0498b8797ea026c5d24b3584c608c46e547af84d21eba57fc34704ce0cea579c4db18112a666a386e3009129a60108bf6949707cc5fe49ff8816303a4ecc7070ef61d824bdcd4901f91d8624883a085c70b8c5ff434b974a07d45ff834b04ce02443b08bf700423974117823117f605f46758cdf045a300c2b685e71e7a30124adc24705411ebe31582848f4b154c1d6476182a22ffc8778bfd06aa0d2c17188868a1b09cc0f183f9083a104420b8c0b180e301404a850d0f1103d62b88a4b074100360ba81bf17e21d242488c0b091215b44a88bf717e21244605816d002202142098419180e3014006804b174900361b280211bfa3b143b980f500191d260be8bfb02ea2fdc244801904de303c1ef8d3118161244601859f0e2b107c1da43df84de303c1318bfd07be2752388c07f00ee0d94388856d0396337c0e690b7039e2fec00a8bf704c600845fe80450dba371c1cd848902162fc424889d50f491c4603b871117fa43bc54c8bf68e230d9403f839d0ef61b9c03b89f88d3f01fc03b85af015e021475e8415081e300c6078c050ae20d942b78ea717491776131826f17fa303c2bcc0af1c5515be05381ff00962bfc60645639ffe0da60f58bf686cf0ff40108b010dce1e5436e8dc7012a0d9c60786290ae210cc79c8dfd180a10642838c0a86cf008458086dd1b8e106c2108c05181625a4248848917e2275c0f6c4e117e5079604a8a6883a718a43168c0d04022ff20dcc1ff04062ff40a98c0c81af035c04d8bf5027e074c5fc856302de41d487581b9181e099420a8b3517f9074e04d8bf5027e074c0ff820317fa30341a7896b1816124407e87050e0e1d6c3bd8317062a1a7c16282cb03ca15bc1b3839a83cb0e8c1b4836683a702a404d8bf5027e342c025896b180200446058361038e12442b6857881af035c5ff809b17ea04fc0e781ed03a607946068bf917fa01540538ecf009630044f982df00220d840e3856d02ae301c4b58c0b092215e685080fc82af0154600836105be27cc053809b17ea04fc4a78c05073a1ddc6a380fd067a12444ec829d1816106414940d781362fd409f80d7180e0ff404c857917f2055c0e781ed03ca30345fe8055014e012c600801106c2071c2b6858d073a303c3bd827513fd055e04d8bf5027e0ff404c857917f20b8c1a483350bba1c543828de70ec61d6c38c8b23062e0c540ac815717f60b2c293817d02460434040826717fa07fc83d81c48247048c3888ce7067609d4848471581362fd409f80fd0922302c040826704ea2ff460780a71a61177604d8bf5013204fc6a3871b0eb237340ab831506621c522bcc2e302de074c1388dae81af0b8c04d8bf5027e035c5fc816f03a609c40da85638e56351c07e84890922302c29a87ae81af026c5fa833501ae300468581ff04062ff41aa8c0d05c60d2454e81cf05c60d240e08f330ebe1d843ab8749062e203c2db8af281af02a4171809b17ea0d2419a8187027e158c7b9895b04063b1c5fe835504ce2ff40f2897b030e035c0c782591bca400c205858d181d158e04d8ecf06aa2a72281c2e317e101d624680748137349404d8c0d1c6229fa04dc09b180615e4607856317f24314104820b17ee140c5fe4563814a2e1c02581fb04062fdc60685630bb92e1e016802f170e) (ReplayFast.packedGroup 6 0x301c207841303a506ae2708c0a82af2e844298097174a303c20581cf0ada381204bcc0f08160e5c0e7809b0ac6080c5fa8bfd181a04f41a780970dea377c3d74075974203240638015039a214c60781c5010a01d45d281b90152301a03ac085010e2e8406480c7002a07344298c0f081607140e7856d018a2fcc0138e05010a04f45fa8fdd1d1a26f2013c01517420a4c0ab8c0f00ea07340138bf1018e03244294027804e055c6078015052601d40e6861b010a16346068615038a06ac601807b01660ee42a985dd9cea03e46058489091a147460485370a6a02c414a8c1a8aa707fc0548bfd180e18bc45c43b9804e055c6078015052601d40e6861b0ada06ac601807f0e0e1dec3b083a11816122428f40d7980e02bc0548bfd13f22e9203ac157181e06ac6018027052601fc0598ba105be0aec03a856d0b2e186c429855301922fc428f8c0b13b2375a03ac2bb05be055c60781ab1806009c2e9829300fe01ec03b80b3002e003c00a8ba1038e073c1dc8bfd04c6099c5fd8bff0bca179c17782f10cea30145f88cc3019a0d945f985dd174a07ec5fb8b2d00ea1bfc604877f01ae0e441dd8fe5180d177654c80f687733ffc0ff820117ee2e946068af50d3e301a0abc1ab1806009c149807f00ee0054301827504de09a45ff8bfb17fa055c602836504da0ee40e381ff04022e9460685711d4d0ee679881c10bea0cf41dc426d980607340e290ef0ada073c2b18bf712e62e920abc26917fa09d45ff86030356300c149801502ae07340e290ef039e158c1008bf7174a303434f833f180e0a541b3808482af009c1378bfb0bd209a45fe827517fe180c0d58c03052601fc03d8077016600545d082df05760bbc178867517e203345f9826d0ada07042d185dd174a2dec0ab8c068bbb3cac07b8c011a8e434c371873484db071c7ff81cf03fe2fdc5d280211aa506ae0138293174206ac6028393181e09d41368bfe8727005c00a8fd90b3e178c15d85dc84db06ac6028417010a0a4c00a826917fa09b40e28295067d09b60d58c05082e009c1378bfb0bd2005c5d082bb0f4906ae1c9826d03562ffa136c2bb004e0a4c00b8ba104ea09b46078bfb0b3e17942eec5530e2906ae0d58ba50bba107c20e8c0f181609bc2708bbe8bbb0a4c00b8703181e167c1d741ab87260a4c17782bb002e06ac60385dd08222fec18f80cf08be0eb20d5c07b07260a4c1778bf105be02cc07b8d470dc63e0c00b81ab181e167c78b41ab804e003c00a826f17f608a460b81ab14d10e4e1db80270526005c0078015174207340e28fd90aaa3cc42c985a1039e303c2fb8c0d04d22ff44fe8add1d7a43bc0ff8675180e2fdc5d28cc300422ac41c98c00804f0a4c00a8c3d181e09d4137826917fe2fec5fe90c7063e091c5f98bf7004e07140e78201051607fc6068085174a1a7c603836716cf300c299c41d082e074a013c293187a303c1378bfb04ea2ffc18f8bf3002e003c4fe82ef019e009c6018d911a9e074e60584e11809009e00b800f052630f4607826f17f627f413a8bff063e0bbc067845f17e20cf41348bfd218e091c16d8533180a0f340138d370106103c1528c0b180e07040e98b6709222e2a299c017001e0a4c61e8c0f04de2fec4fe827517fe0c7c17780cf08be2fc416f8bf304d22ff4863824b00f602cc5d084e11816146407f848d181214cc35d40ff989e03fa61ec2930166005461e841f0842106c6018c0b180a31140e682df18962fc42488dd7189f35244b44c4b802a0a4c62281cd18930aec06282ef0645311661e841b180a10846058293002e003c5d089fd09c2214c0668bf2987f3cd45f842998c3e0a640e34c3d8526005c0078ba113fa30f431288538b2e214a61ec017019a117c1e68bf3186f30145a5c4e11643147c6054293802a2fe4139826504d6303c5fe8bfb16962c8411682930c412c865fc826b17f609c45ff831f002e003c4fe8b4b04e6303c00a8ba10bca2c84605851f08be267c25880ce96432fe41358bfb04e6303c2f38b2118092d2e5fc8273181e106c6028421181609ac5fd8b2184e22ffc0f6c31f03d91b561398c0f082a2c820c0c4890a4630242518969180505fe61b8ba1095a302c0bf8181158a30240be8019075e303c5fd826f0132105c2f985138a4610045a584330a261b5261bc019076114362b9827303c606dc39787950a1930d62ea8bfa986300545b48401013215b400c8c31186a2fe40be859317f6303413786290dea1ee43d8878d0c26174c2ea8c05082e0f1c1e7842e986b30c41398401013205b4703872905ca06f2618c14d027e302c5fa841d1d1930b6200840b180e30a675e8c0295eb00840e78099040230346168045010a1b7437180ab05320a546e386fd0e362bd45f88c1b001230a43114af597ea02646178bff02820d240f28e2302b2302c604852115e930be177833e98372fd409f8e6d01ee2ffc16f833e8173052c370809916462fec36e8dc70012000405c87b904e2099c5fc8bfd18362e9461490031ffe337c0e7820117ee303461682df010a048c0558bf4985b107c1b38c0282471b8c3ac871b0dba1d740a583491c8a079418b83150596048a614c56d0b3e1fac6014c1b83fe400c2c6856e9553052c04c8c15182e1b743708dc70dfa03f407b8489001230446078aa918060ff43f58b230ada)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x514013810d012e033c0408d47016600546e781cc819f010c6018055002a0fe42048c0b039a021415d80cf08be254204bc10d0086300c02a8015021e025c0e282df0576033c22f80c707f2102459040c780aa2fc40a280c8812f06f45fe810d021e01545f881450086300c01380c7181e03e404b840b03fa2e943dc8bf70dba3a4a063c0c7180e0434087805517e205140218c030166163420a8c0d010a035c05486dd0dfa1772063c1c1039e06f45fe810d018e043c02a8bf1028a010c601802707fa09b437a8c0f1bbe1634606862f050a0d0419f41bd821a043c02a8bf1028a010c6018027002a06f4603834b038a43bc13681ff17ee303c57a8ba4869701545f88145004e0434063810f0086300c0de8c0707fa02046a38b2c837b04340878043180601545f88027015e3ae40428c0b07f21af2087c56d0086300c02a8bf1016600540438099171217940428c0717fa03e4209840f040207146058c0505be3cd2063c055021a21ec00a81bd181a031c5c4810e818f06f46068055021a21ec00a80c7021f2ff410081c505760bea063cbff037a30342c68c0f018e010c601840b0086300c02a8bf1028a02cc0138745091a30242488c0b0dea1d8c377870907e20cec0878bf50682045476a41bd97fe04340218c0300aa2fc42d780f90bca06f41fc83fd010a301c7ee80d7015e02a45fa86dd17fa1bf46e682df069506f602a8043021a16bc07c85e517e2051401380b30102351c06380f681f321ec54385a30cde033a021c05517e203e45d081bd00862fe42598bf3028a009c2f486f50f62164c606859f181e16842cc856d002e003c00a8add133e184c29985d31a9e30da2f4c0870132158e04285038822301a259c0cb019a055a1e6c05505ca2fc21c9c34f13d1010e02a8bf105ca010a07cc0f9174a0fe404280a903ae301c1ff8c0a81f303e40de804305be00541c943b983be2fe21c9c1cf038a2fe40f181db181a2ff42c58c2d181d03e607c8079009103e600b83f9016601f402a8bf10dba1bf473c80f88533189c31682f3181d074e0118099156210bc60283cf1aa106f602182df00aa2fc400a81cd05ca2fe2021c043083a302c02a8bf107f205342088c070132032605980271bc1010e0078043180e2b8c064829917f903260218ebd180d010e00b83af0ada0eb401380990726302c0eb8ba50532074c5fe87051a8e03246d686e317f2010c00181bc8533005c1d6802703a61c146a38dad0dc606ac14c8bf88727026400b83ad091201545f88027016605341ff874483572e2472889f9180225c460640c9802a2e840d580851d7a30b40648c068533076c750896283a701545f880b3091203ea0d5c05517e2009c0598085010e02ac5fa813f1bc103261fd8c0f180a167c1c98298818f015428140c582ae0eba03ac6f3180d01560628bf3002e015438a8c0300ea05247768c0a80eb015404280c717ea3f7437f8c0f1d1a2ff4316840103a6021c2b18bff00ea2fe406487ca818f1bfc60783b9018d032638a8c0300aa005c75740c7818a2fcc09e80550e2a300c00b8eaf00ea2fe40138055010a021c37a87b10e2a300c0d58c050dfe303c0e980c9018e005c5d08e6717f60f342e985e90c2619d456e84b3181a163c1da47158dfe303c0e98055010a021c03a8bf9018a2fcc013857b08161c545fa813d10691c56043822d813628045d241ab818a2fcc063822d18061c546ac81aa8e2b01540628b4b17e508b637f8c0f00ea2fe42bd822c8dff031406480c717421c5437f8a970ce91bfe02a80c5018e1c5439a8c0517e6138437f8c0a8e6b179c193471580aa03240638017174218942b68595180608b41e68c04845b074c02a8085010e01d45fc80c517e6009c2018835027a2fd404d8eb11749074e02a807517f20324063801717421c0c60681d31a8a300a0e9c05500ea2fe40e98c0f15e22ff4380829283a7031c0648055174201d45fc8703181a2b4c311863f03b22ff202ac07517f203145f980550e2a300c11681d28e2b0314368c53317e50a4e0ef8ba480ab03145f98b670da2301c03a8bf9052601545fd80c517e61c540e9c1d3181d1c560b983f9018a2fcc01390750af61cbc733877b02921fac60583650e0f106460246d1852601545fd83f9010601d45fc80c517e6009c2088e2b0826300c6078c0b0af61b42149c0c505262fca116caf117fa077c5708ba480ab0fe403a8bf9018a2fcc0138055029204f46058bf50842107404d8c0f18062e942bd8b9280ab0fe4041856317fe01d45fc80c517e6009c5d086f51c0e36b43d88e0103a6303c38384170832103c6018c0b180e15ec3f5800b06c241d460081cf15e22ff411685d31e4a184c606862700aa0a9455e8ba4845b005c00a822d079617fc4b24707818a2fcc01383f900ea2fe40e98c0f1c0e380460284e1181610742098c03180e15ec6fe41d38842106c0e9470383ba078c5fe870117491bfe258851e8bcb021c04c85e3810a10546034563818a0cd406383228773031c0628017081a10042058c0b180e300c6ac8d0280eb312403a426d8816073c0dc8ba5137a08047028571181901d606480c7002a2e840e680751806055e2cc85a10ce901d65d080c9018e00540e68853181e07140628bf3004e0e5c03a8097174a0a4c0ab8149181610642098c05180e09b44de42938132) (ReplayFast.packedGroup 6 0xd1c5ff82f10d5e22ea1afc08707c62fdc7ff89f917f900266068ff917ee0f8c36e8dc7079a30347fc8bf707c61b9c3ca86e30e361b7437e87310dc203d460383fd010e25a41cd8c0506be00241e390c30156285c5fa8bfb0a521fdc5b68b2302b22fc45ff8341185d0f1e5fb808317fa0f1c30f90ed16190f1e5fe8bf7010e020c313842f079e0f1c24d8b0c87c700840438b41008a2fd40f380ab17f90f360038489091a010a136c007091212345f882ef021508b60ed8b891b7106f616f810283770dac5c48afd0866303431690c9181d06a637387950dba1dac1fd8d0d18023f940118ab106c61bc41dd862712aa303a087cadf17f103ee003810281eb15e460684150c7a38ac2128fdd01522e9407d8bf917fa07c45fa834f000e043c5fd80f51b4e25bc16f8b68821f38ac05484150c7a2e9407d8bf917fa07c4311856d0b16300c4bb8403180a179c7e940fb8b1a188a07ac1d904ca2e243948dc90e8e1b74140823117ee3b7c066c0491749032e1b590c881931e0c5d240b3888e13c4224407985be01dc5fc81df037501de177837880072e245fe8099180e01e403b80871c563af402a8c0f18061de42b88dad012e07dc07a801d000600840db8bf717f205d40fc81a921dd025e0038e8281032e245fe8099180e020475c8c0a81032fc45c48bfd0132301c75e8c0300aa1ddc3bd8d470dce39d40008afa80ab021c04c8c0717122ff47158c0f1d7a0214601840f1f960d94602404780aa300c0e3856d06c2008c0408c0f185a3cac1ce809901221dec6038bf50dce0d4c0238e6103ee3032040c56d0b1a30340408579180d020604c83fd1d4d01560e282e9038e1a5c2b68007174223e4764837702ae303c606856f185a2b745d28ebd003607dc603801d0132305c37286e70f9a1e54399842f18120f3c02a8c01097a0f5202ac4710719010e0828bf0804f2e940138bf91c5203cc1fc8535087a3d2460482f30b3e16746018403091a22c4602870d0975009e03c807d00fe3b4a003c0170086300c00383f90812100c1fe8c0b180a301c1e2843d2181001e02a8bf1004e02cc04b8c0b0192001c6078421010a02046038fdd1d722fd48528bfc8103025c60581bd019201545f88027016602045fa813f1bc502060658097181606f404d8ba50ee2010c601808117f2001c6078097181628bc5fe80cb01362e944bb8575181a15b406482f30c72108400b8969073630141b083c518020f8c3b240cb800e303c0408bf9012e302c0e780cb17ea026c5178ba503b62ff2065c097181606f40648043180601545f8800f1186032a003c097181606f40648043180601545f8800f019a2ff475c8c0701f6073c0038bf5118638fc5d2400781f6073c04b8c0b019a2ff4064805517e202045fc81bd004e010c601857b000e2ffc04d8e8d06a602ac5d284190f360a946fa81d5180a189c3bc8bf70f62091c61a861281f7025c6058043180602045fc857b037a032402a8bf1004e031c09f822d17e903360218c0301022fe42bd8097181606f4064805517e2009c57880c7027e2fd404d8539174a2bac60340c9812e302c0de8043180601545f8848d181212240408bf9012e302c01380c9027e2fd404d834b174a303c0ef8a00819301545f8808117f20b9402a80c917e1032e0288ba48103025c605808117e6033402a8bf10196303c210808516ca2542065c0cb021e025c60581bd0086300c02a8bf1016600541e68ba511862fd4136856d07421ddc3bd8d470dce117c0e282df01f5117e0e7804884db0f345d28043180600540e381cf137a3ffc1008aa31d19032e0878097181606f40408bf3019a032c02a8bf1004e02cc00a8ba104da2e9404d8bf5027e0f346078853039a0b7c6f043cd81022fcc06680431806005c0078015174206e40e281c70cba161c606856f02a62ff2136c043180601545f8848d181212240878097181606f401380b3002a09b409f8bf50a6e14621a5c4211fed09b66f086f70dda0b7c3bd8005039a15b43f5410f812e302c0de8043180601545f88c070a72104c5fa813f021e12242468b171811043e02a810f17e106f60438099010a104c603409781022fcc06680cb0086300c02a8bf1002a2e84248826d17f2025c16f81cd038a214c0e78c0f037a2e245fe90ef040207fc5fb8c0d174a008407a409784da2fe402a8bf1029a010c6018491004e02cc3a28043180600545c485e5012e2ff460785710ada303410081c684db0f340218c0304da303c2bd805517e2053424880270166025c3a2426d8bca06f602a8bf1029a010c6018491021f009c0598de2819f15ec57880c78e4a3a2c1d14081818e033c607808117f201545f88145004e179408787011da62e92087c0cf181e01545f881450086300c01383f90836108437b8c0518161dec1b28e4c818f01545f8808117f20b945fe808117f2010c601805517e2031c1fc83fd13e602147ee8ba50fe22fd2063cbfd1712031a07cc4210a3d033e0218c0301022fe42bd805517e2033c1728096819f01545f8808117f20b9406740d79bfa3012067c0431806102c06340978086300c02a8bf10166021c04c8085180e104c2078c0b1e6a3012040c043180601545f880b3002a025c040808701322e246038bfd010a38ac75c81cd038e103c6078c0b05be08046028c0d0ae23cd2040c05517e2)) (q (ReplayFast.packedGroup 6 0x2ff40ff8bf90e0201d4139827104d6303c5ff8bfb0a66108460281ed181501d60288c0d00a62ff438083f903fe2fe40e7809b17ea01d46078ba30842300c6058575028620d203ac051181a014c5fe870107f207fc5fc820517ee073c04d8bf50ae641dc3948e070286302c209849f083a301c3698c0880a7014c6038051181a2e4403a8053839e026c5fa810f17f20d3c1018bf1027e014c1058c0280a70144606862f1712026c5fa805302b21c6438e8de71bbe278440787af17f62ffc6078ceb063e2cb45f9405381362fd429380528417043c5fc809b17ea080c5f8813f069e2e240288c0d02a6303c1058527181634c42a98f631135082e1fe81590e3e2bf2101c09b17ea043c5fc834f00a2303431781cf000e0f340818b6d05de2ffc133880f0a0a1d34601879507fa2bf2087c051181a18bc0e7809b17ea001c132810f17e20f340d68c0303a21d343ca88131e3e302a0e8cb8901362b9a0d6c26507fa15d457e87911c021ca477b410f84ca2e240e78051181a026c5fa813f021e300c1fe8a04821f026c5fa813f04ca0144606862f17122d44029c1d71815014604d8bf504662fc409f810f180e026402881cf0416080c1048bfd17f22fdc4f8834f05ca43ac39587291b5a1c6c3a384b1050a109c37a405180a6303c0d68c032192004c02841ad81362fd41198bf1021e301c04c8ed117fa27c41fe813f1c0e3804424851f1aaa2fe40e88bf680a73b445fe81ad1806043c603805317f22bc425e41ad821e301c2008ed117fa27c404c809b17ea08cc5f8813f03ae302c2938dc10961043e58385af01ea303c1198bf101362fd44b58c0b081a3b7c5fb813f171227c418e810f04062fe417281ad21d5043e2d780f5181e08cc054804b0026340c59e810e863b27c45c485af01ea303c1198bf101362fd44b58c0b081a04fc6018d0709220044017872518022b641b08bf90746080c2b68de905be0722119c5af0a5212241198c071dbe03d45fb8c0f063a302425190af13be3b0c6018bfd040630045858bf8863b08cc60380a91c1a026c5fa85290466301c4b58c0b0a4a16bc07a8c0f081a0c742448c031a0e00bc6008eff0eee1c6c2588b7b17f912c65c48b04863b026c5fa814312d6302a119c52901362fd45d082330286050409e8c0b17fe2fcc25784b11806253c60284190efa0f1418e905e846708cc583453388361c02294c007020908ce1e689f101362fd41198c03069e14165fa8099000e04142578c0b07fe1c5a119c09b17ea253c602850518020db41fe83cd13e2026429982330f72303c3c6841b085a0f3c1e243cd81362fd400385270a520f32299c09b17ea0d3c00383fd0a663804742453381321c640ac450587fa27c404c800706c204142448725073506e61fe8e5280a706e404d8bf5129e30141fe90af00a6014428f8bfd0106004400987791c0209a431681c70f621e44378856d0f6912f6601809b17ea14145fc8aed0af62fdc83b87290e8e12f2282c1b90a0a1d1c700851f87fa41c40288c0100220d8472581c68a0b026c28244b381362fd41fe841b08423014605894f0a4e2bf460644ad98062fe42598bf702de12b46078aeb20ea2e94394809b0e8e14165fa84bd869e23aa259c26501320fe4041800715da303c20d8421180a302c1b284b3106a1bd43dc8e070aea36b436e8e01181a0e6c2a482df1d46345c5d244b3800e050c0a68bf517e2026c04b8ba512d21de43bd8dad0dce06f475144ad84ee29040a38ba48937303c2108c0b02da02641fc817502fa2fdc5fd8231114e125e14c8aa4876b2ff43178b89083e105c6078c05076a05d40be8bf717f607a42cd43b5882e301420e8c0b083e303c1fc8b89000e07340e381cf0532074c5d2809b07262fd214cc14d029e2d5a0e9c26907f22ddc6ec8fe5003a0dac00d41ab8352302c1ff809917423ffc5fb8021091a107c20b8c0f180a06ac60681ef0c52011455886dd0dce300437e879506d610cc2918c0907621224251849709422fc46c7814d039a0b7c07e41ab840205fc76441a9883a12347e18c09083a2e845fe81a9076a122425784ad17e206ac36e86e70dfa1e540e381cf039a0b7c07e807d010a00fc14c8c0d03a625c460041a9803239c41b58c0100460dcc602841d013206a4022448d8246021222fc1f703d630345fb858d1ffd0bd65fd8bfd05ea098c5b682df1712001c17782f105d22fc46f8834f16220fe416f86dd0dc61bf438d80fd02b2122429085050a3a302a18bc1c117fa0d3c18b845f17fe0cf4452445f83822ff418b834f02a20cd41aa88a4862f07c418b82f597fe2db416f8b89000e0adc799875f0ec61b846f78b1105ea2fc218bc34f03e22db416f8b89000e0bbc17882e917e237bc6ef875b062e117c5fd8b1108e31b7437e8dcd1771117e2b6834f1712278459a85b717ee3fe460641239ffe2fdc003812319be2fec4ea8b6882473ffc5fb802101562fd40578c07010e2db409181eb181a010410086e1038e400c5b78bfb164627545ab4123815e301c0558bf505be3ffc5fb8087000e07bc02486e30e361d640918bf105de2ffc1a48cd703ca0f3660483c79c8e302a091c087015e301c7ff8bf703de012436e86fd01562fd416f802113aa37345fd8bf302460d7e18f8bfe807f2ff40fa835f0dc61d642d7803f09821a8c56182df19ae) (ReplayFast.packedGroup 6 0x25a40c986c9091e1244162809b8cbe138405d4075980e02641fc802d174a107420b841f1816303c13980a7181201d404d8ed317e1029e0108523160241cc36f83d5148e1c8416581928137001c83c408181320fe40168ba5040e2fdc01081cf000e189c31f8c0f04e615ec601841d1816015460480751da6014683c8bf0809701145fc856d00063034025804f181e15ec6018f9700a2301c3238feb1a1e104414f80b307e901460018c0d0096013c607804517f215ec601856d1f2e30142038273005a2e945d0809900a2021485e829d054a1074123862718162fdc35d81d5004201546048dd900eb050c5fa853d20d901562918f0f1601014604c8003181a012c0278c0f008a2fe42bd8c030ada3e5c602840704e62fec0b9805118020dac68683b10d861e6c60590bd045e17bc25385130e6e30248308b8680a3101c1b18eef0d9d013e31f82a4809701145fc8003181a012c31f8647181e301c139857b180630b40168ba5010a10746058abd06f1012e001856d0b963032024c0f5181e15ec61440458ada000c6068201008a374460340458ada000c606820120062fec0228c0f010a012c601802d174a42cc0848c0b044210647798c050baa00b45d28fff17ee08040f589aa808b080431f8f0b153e17e430e4003805a2e94001856d009201145fc848d1ffe2fdc0258c030ae2303c2bc804e809700b45d281ab0a0501165c18002808729540108ce0800700b45d281f70086303c001804517f1000e0018043181e16bc0168ba5000e02141fc804b18062a1c02a8c0708261a7c605807521de2fdc0288103010101d60168ba50532381403b808080ab00b45d28007174202640288bf721de05d434b8b15180206e401180538ef61b9c580404b87f2001c75e841d074e0eac6038c0b0096007400d81c31861012e0168ba51d7a301c314809916021b9437387cd0f2a16fc219869d0a42148c5794003805a2e940258bf9091a3ffc5fb800300a2300c75e81ab180d000e0168ba500060202028c02d174a008479e8c05081e013e1b38c068097010c6078045810a09cc0168ba507f201147588c031d7a107420b8c071816301431487890a1a05240a7817317e62c4c5ff4045805a2e94003808100aa1de46d68e130205010e0168ba50af2301c0428099083e106c6018c051bfa1dec373804500923cf40108bf71ffe010c5fc4049805a2e940f181ef17f23ffc5fb40458af2301c0168ba50836301420f8c031bfa1dec3738421181602640218bf90b3a012422f8044809300b45d2800717420004011802118022fdc8778175162a0b7c1768c3e808700b45d281e3009100be1a98bf4805b012c2b6802f005a010c5fe402d80ea00bc025856d005a300c0278c0f07fa021420d84b3180a1e441b28774805f014460680a717fa07cc025804f181e014c5fc859d0b2e014460680a717fa02a4603862f005a300c1fe856d01362fd45d0802f17e20f3457e87910f2638046ef83a1101e12245ba8bfe805f014c5fc8051181a029c5fe80a9180e00b460183fd010e012c2b6809b17ea001c09f815915fa1e443c68e01073a06e41d0836518021ee4602802f0e921e020acc04f181e02a4603809b17ea14842938e291815014e0168c0300a230340548c0707fa029c5fe80870106012c2b6809b17ea1c0c13281590359012e0168c0300a2303404d8bf500962fe42ba80530106021c05380a90e062ff460381ad04ca0ff40acc3cd212a20d2029c02d18060144606804b17f215d40278c0f01362fd4029815917fa15e42998c07010a30141fe842106ca302c1ce8d15102505665fc802d009e303c0288c0d03ba021420a84ad180d014e0168c0300a230340258bf90aea013c607804317fa18bc2f14043805a300c0278c0f0086026c5fa85790a66301c0428c0501320ff4210836518160e742938e010f22014c216404b8086026c5fa81cb2006071c2458b6d17f600445fb804b005a300c0288c0d010e029c0548bfd180e098c11881e907fa23d2016c04302b200b40e88bf702da2fe426581c682db0144606804f181e2e8c5fe81590152301c317816c83a300b40288c0d009e303c5d18bfd02b202a4603862f09162fe40b6c26503ba05b43c98ddf03a105b60168051181a013c6078ba317fa05640548c070c5e2e2420f81ed075d00b60288c0d009e303c5d18bfd02b202a4603862f1712001c2b6859f17f209940ee81d70e8e1d343948795036e05b40b78bf7005a006c0f6c36b06e630044e28c0483af013c6078ba317fa0144606859f17f2077413281590152301c31781d082b3013c5be410f84620a0a027c04f00eb0564603404f809e300c0288c0d02a62ff40538043021d013e0218051181a013c041807517fa043e68c8d9714fd01d60278417180a026c5fa841d1816050c2088c070a4e0144606862901320fe4041804304d210c4029cd971fc9013e0288c0d009e1c04525404f97aa010c0298bf9009e01d40878c0a82b3010c4ef410f8086026c5fa896b038a301c5b68401072501d604d8bf5081a050c04280a90726301a029c1d718160de42068051181a026c5fa87db17a9010e0298bfd00ea02646038ebd00a62ff43808c03039e014c5fe820517ee07fc5fc8051181a01d404c8c070af2303c2b990770e5e1dec003840f082630146058dfb10121224021407580a6))) (q (q (ReplayFast.packedGroup 6 0xc0ed826517123ac2027c04f1d060142029c57b00a5014602a840300a2301202ac04b180e000c0028bf904ca00b45d281db1712031c06780538aea03d46074051809637ac603404f800600145fc802d0191012e1cb8003000a2fe40168ba503b612b40424043805a2e9458086e5068e377c475402f8352302a002c003005a2e940028c071bd630140218c0303e200ba021c0050ac500be0028c07005e3a6c605402f880600146038003171200b45d2802f181a03d46078269092e38146ec856d00423fe45fb402f86ca000c5c4802d174a021420a8c0f1f961dec37389f8800b000c5c48277005a2e940028c0d03ea18bc04283f9005e0ed46018153181e126c210841b039a302c60282df0532010c5f882ef119a2ffa021c49101fe25a40008052805f00b45d28c0d000618bc0fa8425171209dc003802f1806167c20e84170756303c3278c0b180a26b40e081bf0216012c0e9402f8ada0fe40168ba5000618bc0fa8b8902a6303c210841b0c36302c6028dfd0ef238046ef879115fa204c2908bf502d60d04515828717f608bc8634005800609dc0168ba5005e300c021856d0b1a303c4de82690c5a013c0f88b89005a2e94580801d000a00843f58bf70ef205d46ef81a7045e0a0a027c62d07fa2e2436e86e71b8e1e542844043805e300c7fc804317ed0126131810e8087000c13b802d174a051c042402f80062e240168ba5000e164c83781a917ee302c01081e707fe3ad4607817f04d218b40e6805505be0a646048df100a1000e0168ba517fa000c60680430092301c0178bf90b2606aa025c14d17e100be0168ba503be012c5fb804f17f62ff40178dff1b921b740248c07005a2f745d2404f809e01246038bfd0086000c606802d174a02144ad90d3082e189c6008c0500462ac2025c049180e2ff4021802f0095013e0248c0717fa010c0178003181a073c103820117ee2fe4025c04b0dba372483b8b7c809700b45d280991cbd01265fe8ebd0085011622380b31a3d010e0428c03005e000c606802d174a2e841fc804300921ae4022804b009e39841528c0f180e189c03a8bf921662a7c2c88077180a1064605810917f62bdc51c837880ef02646fe8e010f2210cc4e2842f0a4230041e7838d08ee13dc60481690f1e2fd203ac22f07f200b45d28273012e07545fb824717f604240b98074809700bc001802d174a0d040258bf901362fd403c8c07013a303c2108081181601dc3bb409d805a2e9413981df012d01e60168ba501362fd404883f9000e03d475c840f0daa303c6058c050286381c70087291bf620242a4807917e1026e0168ba506a62ffc0ef827114121cbc3bd8081181e025c6038eb915ad025e0168ba501322802040c0f50836035c603404b808a1ae4001802f00862a7c0018c0d0b1a303c0228291045e00bc02183f9005a2e940258c070132088c605810901022fec5ff89db05de0d4c5f8892f17e9012e1fc8eb9081e302c0258c048103000c606802d174a088c56b4045800600bc02183f9181a00b45d28f0b0542303c3238c070132025c3658f3b20ea2fe40408bf700423ce458086dd1b8e37f46028419008a302a04bc02d174a025c5fc808106d1025e0168292810327448774049800600bc6018043181a00b45d2804901020a843218f7103d606945fb4081805a2e943b2825306d101d639c8c0b0baa1c1a024c003005e300c0218c0d005a2e945d08049180e01d4785841b180a37f43bd86e7160200847838bf680eb0fe4601802d174a00bc0248c0701321b2c79d800300862e84607907517f201d46028419181604245fd906b0d7501de38d81e480eb0fe4601802f005a2e940248c0701323cec3658c0f20ea2fe40018c0d17420edc21182230c861aea024c003005e010c1fc8c0d01ea191c75c840f181e0a846058c05045e191c0258bf900922fdc5c68bfb0baa1f82025c365008a0e8c3b987771c1e351c02582df053201dc5ae404b838a276c387404589220112024c22f20ee05bc3938e0f0ba2129c771824b17f5010e606802d174a073c103820117ee2fe40108043181e41dc3978dc90ef61b745808c071d72103c6058c05101237ec022c09717e1010e0168ba50042001c07a8421180e302c04c8f390a920b7c021402f800630340168ba5008a2fe402581cf040e2fdc010804900ea300c2bd857d0aee00bc60780f50c7e3c8c603822f013208845808c0b0dba1b7c6e3872103260b14040841b180a0d944b486c9091e124404d40818af6303c2b68ba11e86187a03ac003181a15b403a8c070c8e10444718449205a172203ac049005a2e940018c0d0096081c5fb8021039e01145fc856d010a0fe420e8417083e302c6028c0f04e601d4600836b076202640168ba51602376436e814d1b8e2fc4255818109461204550907280eb10941ea8ab106c62c0430286dd0ed60eea024c003181a012c1038bf7039e01145fc80750092301c0178c03010a02640168ba507f2107420f8c0b181e09cc55e8bff1fe61ca404e402f800601145fc804b0092301c14b8341005a2e94606820717ee00840e782211602302c36e86e31b921c6c04e81e5005e2ffa03ac02d174a000c606804b040e2fdc01081cf008a2fe40428049180e026404082a3045e01d4601857b0afa15dc1108c0f1602302c20d86dd0dbe30146e3872106ca) (ReplayFast.packedGroup 6 0x79c74980531bde0bd436e80b51bbe1bf407e84891c7a303402a8ac1181d0156001804f180e02bc5fe8fdd17ea18ac407835e809f011c601802d174a0ffc2008c0b181e167c0d4402f808e300c001802d174a013c0fc81c100aa2fd47ee83ff005d0156016831717490146001808708021ebc7ee8ae4809f010c4244047800a2fc401683fd081610246038027981e009c605404382ea00b45d281cf038e010c5fe81f5181a41bc2c689ff1805010e00180af185a301c60783fd0b3e300a01fc175039e071c34b802d174a001c5d082e9162a07c4600804717f9002e0168ba5000e2e8401f800b17f2010c0e7800d05d20bc40f881eb17fa2fdc0ba8049809e011c600400d839e00145f88003010e00b45d281c5039636745fb81e703de2ff460680af0156164c6038bf5180600344614043800a2fc40218051008600243728ddf0dba371c398800517e20534605814517e600fc0058bf900aa2ff40018fdd00ee0ba41788079180602045fb8b130006021c7e680490ba6189c3168fd3181d02060018fdd000a2fc40168ba5000e2e840ba804f180206e41b0896d0ada0e6c60481c7091226f41a58c0e80f3000c7ee800517e20534605814517e600b45d28ba103523cdc0ab407780063f740a8804300121b9c3ca86e50f9a377c36e8731000a2fc40a28bf3029a00fc0058bf900aa2ff40168ba5063e2fec03a8bf71b3a42dc0fe856d181a18bc57e8a2b0e660d346c1407582e2087a005c03f00161b746e486fd000a2fc40168ba512de3bc45df40438086000a02ac00517e2000c0558bf5027e010e043802d1b422e9201fc00517e2000c043802d174a2ffc0a5803f17f20b9c021403f800a2fc40168ba5000601545fe80ab17ea00fc5ff90ef17ee20540168ba521de2fdc0108003000a2fc40578c070296021c0e789db17f62c8c3708c1680ab00fc0168ba500ea079c0ed805517ee05d45fc40758006021c0168ba5000a2fc45ff814b00ea16ac5fc4075807e00145f88bff029600b45d28003010e1ee436e804b180201d400e802117ee05d40168ba5000e07340e2856d00361e041b58c0503fa300c7358c0c80eb00145f88bff029600b45d28003010e3762025c02d174a008c0254055805a2e940e781db038a2fe2025c003010e00b40208ba4807f2ffc01f804b17f1014e07b8db51d25012e16f804b0006021c6038fdd015e2fd41f88bfc809700145f8814b005a2e9416f804b1be22ff2027c1751629012e001802d174a00145f882df0246070455440438f72378436e8e76807f00140d782f6800b013c01f8dc9000600142948087010600b45d28ba101f60b7c34c804317f2012c0e7828b1b4e2fec15b805304e6303c6b18675167612ac601405380862fe401f8dc901f60b7c02581cf1b4e2fec00180050a521a6402780ab17ea021c3dc9107027a2ee2025c04317f200b45d281df0095013e00185db0009012e0218bf901f60b7c01f8dc9000600140558bf5015e301c04380091b4e1b845fd804b0682013c5ff8141140e09c4608856d0f72303c83483fb0bce3012027c529000600140558bf5063e3e0c09982d1205a2a4a025c84700862fe407d82df007e1d74001800501562fd419e8bff02822572021c0fb05be00fc3ae8003000a02ac5fa802d174a048c1778b6d03822ffc1a4833b04ea303c22f8848807f14a4001802d174a001401f8bf902461a5436e8087000e2e841f18e5117ee3004877817505da2c5201fc6dd001700b45d281df0013000c043802d019900162948009180612bc60584a3181200b45d28bfd000a2fe40018087045a1c643c8800b180e0ffc291842d086606ec57e8fe50c5a2e3c606400b8a52002460184af1816128c6048bfd000602b45fa81430a4a12c2004cbfd000a2fe4132802d174a076c294848900121b746e38dc9007e014c0db800b073d00fe294848900121b746e38bfd000a2fe4132802d174a076c6e48007180e0ff41cd800b037a06d2004c02d174a2ff40028bf903b63ba4001400597fa14a40018087005a2e9400381030d320bb40f880050dba2c42002c04b180600b45d28bfd000e040c0f882ef17fe099c001808700123034002803f1812391c605840905321ee2002c007020614a434c84890ada070400283c716b10026003810305da14a434c8489174200242b68587000a19d42548c0a801316bc3ae802d174a001c08181f105de2ffc1a3826705da14a434c8003010e2e847fc8bf7001230247238c0b08120a644f18ff517f6301435f8b27181d00260168ba5004207c416f800300122bfc6078b6d00863f745fa404b800e040c17685290d32000c0418ba109560ddc06240058812371c1d04003800e012c6018055010a1074605814d17e2041402a804b1806021420e8c0b029a2fc41d5804f180e374c0258c03000a2fe40018b89005a2e9425184af1812302c2918f97045a30143c8842d03763f9202ac0850096300c02a8bfb00ea2ffc18f86d080eb000c0028bf904ca2e240258c03082e301420e8c0b1fea1d0c0278c07083e303c316907c80ab013c6038dd30096300c001800517f209940168ba503b62e240b98e671ff6381c2b687370dc20154600836b1f2e3c5c6028c0f0baa089202ac0231601014609f8bf4809f012c7068c028097001c025807d009d012e0028bf90096301c029802d174a)) (q (ReplayFast.packedGroup 6 0x17f47b8428b89de150a143c54f0b621592142c90706622732141c9af0b6a2d3a13acc8d03be2f42139c6710cda19cc83285a884e30ccc6a0426d89ee121a10ec21d0c6101be041806e84cb005c4068ee11e29098e314862f197507ee052835c80c301845aa85bb135d07460fd8e34829b0534248897b03a1097e34c84bb213219cc119424b89de121a119c32509bd08c61a4834f18a508b67b790e0844b003420d8904844711045f542218452376a10fc4c5119508761e885d684170c1443c4203945a24b451441ff88022dda0faccd10c5632d20f7c0af089107b630888ba806b13c421d865107e6028401a41eb8ce6116422d82ab1eb507a61c186eb2055079e33686710b4900d61f9803507d9079634385010d890776214863683b71a745b04195832a067400d41d788ae03c20eacce71fdd074e4548855061a220a0b5c0f502d504c62d8813083a310243b041c38d1248ba0dfc679151506f62fa8986809f1a5402741bb89ea1eb20dcc5fb1419022600f8088836f106c4b341b58bfa1cf2018c12d006106b62fa8a0a8357115c50f41a98576177a033c2b100cd068e0078e4e832719ec3424123824622ea0c0c2b90f8505fe1b58375090905f601b8d7e82e713c42a541718bce356a0b7c383099228d20b6c54f08de16c45b8902a82d72a2402f4043889a45ec021416989e63eca0acc4f31ad9054e1a387e8829f01241c7414b89e6294207fc0ff01e105263478d78828f0ccc4084145831e3eba0a0d13302822aac1878ae882830c041828b24827b04f45ce860d173d04f63038609173504d60a18141103104ce199805b19e6091203fc27b00fd04c62a791a50f9215fa091c8af098a22c2087c3bd1165042627a847e81ff2dac2a1402f856e0cf4017895881fb42c417e40fb826a0b5a07bc4d30d6103d62fb8d0081af063c3de874f051a159a067c6330fc6339c36340cd88420bcc7cc862481930ff446140c78c761aea062cbd907a62f5a060c889060e226a00ac011002a03a205dc0df01b2236205cc0391df502d64d189a48167171484140b19072231c06a887e814f027c0384093812637541a78a5e813b0e0c759409b8186464204cc5f91dc5025e15787d710b5021e05f81128063027c018806c8103005400781a680ff16ec30490d7201901f62fc822904bd01ee214863080f313d410e40778bf633ba03ac61512c101562fe82910ca1014e1c590a880a3228478a404f8aae0ea42d1404b855e3c54406835705f200dc8004049802e004c07340479a961472021c66b0ce60bea01fc5550b9100be33b86932106361491682fb06ae42cc24c89d6805b3a741ab4027815e3472010c3331ef5007619586d6801b17e411485f08017068407282da80130b5c16e80c1006204c403684f501d1001e6a783ee800b3fa486c8b5480071874311841b0be100060028bf1000e0b8c00382df004e2fe4006800517e200b45d280090002000c043800b21de2fdc01083df00822fec36e89db0dfa0c7c14a80b51835002e00382df004e2fe4006802d174a0024000807f0006021c5fe80b104d2098c0058c0f17f6300c07a8cdf0e2216bc2b6859d180a3cac83f8992800f00145f8802d174a00240008003010e001c5fe80b104d2098c1338c0f17f62ffc07a847113f1001e0138bf9000200145f88003005a2e940038ba1024600bc5ff801d17f60f7c1378bf7181e43bc0ba81f90b3a0ba4024401d805e2ffc0138bf9001a00145f8802d174a000c043817d063e2fcc6a9801d00422fdc0fc8247034500be00180af180e009c5fc800d000a2fc40168ba5000201fc03d808704ea305460780410dba02e48494027800209c41358bff17f62ee40028bf1000600340168ba5010e2e52006c02d174a0ee4000802d174a00345ff826704ea2ff422f8c0e801b000403f802d174a003401f83688013000403f8003005a2e940558bfd04ca099c5fc8bff001200340f3803f17ed0026000800301562ff41338bff04c62fec1348c0f04ca2fe403f807b000a2fc40058c0300121b745ad848904da1244604834b1815002e000826717fe098c5fd8269181e09945fc807f00f6000c0438083005a2e940038ba10b3e33ac17482f11a2212245888b5b0db900060028bf10006021c0168ba5001601f40138001009e3f72013c05317fa00b45d281db00862fe2000c00b005a014c00180b1004e30145fa8047180600145f8802f17f2000436e86fd1b9234e47cb84890ada2cfc3fb4027800a2fc40168407080a009a000cbf5005e2fe40028bf1005a2e94029800301622ff400580471806021c020804b0002300468790cb0ada12244648d470fed00be0168ba500a62ff4017800b008e300c001808700aa2fdc0ba906f1fb23034607874b00a101560168ba500a62ff400180871d261b74398805500ea2fea02ac6e51bbe014c5fe802f0016011c6018003010e337c6758593181e303431587af101e0d0419f8bfe8087014c5fe800b005a2e9402183dc80a7002c03e800517e2000c043802d174a02bc603804f809e2d1a017c00b008e300c03e800517e2000c0438083005a2e9416f802f17f2014c20083fb181e30141b9872d0e062e62029c00517e2000c0168ba5180e3f740578bf50fe22ff2017c2df008e300c03e800517e2000c043802d174a00bc5fb804f180e3f740578bf517fa) (q (ReplayFast.packedGroup 6 0x1a747c182570a6a017c07184488a6b227429a4559810e35720d1c89d0346148e42f832b1135068e44e81a284c317fc0318260893319c4336867306fa25342d6442f80620d720f5c67b001635ba0d1c1a3055e1a5c0e085d705f906ee0f581bb0ae5068e0d185c30a920a5c7b18d430562019c6ae8ce5085e02962e18165014a02b424c8214891b1564291441785623e0c06e83d08347051c157869703820bf424f8f150346456c157869703820bf424684c11e2a065c028880d0136014434b81c1082e23641d4903d143646e22edc1010bb3267419b45d79a86174e24685bf855e1a5c0e082fd0cf604044ce82aa828f1a740a3440b81c6102a2dbc44d05560b72274c2b3089a014c27445b58982152c58c45ab8c0e1f9440e87e70c65116e339845b08b20cda131c289042d07d613181f48b5309cc16c45a591520ca444145a1913a017a2cfc4f31c160a242cec6011ee1165e2cb88968b3700cc128c2511f6d165e1858854843f087c46a4591956613244464211805208422c5c95306620ca449842738cce09ca2bfc50117010336066864e861f0c3c1829124861f2a9c1878a3a8afb15f4481832b126115f6196833313dd0f1e6a182b1078d15e66a586248aef0a5c2bac217216e08522b9c563033e065c2a9456f8ce60ad4156456385ae0b7406f84e88abf193c87785a68aa713a41a582d88a930cfc299c2b11a86356c190451f85ae0b640408ac887a70acc1e944a788e235d4328449f894e127c220869d0a3d127e220869d028e127c220851d8d3a0d1a24fc51d0b5e127c217c297085e0e1430c864e8a3b110434e834700be147424f85330a1214d615882d71aba021c7c145338dae207491188b31f3622c2296c9510a8d14a64f6889687a319e41e84527908e0c24422452589d2148e22682d88a130ef447d832f121d0a16142850906662472290c3331881147e1a3844109c31a7427081468a3b147412b849e8a3b11044f5451381060a8a286c21b01d100ce019803702751426160832f050914167d885448a070fa427dcc2317ca31644af8c5e89d71a6444a44e19eb216bc02ac91b1c5a015226fc43f086f10dc04244c5918e13144684035890a17ec4db803489970cc48b944bd898e234225dc05f0ab608ca259c3490a5912c600c8013034d12be4eb82f6895b19fc70d44418882129a254c457097d129e2d988b48947274424744418882127e2de8848893719e4661865c8933193c42986b50ca1125e00988d2863b0c7417d448f85fa12361578105017a0b62226c0e508990e8e15b83a30645122e1898848890f19bc2cc84be890b17ec9004477943a1202238c6b90c9511be33784ab102d1106522846f0882437a237c5af052e1e9c5428e311ec5117e56680150202097a226c0dd0035112626c81688883350c0cf8f610cf60adc2d7869703820bf40d1833711b20ddc40b4417855e203486d8416886706a47b6441785563c52161c2c30fd90ed61da89290662290a1cbc39715b5051e522814684af3e0c15882d7032e067c44e867b0136095c47980bb0aaa037421042578136095a0a3c14713d510365b083050cc1051e45c8d43030e19fc0a388b70aa2406c27d87bb066a1f3c7a982190bb1051e6a18f83006e061c15884170cfe10340a386a5098210cc06e83d710be20bc2ae81970666330c2208611037e40cc45a444185de03c2219c4351a86061c179885f115e20bc1998c971159051e3ff885f028e20ba206cf830cfe0d1c07188af081a1a94260816916e510361a38f8301c622bc1eb8d4301b20aac0c3867f0ffa1ef42b386591a86061c3de91191f06034436d8b731f0603640718d43006e0ac433d816901ea130426c840d08631174479442f810a10b60b08427852a0d72210c2b1083b0b5c0cf8d5d1f06106e05f80e8882f27ac44e83d6882b0dfc0688a14881f181c03d440d966603bc595440b83d61202204c6151efd03fe22b84ef01fd075e26681d681ff407426680fe82e710ec0b9408d93b60232105c20b155d05a60af81690295101e0778aac880b13c482d44038c3602121ffc47905b10ff6186887487e70c0444d43f1853635da1efc76907bd0f8e01d8cc287bf19e427b82e6878f0f1c6ae43d791120c2c42443d188ae23ca152c485054a116c22c81a10332006a062c0c5175a0f441eb8baa87bb2a741828a4287ab439441743d3802a0b6a1e6c5bd0b6626a21e3c113010e020416e43bd8662481a1ddc0a100e10c06444830110e90c1e1838848877313cc85c8f9900490ed619491428747275c17d438796aa2cbc15f838716910e865488929066627921cfcd1f073b03d402b439b95f20ca4531439786523a021c9c4d51b090de633d8f9881df16e41c180ef06f10e2e2ff8ee282df0e0c0b780ef8ca619540778564870f10a466243799872453a1bac33308a245ca1b4c67b00ed0d9e2fb873f0f821f742b382190a9a17b21b2c19b05120b7410b8df306b90afe15f8b3886c7157433a435f8bf634821a5c0df09d50d1e44d88bb06770c24444431d8abe0412062c0c517510c5e2d8899485eb0d841c342f38bee13c47b842ef86fe3502152c2a505b50bb60718f5b0ce62852174c0e31eb619cc24042e79f32017a171c5fb1ee10b4634484fa857304bc7ac42a58ce6121214ec0e304d90a6607186e914290a4e1728c8e851b) (ReplayFast.packedGroup 6 0x6640d08cc31a7222740fa880d05b242a40e28499079507d6129848d1a72227433d894d03ea346c2d185a70d2e43ba0fac4db08f23b8a0a6c1a10332011c33d814d03ea17f47ac913d198601544fb85fd1a96059473f80ad04ba193418d8ad283eb05340d08199008e22740fa824f0bfe0d744f3838f1986175c1b58d9d07a610bc0a485d10b4e38b450d828a885f134c23d85d10b510f4e0a681f5049e011c44e81a10bfe279c0cc8cc30bae36741ab8335030e05c40a485d100c20b4612082d11355093e023867b1f3e0684023889d02e205242e8824f101a0b6431a8272849f05240cc82d5049e07ac34b85ec849f0e2422641f5913a093c023867b1f3e05340d08199008e16240b8821b03ea330c084842e83eb22740a485d104360b5406e81a1033219ec12e844d091a330c295837d13b6165412088570c2207d42cb4171808e186c26d414d83320a440a68c5702e217b210dc6e9090505c6023867b101a0abc24b844c829b011c148889d0ba2036e34785dd1af1011e33d80470ada195c023c57101b619ec0a6821b0bea3d8c911833504d618f432889fb0b5e048c02388af115a22ec61c86a8808f19ec2b8821b1ec6053406d85f51a86066c0cf863d0caa09ac328864d0c2e39fc4fd812303fa189c31b834105e60fbc02383e902e2316465382e50d05086e0a6857104361a7c78a83d3042e3e3c2e4469f843615c40c3819b116a22e4417893b10bd19561c880170ca91a162fc91ac843715c488080db0aaa086c2f6465581d23e0a2c4c5e306b905366a185710b12053414b85ed828e22ea2c4c571040e067c355866d05b203a405f858906a643c22c4c57106b20a2419a865489f71ae479843199fda17ca085c3e918b2329c17284fa80471a740858fed06321d5c3ac87470dc6008a085c66b002e042c2ad837d076e34d41f4893d18b20b9465345719a86036c1588f83006e03a405f8a3f064d000e00185ec8a7b15742f6453b9be60b720f0c5c31491036e6a180db084207820fbc4390109078620080db83ee078402a80da83ef07dc21081f708030ac428f426f8c8209aa0fbc1e101b619ec0cd81a10bfa07dc2e68f7104de14442c485830a1a3e0a137c53f015a352c403844483ef036c2fe81f70b5e078433d85c11af219b47b882d901a209ac2889069100e027645b88b1115e0274456426b8a7e36da0fbc5af03c2061c06d84c103ee17ec111c8af19e222b20fbc4d909aa14f477141e19f06036c7b182d51eb2147a09fc84911760c2c44440918c8a14ea045c08b03be329464e8cab18ca31442488090811f07dc0f08bb517862f045e78ba717622ef45e38361080215c4137813f011d022e5e68bd1176e2ebc5d9822304d6022c1728de88ccf0b5c1598a488cc300dc772465f8cbe07640ef8bd28cbf2f240f88c908c43188417282e118a918866268c948ab30b542ac40db81b622da232c465072115b616b82dd0cda19c4015850c829b2034028841b12b1036e06d81470c42036c34e812309b2127c0a6861d169a33520a6c56d0d3a048c26c849f0c6e316c33d82df101a0abc2cf848f0436030c0ab8869199a0cd40a688188c43188406d465d8a7610f430046218d3a172422485d083cf079c54083a70c41195e718900881b7036c45d4637820e0abc2f446318aae169c4a6837c81132f9c0448c248bab069c150801902f6020c7e987aa882310440f7448f855e1a5c24745219686250450185211691163e05582a0854f163c1bb801a843719ec10d40db81b6187c1538c5721061aac33682d721f61754316c24110911756355866d05ae0b6401b80e9017e438213ac84904ea18c40f0863684eb07dc0ef8275195e175465045418c5a15041ae42a78b5e22e415388ae85a326b416889a68cab20bc458885f0666468a31ec4d50c7714f435d463794fa2f12317c1cd0429036e880889d0083036c45c4039807200ec16e40238c5e307c044804100463082318cbe117a217545f7462f97c62f4c4758be88c5b02bc150406b8c0201ac1f7462b9c5e013407282dc8c5311ec2b7c3890add0cde27a845b021212041c480dd07e20cda30fce271c6a0b720fac1f519aa32e43168cce8c371a3c2ee46198106352c81745dd8cf60ac47c1848d0bb917c628085f089473c5415784a28c273c5415786931b36123a246c6710aae123210dc80d0b3e1a5c10d42a791621a2415340db916a036c42f42a7889e0a9c2d5460583de24e41ae45f18a1e2e122f4c2d705b200dc69145e78b320bf2127cf831a860ac4043824f078d0ece04183b2849f093c19345e5913a17422f1cd4b1271177e8418693055e014478a81a703fa123a2eec4730ce907a62d8854f03d104e621d8139240914ae7ea88d90cb90276227809c872b19642364143885201ec298910f0c6e14ac13481431b890a9e2a887bd0fde406c15383948adf0fc416c426d86fe034413642ad89ba0ab2274c66d09ba15ba264d195113d08fe303823f22ea25e432b8630890f19ec1f243f18ce613a21e6c5fb07e10e7e334848682df13240b7428389f20e7a06bc3cd0505032619780d681230244064435f88760d7a174c4f705d10fee1fd86ce8baf19ec04b459f855e2b320ffc26903fd024e0f880928a6b17e453944c5898a2382187c30f12e906ee07181bb10d6167a083c9cb1156041a224c89d0346))))) (q (q (q (ReplayFast.packedGroup 6 0x44c085403f9a8601fc01f8047012a065c08380db042a061c01c80c700f2010433d845b0a4a156c1c4811b0c5e0ac442985f3004308640a38a03165e00844a0411b802e19ec157811b1629041e01c836d0a49036e03f829503f2065c04a803900f200fc02080470cf6036c292801706d6041c158869b1629041e20185a681b701fc0fc80da812b350c01f807f0082011c0cf8197012a041c3178215101a0374157867b08b6157433a811b85e20d5a083c07f007e025410a8197033e01040638079008e2a1422d8525020e0edc0a38a0312822d0c19984530a1e33f2083c5550cf60df41588156812b01fc0cb819f0082011c14a80950a4a0f0c042409580fe0a540fc8197033e01e402080470cf6036c22d85250ab602542ad83a706f9036e4ac833d095d031e0cd826280f300fc4dc8c57018900fe6a1803f00fe066c0638079030e0dfc2d78147128209c450140c7807e011c06382dd08f603ea063c07f220203160c3807391720c5c45a403f9a860104039803f00fe011c0cd820700f2172422d80c501e207b41ae8151028e1482062c04700fe065c0cf8525002e116c020867b09b613bc7b886fb05aa021c153837d0bc20c9a039c0731a85023e69c831880e7011c0208a3d00fe066c0cf819703fa03140398cc3020e14942ad808f01e205346bc408f8cf61a9c4d9407f9a860104023867b00fe3e64047847d1f05015602a8f58811f01fc02380410bea27dc33d8f99011e031c26d811b0436185406980e512364342063c6ab02e21ac2047c07f008e01042fa89f7011e136c10d80e5018e173486880d2818f19ec0638f98811f19ec023804100fe23a42fa89f71f3235cc06290fb020e031c06d821b1af2023c0a6cd3507d2046206dc67b1f3211e47c140c785223d64400809f0441026635586b10cda11ec16c407f818e17b406d8041008e1aac3588c570cda0b6423c809900fd046642f8889115a046441740db808e174406d85ca818f011c02080c50ba2031c4e8848f00ff22e442488b500fe217a08dc4db0635031e1578051101a0104023867b0bf206647cf81c50636155424b849a818b203433d8d850d2611e42398d3b0132177a020c0411a85029631c8a648083011c020867b018a031c168819f032e0a5c22d8525014a042410a85c70b86046c87182d50d36355a08dc0c505a20a5c0cf8041085a011c277867b018e116c08482151dd627dc31c81970a4a02941b5836d1ec614dc211808482130a5c0cb867b05620e140fe81cd10a6193a063c0c5030e011c020814d0cf6203402882af011e031c1bf847508f6361408484cf071e488c14b842d04d60dc433a808505e210e410a828b0b5e13f42b587bb19ce22dc45d899b116904262fd8138818f01040a68047018e03c4335845b0945031e0629225008e010426980c5029a2034047835f00a213bc33d89d10962434424785cd079618b406381e6818b053408480470082029406284ef02360cdc2ce411b8076031433d8d9d1dba069c23a8d1b01ee34ec0a3869b135e139c1204109808e029440680dd029a010401d84ef0212065c7b8811b0c0109ae0e0848e82130534052803b21a2183a062c4ef0c521672052c047008213bc37d814d0ab1023e70a8d9e80f317442e481fd091d01060208d4280d701ac6cf4041808e010403c84db11d20b447b182971a96336c22d808f0c9e194435c84810c4a0b5405240958d3626ca047c2d103fa01040238197033e149400b810500f2136c0f688e9029a01cc224408b8c82023a03cc0411ae601e42e3920b0aed01e60208d730c4e0534023808b0d6235e46c2866b0cda43ec258807905b20ec4072838f00e643447ca847f1a6a0f2c06283e90129031633d808f8c8e09ac1ae408b808235cc0a680470cf6031435590830cda041c87d807905b2039423d847900e61aec25890d10212022c1ae85790c9d022e6b983b100f20a6c063808507f2352c0f38b971092023c04541e784ea22da084c64506ba352c66d40c5829a011c353867b0212069c0728f82812b212404a863f20d220041ae4095812a2f2c0628bdb17da15ec595409583be326c64c8ca3193e32b46458361012a0fea084c0111a7611cc76e4041829a042402088b68213053402383ff029212640f38109150a17b2084c04707fe05240f684990212067c0fe848f066e279c0a68073020e11260e781130a32042a084c047029a0ffc0a4849903ce11240cb819f030e19ec10d82d50a56085422d848d0a4a04240ab837c8a5716bc4a08a0316a60ccc8de41e7832e067c33d829503f2081c22d83370a4a18040f382d91e2618c41d3c3a70109139e2e88ecd0ba912661ff814900c217440fa442f8b1e0d621ffc4db22020b461e3814d9a86011c1ff814d0bfa27da0a6c04707fe05340c3889d0cf6172c07b80d71f3e094c1ab83351b360b421ffc14d030e011c44e80ad0b960c6c26d81c52106094c87d83d3848226a418b89ac815b0a442fe8f5902ca02b427343c999aa2d348be431b8d62093e06b81f583da0fa428c8cd2838b136c3558ee302e319b41ff414d808e053469c8171038a0a442fe8f592306058404241c583420664292801706da330c07884d3113a17942eb8d9d0c6105c60a6804703320684292836d02e20a440e24171808e06640d0852506da330c0b8810982120f246a5835c838b) (ReplayFast.packedGroup 6 0x144157869901161ab4841850d0bd20bf40fe85871b35022e01180730d320abc028880d1e2a19ec0458377015606ec36184dd0a1a17a469641bb804601cc78a880d00a2022c055869902bb0abc33d850d0bd2179a055c2af0d3219ec1bb845701ba05f2045c07300a220340118149011601cc0ae8f15004606ec34c867b08ae34ec2e78f15030e07240b281c701560f4a0e4cf1500461a6415781c5867a0be47ff83548377008c0398051101a0524157848d209d0576039807f02b905d64a582f882bb01cc04580c5818a3c5203fcf150b7e008a039c07f00463e2426086910d561ab4045867b1a86061c039815d06ba05947c180d1006e14340748f270102172c4b088b7115e26d4456415d80461ab41588f83006e03a405f822d010101ce6a1818700fe022c88080728133137478080130d8636ec25c407f82ea057404c808b088617240dc818721de00140a3807f16aa2d3c55d8991194906e616b8213056607320d8c48d037e0ad415985b682eb05fc04cc09902e905360a682dc835b0534333417f84ae008a0aec15d02eb022c0b8c4dd159e025a0aecf83011602640ae82d51a85057606e80e500460b5c1e8814d832e042e2e4862e81333e0c08582b30116008c226814d039202620a6c3a90ba209ca0a5d0fb0253090401d410b85ae0374072802301160f4487d80988117042c011869123de1ab404582910801022e7c1810b1ae6008c34891ef06ba352c73f86ab0cf6022c35682b106ae19ec16b851f006e02b42fe851104ba143418f8a968217008c0858297052204a478a880d02770abc09d851e82930abc33d84dd08bd04ee34c867b08ae198209bcdbb09ba12da096c69511b216b201cc0390c6904a60858297027d042e1ab833d0215046e34c82fd02ea097c04d906f06ee055c33141199b7622ac081410b86ba352c66d80231a86042c12b857703fa227473f8f831b76146c08c85011165042e08385fd0bea0f1a083cd431f0600dc011867b0ca219342e685830d2a105c28640cb89e63c240659108820b152c2a280af1e12104c22340fb80be0c8c06dc12b06f10336510854a819714546b240bd8d2a03a404d850d017a161425f40c78aaa028a04bc38d012d02962fa865081471994218801a8133035c2e68443028e00ec55d807f03622d3a04ac555037d02461798078811f17ec7b883e70ca2032c326403f9f3211a201dc147135d00ce718853a804700cc011865705b900ce011803f01be37cc71384270099008e01f8023007600cc04784d509f226642028056811f18a414c4033807e02440198e0b09e6057c16e859b107500ce01f80df01b200ec011809109a60e347b58e0b09e6057c019867b1a860b5412881370d76094c300855d012a1aac62b866b063e023c04c842d1dc202141e1837c8133150429682a0812b382c26986a7040e382c27986bb0cea094c2588460812300fc01180899596135201dc023007e19ec26d815f09e6382c26c80e3053204ec01c83e50c520952011c03f02d219ec0b5803b1af21ac407d80330292172c103835d0cda0b6401f812f0cf61aec0968d851dc2066c0fe81cf02d2038c08780d106820b0404884430046180201dc03f012a028c0528d4300760e4400b8105013200fc0b481ed019a203401980951a8600ec05180a50722005c1b785d7000a0b7c1a082c1018e316c0e783150eaa1d6437e86e31b9a02240948c60819b00cc2f640c7812a350c01d803f014602940b481ed013200cc08a806108ca08bc034815c814b038c2b740a3812a00fc048c091071a28cc07182e907c6120204cc099007e05a404a80330ba217242b98d430336017c1b7867b217e0ac45694099807e025401980910ba2102c1c64097828e025a04ac03f02d200fc04a867b02d5025601f8033012a057c0a58159082622f42234095807e0a740918033012a025c0a3844103e9025e2218386812b00cc2e885c904d617b203fc8c116a900ce019803f00fe025404b83d90719025e04880991e9e18a42e38a79099d025601f84d909b618a4435867b1e9e42e4267407f806600fc04a809701c60ba403f8480812f00cc171838c812b00cc01f809189ee13e41c6406f9aea11c2019c03f012a025c04880331ae60a647e088e322121352019cd39007e136426d80e305da05fc0af81b9054a20ec019806f0759024604b867b012a3e6401f80a31ae60a6426a815f10d6382c7b58f590536184c0e580910a8e34c490884191ee20ac46a18d5d063e190c0f340a38cf63e6401f84d909b606ec07182ed142a057c41d82a50cd619bc22c8033014623a47b88ecd0a8e0954052890d0199025e04b803f02d2025402a867b05cd025e33d80951f3200fc1468eeb02b2017a04ac03f09ee13cc26a803f09e613e435c809509c6025402a86b11a8600fc27b84f309f219ec1278081096211840638051012d031e28c810f03ea0fa46638be51b3a02d40f18ca6812b00fc04a8f63013b04bc7c140959f0616bc6a1803f09f213dc35c80d101b2037c097835d1eb218fc868853d0139023630a81ad011a034a03fc459007623a41c740798562011e043824c808322e44568429116500fe023803f0c56187c14a81fa807f011c33d804100fe073c01f85f51f3223a47b1829713ee20046a18d4b19b6145c04f819f032e194429285c703fa005c26d81ed020a)) (q (ReplayFast.packedGroup 6 0x17600d82af0046001c33d8573064a156c2d040278c3a2b3c26e8037000a0f2200dc0070046006c705867b07ca009c02282531a85011633d8e0b019605a415080af0142442441d8495093a19846a14027800e006c0118f450ae610b400b845d010a040c28a83a5221212fc21e8deb0cd20e34366401b800e006c013828d013a3d62013c0070046011400d867b210e00ec0138017002611742e582b111e5011600d822f000e0454011803b002e004c1588acb1a86227401b8acf09ba05c40308d9d17ce32a403481df00ba309201dc563033206842a94027800e008c2b9819b117e0a241b28019002e11747a7866d004d006e00d803b000e0d747c1805f025e0de201dc01b000e008c33d82b105b20b5c06c80e301be017c2ae803b159e13740b580968077037c33d869106ba19d40928179013500de33d85d10b9210c42b940279f1e083415685930b91006e0038d4300360a5c25882b105b20d2c0bc80db00bd006e6a1801b21de061c13b8007004619ec15882d901b2037c01381a721a205ec09f8f89210e130456285af0b9604b43018f0b02b60d6419a832702d6043401b803b0a02033a01dcab913062cda01bcb3119e22ca2013c00705b2037c06c90ef030e008c33d8573040e10c48438005159e13746548147169e2aec4c88b54804303b4457401b9596001e01091930046008434c82af000e006c1a980270096075c20281ea8037008400380230cf6006c013c699055e01444068f150cf614342f482fd03f23ffc1cf80450a2a0a3a00dc4cd09de075c00d83450d7500860038023205a19ec010802706ba00dc01d85fd0a7e041a01dc0070cf6008403b8d43006e008c26781d7080100de003802706ba0584010867b004601ac0cd8197033e0ac416c809b0212048413780850a2a03fc21085f51dfa4852013c0070042008c14b82911aca145407f84008043001c011902d1a8600840cd8d9d0ba204a40038d430042068433d824704a63e7c7c182d501d202fc19340219f06001c0108d430046009c6ce902d0ba204a2013c03706ba0464011902d032e026c0858695007500867c18d43000e008c16a8021004e0d4c28f84cd09de1412013c42f0043001c6a1807306a6009c0cb803705aa061c011902d01d202fc0488021064d01ce003842d006e008c042851501fe03a405f90f080d70b5c336867305ba0d743338dbb007702ac56a4027804619ec26683370037133427781048013027c0b24007800e01cc00482e31ae6006c1488f59100e027c11080ac8037008c34886ad23de1002004c0070046006c34886ab00e6172c013838b033617fc8d682610011009e01180070d221aac00d85cb00461a4435586ad0cf60ac47c18d43084217a400a819f040e026c286835d0ab6352c3e9401b8046001c34886ab0d5a3e24039867b00360ac416c82d7017200540d080a3018e02f42ab8d37004e0d742f1803b1dad006e88086ad0801001e0398023000e2034028801b1ec201ac02a88e900f21732035c0071e2a006c0cc8f6100461a641578051101a19ec035809b00f217a407e40798d3205740a4406b800e3c5400d8f6100e6008c34c82af101a19ec22b84f5209e0374246808b0bc6071200dc023000e0abc028880d1e2a01cc33d813b00360a5c47484dd1a46046a01cc2330ab619bc2ae84dd09d5006e00d80c5000d006e00380230d3201cc00d88e900720116157851e80730abc7b185c3038205d200dc007055e014478a80230cf601fc76681a70ba248842378180800f001c01c835d00e60b8c022808f00363e5c403843f0077027c1f7401b9f06008c039800700720d7400d84dd1b7600ec01b86950cf601ac696850c80770d7416b806b10dd00e6003804500e60a5c148803b1f2e01e416e82d91c2a00e409b83ee80f300ec0038291052e01cc022801b02c601e401b8099026f12c468440999f2e11941f7407980760114011801b00f100ee003804500460eac6b24007808a006c003803b01320b740a685cf029502660d685cf0296026201dcf8300460114003801b1a860b5401b80ab0cf604dc0cc809b09ba2b3c0ab865f007504de2e88ecd025102ae33d80ab006e0b540cb80a30b0a166410a40ab842e164c10640079f0601cc00d80450822001c7cb80991c2a00dc6fc83ee8133008c03cc2d70ce619b404c4007808a006c03980230cf61a541d581ef02fe350c70a803705aa04dc0cc80c71df6001a022c01b00e6008c2f6804500f101ae2fd8e290a721932022c01b004601ac00d85ed00e602ac1488045026f0b5428f40ab80460a5c03cc06b0bf604dc714873b0a3501ae27482d8804f385401383ee808b008c27482d6803701cc01184f505c601e4055817d1f2e06c400d82d90072427200dc02302fa3e5c27a82e30cf6039406e8045075e006c0cc8618808b13d41c484b1074a01ac1fa8063008906c627a802305ba0b5c072803907e20e94302806b87da0fbc2ff85f700d505f61d4848d07e206fa055c07900e613d4171802308ae19ec19b86290942427c06e80ab036205f416a8376836317240dc40ab875206c203cc079027d022e69d8661162a19d40be85ff06f60fb203cc07309ea0b8c01183370c52427c06e817f1a86066c0cb82ab0b9218bc14a8e1500f234740818deb095219a4366407987de0f0403c4073804619ec0398f15101a) (q (ReplayFast.packedGroup 6 0xe411388e7098a0cac43887f2807300ec1958039145900ee01d87f316f221c45bf406b8d261aac0fe8f6c800b0e3415f8004807f350c01f8f83032e067c15888bf008e023c0358016811f0374661855d096a005a045c017055e17a417e408980d63c52043c2af01ba3db4231806e80d71a4c028c2af0bd2118c17e403f803a22ea011c023164900e65078a2903d22862011c059163e2c0c0f48b0e803b22740038051003a170c0d180170d2e07044c7401d8046005c7c18d43055e00740cb8051008e009634c82af1a863e0c6ae80bf0cf6019c02f812b070a03348248e470a2a0bf48ff81fd007d008e00b801d055e350c0cb8f830046060c0234023803a005c1578d431f063574028869d0046019c02f812b070a16d40124023802e0074157841c803f07f478a401d803a013c028801d06d201bc0cf8197002e0abc34e867b00721a74028801d06d2005c220867f16321a943fe80070cf6130c1d086d6803b01bc0cf819700a217d400b8441055e0b7c34e8007039e19ec00f8077003a060c66191f71f0611344fb855b02ce146430884db01060bac035911b040a08243278fed0045020e257832280d72394043806a803b1a7400b806f003e01dc091801c80ef067c0cb82af0cf61a6411982fd0ab60404155401f80de067c0cb80510bea005c22082af0c4e001c33d81f903fa074403b8183198647dc4fb852502ce156c827867505e214641f48c27197a31b46608beb003e099c049407780de07f400b819f032e01442fa8441055e1a7433d8f83010608cc2ae80bf064e358c03b4083871a048c26c8021199101e6406801680ef07e40fe864a80d714642814051800e005c157806b00f2005c0358183055e203478a8197008e005c0358051101a037407282af0aba413a028c06f033e065c0c38051000e005c03581830742110466182ef098203c470b854f097a235a035c017055e001c33d806b0d2e07040d1855503521764219406b802e1104003806b1a86061c291807680ff24b44c088ee80ef46f470b854f11b901ae02884c1002e0abc003867b1a863e0c0c38197033e01ac119809b0ab613ac2ae406b8d3a0164113821f00ee1312028c017055e001c035805100f31a5c0e081a30aaa28da028c06b1a86061c00b81830882001c028406f9e2a005a035c017055e0b5c03581c10ba64882035c017055e0b5c00ec187101a034400384410cfe1a943fe87bd0ace3ebc32c879908d60072028c0510d0215f48ad40698a9e1602028c6a50ffa1ef46c487df223215f2027c5f71b19012e03789f500de01fa00eca13003a2c22022c395205500ce1958c3a803709f44734017800e19ec00b804f09e6006c7cc8bdf0a91006e1588017009e22fc33d801b0bda08d414186008037012c1588d43032e07347c180171b76001c027838101b2067c0c388bf0ae62b2c279867b0aba01a40288045046a03d400d838d067e0c842f0806b113600cc103807904620d3c1494079988e0b946314069802e3e0c06c8d43033e15742b9804b0562001c0278381030e22fc56584f30cf60cd41908051008a08d407a801b0bc20e3401985af00d23f04471854680d30e3403440338d5615d433582a307660df200dc01b0066446c296406986fa19ac6bc84c104450146034804f802e19ec1588acb1a863e0c2b988bf01a2017c2ad8051217e020c2fa85eb076e0f0c82e867d009e01e434d85c713f603ec32484c1066a10941f48ce309ca2312027c373000e170c02791270abe169c26b8b1919b607e419f83eb1135020e00b8573056222fc02f80511a86065c7c18acb000e01e404481cd067e42fc6dd8082811301e400b82b1159602244788b19117e017c2b98051217e025a044c0790112005a041c51907d22524447888d112e224c445816d112101e633d82b1002e15cc45f805f0ab6001c1a3805d88ba047a028c0170ae60ac445f805f0ab6350c0cf81971596001c33d804500ba014403c80830036022a03cc8f101461352028c017000e19ec19f816b002e2b2c022805d1a860e342e2808303fa081c2b982b1117e017c2ad8f831b76001c1918321010a04940db841f00f21b3402840838106188a03cc67b0532135404782d705b2067c06c809100f215ca048c55d0c39023e339867106fa15ca045c6230a2615d2028c10f00a101fe196890880f31a441f0407784fa1ada002c5c9000a04f430e8cca80e7239c49688e080df0ccc195893680d7225c496889280d3001c816834680c3135426e869123dd005e6a1819f05620b6400b80e9017e001c5b1405d8b8e451200bcd43032e067c29280070562005a028c3eb0c42221a00bc01702262d8a025c00722020d1a022c007068d00ee2288f64806f0a5c7cc806f014900ae1ab81f905ed009e1e08f0c8047316c6668b1d19a61244467401b9c5e013401582dc800f350c0038d1900660d72003c023000e006c0138e0b02d20abc78a867b07ca032c12980450ae610b419280850ab6145432e9108804f001c00d880d004e00dc15c828c806f006c0118699067a012a013c01b00a20abc0118007030619ec78a803703323d8440680d9007608cc4ce855b0b96420c01340378036014415780230d32001c0c1867b1df6203406c8f1500ba198476690d10cde0bf425284ab1b0a2b3c01b80611952205c5f38cc9004e077c05a85f70005) (ReplayFast.packedGroup 6 0x24008833d005a08e2006c985061628ea004c3d7001a1a8c456808d00120cc44174009804e00c4004869d00421b5c3f28289117217b420781c1116e08340148684804f002434e80210b920a2410b820f06ae00a412c833d19bd00260028509115a004401880050042003400486d70fca1fd43c584c1008222e4308882f10be404c49983db081e115c30188b5076e22dc27d8026806300444594021802200c4002850910be00443f987c10d661d4c00684c10012008414b818f211a385c1bf865b05a603447be8357066a0fa470e4021804219fc91183350e250086008800514b500360048679008a00342d7849f0b7200dc010400d808a073c00883412086200c3fd86d919ce00e4198832f106e0164044808b128e08fc006894481170d04198832f039e24fc82188050f6e1fec67388030db219fc285853103ba01ec09a82691b61022682188050f6e200c36c8005050a050c47e40598022011401c8331106e410c40287b700b100e682187fb19ce200c36c8045000a073c1a08091011200e4537822f047e003444040898122410c40186d90ffa0114002808b051242d40444091802200c4022808b800a1422022d15b0b66022c220849f000a0274022806d8bea01b2045c49f0882051c00280878bea01b452e4071831e26c2036c5c3081101666c38f868013016404680110d3a0024198883f107a20c4077883280131a74008800908822b3c8ad4059a44a0022018c091036900860028098801300840048011000a0c142948591080e082a010c009000a0274004800500220084284828903b619fc35287fd100642d43de86d91102022c43b4009801200c42d7849f0bea3dfc30a80458d3a0c1444c4031801201b40048011060a16448ad4009852e00242d7849f0bea02947bf8615006216bc00280eb0aea083c2d98ec319be272403880b1158d00260028011008a14247b180090369011600280218022076c8ad401180223c54051802100b2110433f80a70622212c412885506621fd440886d70f3e1efc2d59181010e21341c180d50089016652988830a122164421887710521acc13d818b00b61d041224021802202840088f15014e1424010805909de028c22080ab22b502b646f814510d902ae26084410d3a20bc456885f004e016c0c7866b0cde19cc60c8a67146d029e0088f1510e900860088f150882142401040a380223c5402b92250021008643a881110be1efc010908c81430cf47a5409d8b7214a204cc97f0509025e003804e802300440a3408d800a21d2036c305066220aa018c289235a084412d4025860a222a008c011004a16bc24f80310aaa185404b808c80630044012869d01ae004401285af093e17d45688efd1efd004614881b500aa3d64014803102c20b74036804f0022078204bc2970b86193c21681f6804b009402780970c060094284870b0959025e012804f2446025c002850909820cd421680990d7207dc811854281330a5c21681f70c99025e00280938a12456a013c48108ee053c23f40138ab6009a007c5b3059d003629a800f0026003433881131edd00360068225078902460048f58810f19e4043408f923618544c240898f7a220482585510fa20224530408b94da022c2078a7481172a340b78a7a8113181c10e40878bf23e7a03cc5f513ed01c6535838314ed016675480a700b201c203bc60312ad01ce8b18fa2802f288c188801680df4604440406b8a8603e43264067856e0cf4495805d0cd2413a02ec2b7067a183c863808280b313bc2a3854b099a2542024d01d0356115c266804909d6039a02bca5310e90146198832f11ed013e8a5915112f9012e326854b008f058477e403f807e0cc419788fe807f270c1998912807300e4488403b80762404197891680770ccc19889c680730ccc19889c0804b001c00f402385860b2200fc01f062632fa00fc0050a4d007622a876c8017002c16b81990a49005e42884c7109d001600b801d000a0abc33d81c10bb6488200ec00504d6005a002c67b000a0074816801f0ae60ac402e88bf0045007e0378017003e001400e869100a1007e00286ad003b001400e8017055e203478a80d900d5007600b8079004a007c00e4025800a1a4c043401f800a005c6c284d301110076002869309aa022c00f8a82803713c476d4005800a19ec15880171ec23c540cb819f003608cc00e82650aba015a00ec0171e2a065c158880d1ec2011c00b8f15033e065c33d82b1003608cc40681871ec2001400e804f00ee106c0fc81fd064e0c8c6b1833500e6137c327401b800a19ec00d84c3002e3d8478a8197101a0ac40238017003600141b48f611e2a20340278007003a012c0cf82b108360c8c19a823b0e26236a00dc0171ec2001433d839d002e3c547b0801b003a061c299833500e5006e00b801d1ec23c540cf8187101a0ac40028007009e012c068841b064e0c8c10c8335040600ec67a801b00b1001633d803f0562350c7c18573117e065c0cf80d9000a005c035902d0975008e2ad805e800b00fc6a1819f032e0ac445f85731596007433d8017004608cc2ad80250009008e00e82b1117e350c01f8f8301a2061c56580070cf600e40338d5d00be04ac01183850b6a0ee201cc03f1596350c00e82b1117e3e0c0688187000e008c2fa848709ae2c6428c8117057e0e3466340238046)))) (q (q (ReplayFast.packedGroup 6 0x9600188488027000c0098841031a2162004d0830b96000e0028009004a000c90592250735000e002802d16be009401680050b4a00940168003006202cc002804510e60d0c1a6887f0b6236647f74031804a02cc15b869306520b2c03f88a4800700f40168025000a17e415b8f551ede08a419a80b30006010c039858b0062011c2d8916d030e208449a90b4808f08a42fc80050006010c496858a8087156c088855d032a019403e403d805a00940028396805b00940028009007a00b40508042805b0024012803d005a00140178a4f0087439c19e8f6b1286247a01ec0a1004a00bc002800921ce0adc19e8959186604340218a8f1536247c4e78a95007a044430482ff035e1b0447787e31e99010e4ac810d00120cbc1658a27145a28a488c86090d821eea00dc6770035009601f802f004900fe00488ba805b40b419e8f4b00b90096016920b016622d445c85b10d0e1824012889a807b2a6c2d88a948057113c26540278a0e04c2012c7f302a6386a010c507096638da00bc6890a0e310c620400f869238da004c059000e21d40078059002e13040b48009007e142435084410fea20443cf8021104e218c228802508da0b142b087d8804311040c78751004a119c457400980b2003c01f8441002e00842608169034a002403584ef0cf2142400991bd1db601ba010c059001e00fc00b84c102d201242778679056e0cf4033808306ae3b6c0fc8008802f003c02c803f0882456c0c285088027063c7a8400f80b2001c0078435002621f40078013088221e482184510a0200f2009c00f007e11040258863004e456a007c8750042004c01f850910be0c4426086790882063c3a880251c2e0dfc068800f0a9a120c7be866b0ce610cc01588d70382005a015c4c7097a07044274021802600fc22080928027004c01f885e8027004c43a84c108820cbc0c7875104da0092009c059007e004c33c82b7067a183c4ac805f02220bfc8018697012a155418e4013807e1104010802b10ce140440c844b066a1094009805e8057008402c803f0882410c40287b700560cf402f8013084a364c52d402b8882410c3fd87a10ffa1ef433f869d031e011c0288faf07d219ac3378673103228dc19a81c100862342010c059007e110401090430ffa200c40287bd0db21edc01589c713823e1c280910f02a23d8c4e6402b822a01641a0803f0882219c430814318660f7c056402189ee016433c803f088230cc15b83df067a256402f811120860bfc3fe87bd22b6008434c8457122a0d8c2a680e10f0e1592010c05908820fa428c89d706ae0d640158201024e008411e8c2680d72164188884080c70b2c1669044807b0adc01e40599136437c002848a80931a640d5901d01ce0aec08082fd0382012202bc7bd0192047484640518f7a032420a908c80970cbc03840478f7a032484680d106fe427c84b40458492220201fc03f000e00fc002848b113500fe02b80a121bd008628c8021190d00ee34b82af0cf6167c2f480c324420bec2c685930b0e28e201cc699055e0b5c2f48d9b05f900de19e83a2805b00145af4027859a009a009c5f707ee004c2fb838907822afa013c67f2086362436d87fd059619647d44025902213fc70b40218be244642bf401f85ea0a046ef876e802700b43fc400d8042007c0108013093e16cc2dc869d02820c3c0698229001a004c2d780210b721a740a0849f0b660c3c30a848501a6086405b83dd061200da010c007004a004c27080130b7a16cc0108305028e127c043897c8043004c2dc849f068216cc2de80210d462abc518837513a5004e009801f02ee004e0098025808a0032009c097000a009c012800d0026009c0a384f1098217ec14b843b027205cc902806b013e14540424027828e410c4018013000a19fc0068039060a2204276915b030e009c2844039801a17ec01c913d066a365430183cd086e4852009c005008e004c012c69d0819004e023800d0bee001482187fd0ff61ea4673801322b600ec01f8451004a19c43c240138bee0a2411490b500263f440ce808516360efc19a89890bdd011e006814709e217dc14b843b0c9a012c301804709820d6c6ca404591d2051a01cc0050cfe410c6c487fd00a2242c53889ba806f00341e789d3124628c4559818f19ea19fc0aa85010e263534297833903fd00c605b86030c1225842c5402d84562c6a013c5ff052206d43ea80630c0610dc2884025944a01dc81d400d8a3a001c00640119f5e07543dd400d80220034012401190ee003619d800d0b6600441828a9d0012051c182849f0b5e01540d2806d15690046521800d0b7a16cc24f80090d3a004404391b0802316bc4c5808f034900360bb80270012061c006887506620c148de8ab6801b009c0048187001a0cc418289b11a82385c40884c106fe0e0c32d8d6705a603440088aaf1efa3362008c24b155d0036013802d006200e41de80370022003201bc02d006200dc01cc5090012061c7d787bb19ce051c89e833503ca296a018c0390062013a01cc009030e385c2a78a5c806f2974018c06d028d00b60168333001226fc027842d05124534110402d8012061c6a0838314ae01e40a34021804223b2013c72310510086490892500da249a008c075028d00260048f150021002686e80091135004600482c300121a740028b448013) (ReplayFast.packedGroup 5 0x19ac35884c118ae222445a82a9005e03dc4598507221e22b427a838b0b62015c42f402f915e113c121402b805a008c355869111621ac42608c57117222d4004916d11660cd47b580f7105e00ac457402d8046009600388748047000c010c01307e5005e304868b19ce1f1400b916c8033182434587d90df2207c170916c802f0b84034401580060c02009c00300260014060898c802700141838003000a03044cb4011957626bc1818a62801f000c011400d80060032005cddd077647dc10b4009916222e460988b4800700fc34980090d5635e4269902d0cee000c00585c1001e00940088013006217f431d8f58802740b400186931af2134c35585c1001e130433b802f077202dc009401180061a4c004902d1af2134c355800b0b82003c00b8024801f0abc00a880d005a066478a400b8d26002435585af1af2134c26080030b960094007800b101a03440088f1513ba061c45790190f3a1f0480d88b6801700248168025001e00643498d790d5616bc2608677005e00844ee8283001622dc456850f046d00861da8012803300243498d7909a6005e0178018801f1a4c6bc800309a640b400b82af001d005e34986ab0b5e35e426984c10cee005c01780470316006467882831159006643c830d113d005e00181a50d2635e426980eb005e011c0e9829f007a062c13d8c2b149a0c3426440138fea1e7c1ea901880231a4c6bc84d300761aaa007c0130a3d002e52c830d15dd0026001800f001601144068f150332001c0d08187055e1a4c33b83930136002484185c10b5e00e406c8363116a22dc44d860d237a0d0c0084009801e011400583930d2600243558f1503320684406809b000600ec05d81928017003c0018017055e2034005801900420abc34990830d5a17040164021802e060c0078677055e002c40680190006125c34985cb057a00b200bc0210006010c018869322f2000c356801712fa0ca44cb40218d261ab401b4015855e004c00a82db0102366c7b64013855e3c5440680df01b23b347b6400f91660114001800f0d2635e426a82af0a3e0abc34986771e2a203425880df06963b340bd84a505f9003e0178013008a00cc01286931af2420c2e085af03061ab444d8a910dae20743d984c1004209e4020800f0c15010615786d70f461d9c2608351066a0bec70b80f30ca619642a783e909262342010c02110c900ce009802f004a226c45c827f0b76217c19589a100663e343f988b70c060d9c020404790ba0c3442c4045805e00c40124017932e005c427404390a2228c186887c807b20b4186882880630ff444d4013830e3c540094015802a00b60e390db1ed9)) (q (ReplayFast.packedGroup 4 0x1402d80f701d6005c0004023804621240c38303004a1aac48c8874804b003400780071109008e02d83cf004204cc13b884903e607c40ec8023004a00a48fb8bba804b30640e88bae804709046df8c1c801b0034010c0030042008c0af921100110046001804f0021008e01184390011008e0128023001f003c5af402382b24424260851509b219e401140258cee1ac426080238772002200fcd7323de27ec2e385770cd60184026881b00a5003e002800e802f0f5445740098012005c00ec003058e22ea00bc0090046001c001814714c500260118025005616bc00188b9001222c47c486ad098200648808889115e22d400b87bb0f2e018c40540098012440400cc00311120c0c42440099172008c01585af005a0aa4004801d116a22cc26988af0a9e113c00c401d805a22d41a085af0a9e1a3418182a90a0e304c3048017004e0064508881f0f761f8c227842908561f1c14391190c6601a40c781910366007a004c02f117200ac01682a9091216bc45a86090012207441087bd0db2153c0138287223201ec00c839903120644227801c805f35e433588b9005600b42d7802f116a22cc078837f002e1eec143402f915e22e4015802d055216bc22788b50a9e0062016c003111100ae00188b9005a00ac40e88230f6e1aac34888b10cfa) (q (ReplayFast.packedGroup 3 0x21d400780190b8e002a001c0150682004a000c0010006001c00c88748007000400d88488003001443a800f0006002400a8d7323de27ec44485c7113622d43358691055200340008055052e154430688b109aa217c00881c3065e063c2b4881e801f003c00e808c8037000c06040118d72129a007c00f000e0042006c0011165002e355866918ae000400182970aee02940de80a9003e1112000c003111200844178001115a002c278838b0019005e3138008801b002c355868f0042006c01a80088003002c00084d10d6203dc260800900aa22c444d88af065a3f3a000c85f0002002e00688ba800300841e780230016) (ReplayFast.packedGroup 0 0xb88b9000222dc001889b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33801 : (runProg 6 (evenMask 217) (s33801,get4 s33801 0) p33801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h79 h87 h93 h94 h100 h109 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4001 u12 12) u36 36) u76 76) u100 100)
  have u67 := (R (R (R (R Z4002 u12 12) u36 36) u76 76) u100 100)
  have u5 := (R (R (R (R Z4003 u12 12) u36 36) u76 76) u100 100)
  have u69 := (R (R (R (R Z4004 u12 12) u36 36) u76 76) u100 100)
  have u45 := (R (R (R (R (R Z4841 u12 12) u36 36) u76 76) u100 100) u109 109)
  have u50 := (R (R (R (R (R Z4843 u12 12) u36 36) u76 76) u100 100) u114 114)
  have u63 := (R (R (R (R (R Z4848 u12 12) u36 36) u76 76) u100 100) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33801 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1003,(R (R Z5254 u36 36) u100 100),Z1003,Z1003⟩,⟨(R u7 Z1987 7),Z6893,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2821 u114 114)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4795 u12 12) u76 76),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1203,Z5385,Z1203,Z1203⟩,⟨Z2185,Z7554,Z2185,Z2185⟩,(R u57 Z3020 57)⟩,⟨⟨Z535,Z4930,Z535,Z535⟩,⟨(R u28 Z1395 28),Z5604,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u63 (R u45 Z2404 45) 63),Z3425⟩,⟨⟨(R u65 Z853 65),Z5078,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u50 Z1720 50),Z5797,(R u50 Z1720 50),(R u50 Z1720 50)⟩,Z2635,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u5 5),Z5293,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u71 Z2023 71),Z7012,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2875 u87 87) u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z4829 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1231 u87 87),Z5433,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2223,Z7621,Z2223,Z2223⟩,(R u28 Z3081 28)⟩,⟨⟨(R Z676 u46 46),Z4953,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5647,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2454,Z3489⟩,⟨⟨Z907,Z5125,Z907,Z907⟩,⟨(R (R Z1790 u3 3) u36 36),Z6030,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,Z2659,Z3716⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4751 u12 12) u76 76),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R Z1100 u54 54),Z5325,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2076,Z7163,Z2076,Z2076⟩,Z2916⟩,⟨⟨(R u65 Z421 65),(R (R Z4857 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5457,Z1288,Z1288⟩,⟨Z2242,Z7794,Z2242,Z2242⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z713 7),(R (R Z5000 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R (R Z5677 u36 36) u100 100),Z1606,Z1606⟩,Z2498,Z3534⟩,⟨⟨Z952,Z5197,Z952,Z952⟩,⟨Z1903,Z6810,Z1903,Z1903⟩,Z2697,Z3780⟩⟩,⟨⟨⟨Z288,(R (R Z4773 u12 12) u76 76),Z288,Z288⟩,⟨(R Z1128 u94 94),(R (R Z5360 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2131 u109 109),Z7393,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z2949 121)⟩,⟨⟨Z484,(R (R Z4896 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 Z1346 28),Z5499,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u45 Z2310 45),Z3353⟩,⟨⟨Z804,Z5051,Z804,Z804⟩,⟨(R u1 Z1663 1),Z5734,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u50 Z2570 50),Z3610⟩,⟨⟨(R u28 Z979 28),Z5219,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1952,Z6872,Z1952,Z1952⟩,Z2755,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1012,Z5261,Z1012,Z1012⟩,⟨(R u7 Z1995 7),Z6897,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4801 u12 12) u36 36) u76 76) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1219,Z5398,Z1219,Z1219⟩,⟨Z2189,Z7565,Z2189,Z2189⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z4935,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1401 28),Z5612,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2408,Z3443⟩,⟨⟨(R u50 Z873 50),Z5085,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1743,Z5807,Z1743,Z1743⟩,Z2644,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4735 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1058 93),Z5305,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2044,Z7078,Z2044,Z2044⟩,Z2884⟩,⟨⟨(R u71 Z367 71),(R (R Z4835 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),Z5439,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,Z7628,Z2228,Z2228⟩,(R Z3118 u128 128)⟩,⟨⟨Z683,(R (R Z4979 u36 36) u100 100),Z683,Z683⟩,⟨(R u62 Z1513 62),(R (R Z5656 u36 36) u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2472,Z3501⟩,⟨⟨(R Z914 u114 114),(R (R Z5133 u36 36) u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1805,Z6723,Z1805,Z1805⟩,Z2663,Z3735⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R (R Z4756 u12 12) u36 36) u76 76) u100 100),(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨Z1105,Z5343,Z1105,Z1105⟩,⟨(R Z2081 u100 100),Z7207,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z4864 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1294,Z5466,Z1294,Z1294⟩,⟨Z2254,Z7813,Z2254,Z2254⟩,Z3317⟩,⟨⟨(R u7 Z720 7),Z5010,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1612 28),(R (R Z5691 u36 36) u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R Z2505 u128 128),Z3548⟩,⟨⟨(R Z967 u67 67),Z5203,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1921 u69 69) u109 109),Z6814,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,(R (R Z2713 u100 100) u114 114),Z3789⟩⟩,⟨⟨⟨Z293,(R (R Z4779 u12 12) u76 76),Z293,Z293⟩,⟨(R u7 Z1139 7),Z5366,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7457,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z488 u76 76),Z4904,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1378,Z5506,Z1378,Z1378⟩,(R (R (R u45 Z2319 45) u46 46) u61 61),Z3375⟩,⟨⟨(R Z808 u79 79),Z5058,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u1 Z1675 1),Z5754,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R (R u50 Z2585 50) u54 54) u58 58),Z3619⟩,⟨⟨Z983,Z5237,Z983,Z983⟩,⟨Z1962,Z6880,Z1962,Z1962⟩,Z2764,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,Z5270,Z1019,Z1019⟩,⟨(R u71 Z2010 71),Z6914,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 Z2840 63)⟩,⟨⟨(R u7 Z339 7),(R (R Z4806 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,Z5408,Z1223,Z1223⟩,⟨Z2207,Z7584,Z2207,Z2207⟩,(R u121 Z3047 121)⟩,⟨⟨(R u93 Z631 93),Z4941,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u28 Z1409 28),Z5618,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u63 (R u45 Z2415 45) 63),Z3451⟩,⟨⟨(R u50 Z884 50),Z5092,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5812,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2648,Z3691⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4740 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5315 u36 36) u100 100),Z1077,Z1077⟩,⟨Z2054,Z7090,Z2054,Z2054⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z386,(R (R (R (R Z4840 u12 12) u36 36) u76 76) u100 100),Z386,Z386⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5445 u36 36) u100 100),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2234,Z7682,Z2234,Z2234⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z696,Z4986,Z696,Z696⟩,⟨(R u62 Z1519 62),(R (R Z5665 u36 36) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2480 u46 46) u64 64),Z3517⟩,⟨⟨Z926,Z5148,Z926,Z926⟩,⟨(R (R Z1815 u67 67) u100 100),Z6751,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u50 Z2667 50),Z3756⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R Z4761 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨Z1114,Z5349,Z1114,Z1114⟩,⟨(R u57 (R u45 Z2089 45) 57),Z7225,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R Z2930 u128 128)⟩,⟨⟨Z440,(R (R Z4871 u12 12) u76 76),Z440,Z440⟩,⟨Z1305,Z5471,Z1305,Z1305⟩,⟨Z2274,Z7845,Z2274,Z2274⟩,Z3322⟩,⟨⟨Z758,Z5019,Z758,Z758⟩,⟨(R Z1630 u64 64),(R (R Z5702 u36 36) u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u57 (R u50 Z2512 50) 57),Z3566⟩,⟨⟨Z971,Z5209,Z971,Z971⟩,⟨Z1925,Z6827,Z1925,Z1925⟩,(R (R Z2718 u100 100) u114 114),Z3803⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4784 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1146 7),Z5371,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z7498,Z2164,Z2164⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z492 u76 76),Z4917,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1385,(R (R Z5591 u36 36) u100 100),Z1385,Z1385⟩,(R u126 Z2388 126),Z3385⟩,⟨⟨(R u1 Z817 1),Z5064,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5770,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2619,Z3642⟩,⟨⟨(R u28 Z987 28),Z5243,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1973,Z6884,Z1973,Z1973⟩,(R Z2770 u125 125),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z6957,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2857⟩,⟨⟨(R u7 Z343 7),(R (R Z4811 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1227,Z5413,Z1227,Z1227⟩,⟨Z2219,Z7609,Z2219,Z2219⟩,(R u121 Z3060 121)⟩,⟨⟨Z658,Z4947,Z658,Z658⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5633,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3471⟩,⟨⟨Z895,Z5117,Z895,Z895⟩,⟨Z1779,Z5848,Z1779,Z1779⟩,Z2655,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4746 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1084,Z5320,Z1084,Z1084⟩,⟨Z2064,Z7137,Z2064,Z2064⟩,Z2905⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4846 u12 12) u36 36) u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5451 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z7728,Z2238,Z2238⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z703 u94 94),(R (R Z4993 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u63 Z1563 63),(R (R Z5670 u36 36) u100 100),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2489,Z3525⟩,⟨⟨(R Z941 u3 3),Z5188,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u45 Z1879 45),Z6803,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u50 Z2677 50),Z3763⟩⟩,⟨⟨⟨Z265,(R (R Z4768 u12 12) u76 76),Z265,Z265⟩,⟨(R Z1123 u94 94),(R (R Z5354 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),Z7287,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2945 57)⟩,⟨⟨Z472,(R (R Z4885 u12 12) u76 76),Z472,Z472⟩,⟨(R (R Z1337 u92 92) u94 94),Z5479,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R Z2292 u76 76) u100 100),Z3335⟩,⟨⟨(R Z783 u12 12),Z5039,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5720,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R u121 Z2548 121),Z3585⟩,⟨⟨(R u28 Z975 28),Z5213,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6858,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z2741 u54 54) u61 61),Z3818⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4789 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,Z5378,Z1193,Z1193⟩,⟨Z2175,Z7543,Z2175,Z2175⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4924,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1389 u92 92),(R (R Z5596 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2394 126),Z3410⟩,⟨⟨(R u65 Z845 65),Z5071,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5781,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2630,Z3649⟩,⟨⟨Z997,(R (R Z5248 u36 36) u100 100),Z997,Z997⟩,⟨Z1977,Z6888,Z1977,Z1977⟩,(R u126 Z2807 126),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1006,(R (R Z5256 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u7 Z1990 7),Z6894,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2825⟩,⟨⟨(R u71 Z322 71),(R (R Z4796 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,Z5386,Z1205,Z1205⟩,⟨Z2186,Z7557,Z2186,Z2186⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z4932,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1396 28),Z5606,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u45 Z2405 45),Z3427⟩,⟨⟨(R u65 Z854 65),Z5081,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u50 Z1729 50),Z5798,(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z2640,Z3671⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1047 u5 5) u29 29),Z5294,(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,⟨Z2024,Z7031,Z2024,Z2024⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨(R u71 Z364 71),(R (R Z4831 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u87 87),Z5434,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2224,Z7624,Z2224,Z2224⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z677 u46 46),(R (R Z4954 u36 36) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5648,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2459,Z3491⟩,⟨⟨Z911,(R (R Z5127 u36 36) u100 100),Z911,Z911⟩,⟨(R Z1791 u3 3),Z6706,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2660,Z3718⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z4752 u12 12) u76 76),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R Z1101 u54 54),(R (R Z5340 u36 36) u100 100),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2077 u100 100),Z7167,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2917⟩,⟨⟨(R u65 Z422 65),(R (R Z4859 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1289 28),Z5460,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2243,Z7795,Z2243,Z2243⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z714 7),Z5007,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1607 28),(R (R Z5678 u36 36) u100 100),(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R Z2501 u128 128),Z3545⟩,⟨⟨Z958,Z5198,Z958,Z958⟩,⟨Z1909,Z6811,Z1909,Z1909⟩,Z2699,Z3782⟩⟩,⟨⟨⟨Z289,(R (R Z4774 u12 12) u76 76),Z289,Z289⟩,⟨(R u7 Z1132 7),(R (R Z5361 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z7414,Z2136,Z2136⟩,(R u121 Z2951 121)⟩,⟨⟨Z485,(R (R Z4898 u12 12) u76 76),Z485,Z485⟩,⟨(R u28 Z1347 28),Z5501,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u45 Z2313 45),Z3355⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5052,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u1 Z1666 1),Z5736,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u50 Z2576 50),Z3611⟩,⟨⟨Z980,Z5220,Z980,Z980⟩,⟨Z1955,Z6874,Z1955,Z1955⟩,Z2757,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1015,Z5263,Z1015,Z1015⟩,⟨(R u7 Z1996 7),Z6898,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z2833 63)⟩,⟨⟨(R u7 Z336 7),(R (R Z4802 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1220,Z5399,Z1220,Z1220⟩,⟨Z2194,Z7575,Z2194,Z2194⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4937,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1403 28),Z5613,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u63 Z2409 63),Z3445⟩,⟨⟨(R u50 Z877 50),Z5086,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1756,Z5808,Z1756,Z1756⟩,Z2645,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4736 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1067 93),Z5308,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2050,Z7084,Z2050,Z2050⟩,Z2885⟩,⟨⟨(R u71 Z368 71),(R (R Z4836 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),Z5440,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,Z7630,Z2230,Z2230⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z685,Z4981,Z685,Z685⟩,⟨(R u62 Z1515 62),(R (R Z5658 u36 36) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2475 u46 46) u64 64),Z3503⟩,⟨⟨(R Z915 u114 114),(R (R Z5134 u36 36) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1808,Z6725,Z1808,Z1808⟩,Z2664,Z3737⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z4757 u12 12) u76 76),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨Z1106,Z5345,Z1106,Z1106⟩,⟨(R Z2082 u100 100),Z7211,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z4865 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1299 28),Z5468,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2267 u12 12) u36 36),Z7817,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3318⟩,⟨⟨(R u7 Z722 7),Z5014,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R (R Z5698 u36 36) u100 100),Z1614,Z1614⟩,(R Z2506 u128 128),Z3550⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5204,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R (R Z1922 u69 69) u109 109),Z6815,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R (R Z2715 u100 100) u114 114),Z3795⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4780 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1141 7),Z5368,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7484,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z489 u76 76),Z4905,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1379,(R (R Z5587 u36 36) u100 100),Z1379,Z1379⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3378⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5060,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1689 65),Z5757,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R u50 Z2586 50) u54 54) u58 58),Z3620⟩,⟨⟨(R u28 Z984 28),Z5238,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1966,Z6881,Z1966,Z1966⟩,(R Z2766 u125 125),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1020 u92 92),Z5272,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2012 71),Z6951,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2848⟩,⟨⟨(R u7 Z340 7),(R (R Z4808 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,Z5409,Z1224,Z1224⟩,⟨Z2212,Z7586,Z2212,Z2212⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z4942,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u28 Z1412 28),Z5620,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u63 (R u45 Z2417 45) 63),Z3452⟩,⟨⟨Z885,Z5095,Z885,Z885⟩,⟨(R Z1763 u114 114),Z5814,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2649,Z3694⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4741 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1078,Z5316,Z1078,Z1078⟩,⟨(R Z2055 u36 36),Z7092,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z387,(R (R (R (R Z4842 u12 12) u36 36) u76 76) u100 100),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5447 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z7701,Z2235,Z2235⟩,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z699 u94 94),Z4987,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1520 62),(R (R Z5667 u36 36) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2481,Z3519⟩,⟨⟨Z935,Z5153,Z935,Z935⟩,⟨(R (R Z1816 u67 67) u100 100),Z6762,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u50 Z2668 50),Z3759⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),(R (R Z4764 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨Z1115,Z5350,Z1115,Z1115⟩,⟨(R u57 (R u45 Z2095 45) 57),Z7239,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u57 Z2939 57)⟩,⟨⟨Z450,(R (R Z4872 u12 12) u76 76),Z450,Z450⟩,⟨(R Z1313 u58 58),Z5474,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2280,Z7849,Z2280,Z2280⟩,Z3326⟩,⟨⟨Z768,Z5027,Z768,Z768⟩,⟨Z1640,(R (R Z5703 u36 36) u100 100),Z1640,Z1640⟩,(R u57 Z2518 57),Z3570⟩,⟨⟨(R u28 Z972 28),(R (R Z5210 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1928,Z6835,Z1928,Z1928⟩,Z2719,Z3805⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4786 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1148 7),Z5373,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,Z7504,Z2166,Z2166⟩,(R u121 Z2963 121)⟩,⟨⟨Z493,Z4919,Z493,Z493⟩,⟨Z1386,(R (R Z5593 u36 36) u100 100),Z1386,Z1386⟩,(R u126 Z2390 126),Z3386⟩,⟨⟨(R u1 Z823 1),Z5066,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5771,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2620,Z3644⟩,⟨⟨(R u28 Z988 28),Z5244,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1974,Z6885,Z1974,Z1974⟩,(R Z2771 u125 125),Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3881,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1027,Z5278,Z1027,Z1027⟩,⟨(R u71 Z2019 71),Z6968,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2863⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4826 u12 12) u36 36) u76 76) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,Z5415,Z1228,Z1228⟩,⟨Z2220,Z7615,Z2220,Z2220⟩,(R Z3069 u127 127)⟩,⟨⟨Z660,Z4948,Z660,Z660⟩,⟨(R u93 Z1484 93),Z5634,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3472⟩,⟨⟨Z901,Z5118,Z901,Z901⟩,⟨(R (R Z1787 u3 3) u36 36),Z5864,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2656,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4747 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1087,Z5322,Z1087,Z1087⟩,⟨Z2070,Z7149,Z2070,Z2070⟩,Z2908⟩,⟨⟨Z410,(R (R (R (R Z4847 u12 12) u36 36) u76 76) u100 100),Z410,Z410⟩,⟨(R u121 Z1277 121),(R (R Z5452 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z7729,Z2239,Z2239⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z704 u94 94),(R (R Z4995 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1574 u29 29),(R (R Z5673 u36 36) u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2491,Z3527⟩,⟨⟨(R Z942 u3 3),Z5193,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1894 u5 5),Z6804,(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u50 Z2679 50),Z3775⟩⟩,⟨⟨⟨Z267,(R (R Z4769 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1124 u94 94),(R (R Z5356 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z7288,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2946 57)⟩,⟨⟨Z473,(R (R Z4887 u12 12) u76 76),Z473,Z473⟩,⟨(R Z1339 u94 94),Z5490,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2293 u76 76) u100 100),Z3337⟩,⟨⟨Z798,Z5040,Z798,Z798⟩,⟨(R (R Z1656 u94 94) u128 128),Z5721,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2550 121),Z3586⟩,⟨⟨Z976,Z5215,Z976,Z976⟩,⟨(R (R Z1948 u46 46) u54 54),Z6866,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2743 u54 54) u61 61),Z3821⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4790 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1195,Z5379,Z1195,Z1195⟩,⟨Z2177,Z7545,Z2177,Z2177⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4925 u36 36) u100 100),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1390 u92 92),Z5598,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2396 u109 109),Z3415⟩,⟨⟨(R u65 Z847 65),Z5075,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5783,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2632,Z3651⟩,⟨⟨Z999,(R (R Z5249 u36 36) u100 100),Z999,Z999⟩,⟨(R u7 Z1981 7),Z6889,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2812 126),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1008,Z5258,Z1008,Z1008⟩,⟨(R u7 Z1992 7),Z6895,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2826⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R Z4797 u12 12) u76 76),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨Z1207,Z5387,Z1207,Z1207⟩,⟨Z2187,Z7558,Z2187,Z2187⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z4933,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1398 28),Z5608,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2406,Z3428⟩,⟨⟨(R u65 Z856 65),Z5083,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u50 Z1732 50),Z5799,(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z2642,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4733 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1049 u5 5) u29 29),Z5295,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨Z2030,Z7032,Z2030,Z2030⟩,(R (R Z2877 u87 87) u127 127)⟩,⟨⟨(R u71 Z365 71),(R (R Z4833 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1233 u87 87),Z5436,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2225,Z7625,Z2225,Z2225⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z679,Z4961,Z679,Z679⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5650,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2461,Z3498⟩,⟨⟨(R Z912 u114 114),(R (R Z5128 u36 36) u100 100),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1802,Z6713,Z1802,Z1802⟩,Z2661,Z3729⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z4753 u12 12) u76 76),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R Z1102 u54 54),Z5341,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2078 u100 100),Z7171,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2920⟩,⟨⟨(R u65 Z424 65),(R (R Z4861 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1290 28),Z5462,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2245,Z7808,Z2245,Z2245⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z716 7),Z5008,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1609,(R (R Z5688 u36 36) u100 100),Z1609,Z1609⟩,(R Z2503 u128 128),Z3546⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5199,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6812,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,Z2701,Z3784⟩⟩,⟨⟨⟨Z290,(R (R Z4775 u12 12) u76 76),Z290,Z290⟩,⟨(R u7 Z1135 7),Z5363,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z7421,Z2145,Z2145⟩,(R u121 Z2952 121)⟩,⟨⟨Z486,(R (R Z4899 u12 12) u76 76),Z486,Z486⟩,⟨(R u28 Z1349 28),Z5503,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R (R u45 Z2316 45) u46 46) u61 61),Z3357⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5054,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u1 Z1672 1),Z5745,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u50 Z2581 50) u54 54) u58 58),Z3613⟩,⟨⟨(R u28 Z981 28),(R (R Z5235 u36 36) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1959,Z6878,Z1959,Z1959⟩,Z2758,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3874,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1017 u92 92),Z5264,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1997 7),Z6899,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u7 Z337 7),(R (R Z4803 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1221,Z5400,Z1221,Z1221⟩,⟨Z2198,Z7576,Z2198,Z2198⟩,(R u57 Z3034 57)⟩,⟨⟨Z599,Z4939,Z599,Z599⟩,⟨(R u28 Z1405 28),Z5614,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R u63 Z2411 63),Z3447⟩,⟨⟨(R u50 Z879 50),(R (R Z5090 u36 36) u100 100),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5809,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2646,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4738 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5310,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R Z2052 u36 36),Z7087,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2888⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z4838 u12 12) u36 36) u76 76) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),(R (R Z5443 u36 36) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2232,Z7631,Z2232,Z2232⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z689,Z4982,Z689,Z689⟩,⟨(R u62 Z1516 62),(R (R Z5659 u36 36) u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2477 u46 46) u64 64),Z3505⟩,⟨⟨(R Z916 u114 114),(R (R Z5135 u36 36) u100 100),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1813 u67 67) u100 100),Z6726,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z2665,Z3738⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R Z4758 u12 12) u76 76),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨Z1108,Z5347,Z1108,Z1108⟩,⟨Z2083,Z7223,Z2083,Z2083⟩,(R Z2928 u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z4866 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1300 28),Z5469,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2269,Z7828,Z2269,Z2269⟩,Z3319⟩,⟨⟨(R u7 Z723 7),Z5017,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1617 28),(R (R Z5699 u36 36) u100 100),(R u28 Z1617 28),(R u28 Z1617 28)⟩,Z2507,Z3551⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5205,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1923 u69 69) u109 109),Z6816,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,(R (R Z2716 u100 100) u114 114),Z3799⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4781 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1143 7),Z5369,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7486,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z490 u76 76),Z4906,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1381,(R (R Z5588 u36 36) u100 100),Z1381,Z1381⟩,(R (R u45 Z2321 45) u61 61),Z3382⟩,⟨⟨Z811,Z5062,Z811,Z811⟩,⟨(R u65 Z1692 65),Z5758,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613,Z3632⟩,⟨⟨(R u28 Z985 28),Z5240,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1971,Z6882,Z1971,Z1971⟩,(R Z2767 u125 125),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1021 u92 92),Z5273,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2013 71),Z6955,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2852⟩,⟨⟨(R u7 Z341 7),(R (R Z4809 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1225,Z5410,Z1225,Z1225⟩,⟨Z2216,Z7601,Z2216,Z2216⟩,(R u121 Z3058 121)⟩,⟨⟨Z652,Z4943,Z652,Z652⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5621,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,Z2432,Z3458⟩,⟨⟨Z891,Z5098,Z891,Z891⟩,⟨(R (R Z1764 u100 100) u114 114),Z5843,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2651,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4742 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1081,Z5317,Z1081,Z1081⟩,⟨Z2058,Z7110,Z2058,Z2058⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4844 u12 12) u36 36) u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R (R Z5449 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z7723,Z2236,Z2236⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z701 u94 94),Z4988,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1553,(R (R Z5668 u36 36) u100 100),Z1553,Z1553⟩,Z2485,Z3521⟩,⟨⟨(R Z938 u3 3),Z5161,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z1817 u67 67),Z6780,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u50 Z2670 50),Z3760⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4765 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1118,(R (R Z5352 u36 36) u100 100),Z1118,Z1118⟩,⟨(R u57 Z2099 57),Z7261,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2940 57)⟩,⟨⟨Z459,(R (R Z4873 u12 12) u76 76),Z459,Z459⟩,⟨Z1322,Z5477,Z1322,Z1322⟩,⟨(R (R Z2290 u76 76) u100 100),Z7851,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3328⟩,⟨⟨Z774,Z5037,Z774,Z774⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5705 u36 36) u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u121 Z2544 121),Z3581⟩,⟨⟨Z973,Z5211,Z973,Z973⟩,⟨Z1931,Z6837,Z1931,Z1931⟩,Z2735,Z3806⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R (R Z4787 u12 12) u36 36) u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z5375,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z7539,Z2171,Z2171⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z506,Z4921,Z506,Z506⟩,⟨Z1387,(R (R Z5594 u36 36) u100 100),Z1387,Z1387⟩,(R u126 Z2391 126),Z3388⟩,⟨⟨(R u65 Z840 65),Z5068,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5772,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2623,Z3645⟩,⟨⟨Z989,Z5245,Z989,Z989⟩,⟨Z1975,Z6886,Z1975,Z1975⟩,(R u126 Z2800 126),Z3840⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z1030,Z5281,Z1030,Z1030⟩,⟨(R u71 Z2021 71),Z6969,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2873 u87 87) u127 127)⟩,⟨⟨(R u71 Z361 71),(R (R Z4827 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1229 u87 87),(R (R Z5431 u36 36) u100 100),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2221,Z7616,Z2221,Z2221⟩,Z3071⟩,⟨⟨Z664,Z4949,Z664,Z664⟩,⟨(R u93 Z1485 93),Z5636,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2452 u79 79) u127 127),Z3473⟩,⟨⟨Z902,Z5120,Z902,Z902⟩,⟨(R (R Z1788 u3 3) u36 36),Z5866,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2657,Z3712⟩⟩,⟨⟨⟨Z87,(R (R Z4748 u12 12) u76 76),Z87,Z87⟩,⟨Z1093,Z5323,Z1093,Z1093⟩,⟨Z2071,Z7151,Z2071,Z2071⟩,Z2910⟩,⟨⟨(R u65 Z415 65),(R (R Z4850 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5454,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2240,Z7730,Z2240,Z2240⟩,(R u63 Z3228 63)⟩,⟨⟨(R u7 Z707 7),(R (R Z4998 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1580 93),(R (R Z5675 u36 36) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2493,Z3528⟩,⟨⟨(R Z943 u3 3),Z5195,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1898,Z6806,Z1898,Z1898⟩,(R u50 Z2681 50),Z3776⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4771 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1126 u94 94),(R (R Z5358 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z7316,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z476,(R (R Z4894 u12 12) u76 76),Z476,Z476⟩,⟨(R (R Z1340 u92 92) u94 94),Z5491,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R Z2294 u76 76) u100 100),Z3351⟩,⟨⟨Z799,Z5047,Z799,Z799⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5723,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u121 Z2551 121),Z3606⟩,⟨⟨Z977,Z5217,Z977,Z977⟩,⟨(R (R Z1949 u46 46) u54 54),Z6867,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2744 u54 54) u61 61),Z3823⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4792 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,Z5380,Z1197,Z1197⟩,⟨Z2180,Z7549,Z2180,Z2180⟩,Z3018⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4926,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1391 u92 92),Z5599,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2401,Z3422⟩,⟨⟨(R u65 Z849 65),(R (R Z5076 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5784,Z1706,Z1706⟩,Z2633,Z3661⟩,⟨⟨Z1000,(R (R Z5251 u36 36) u100 100),Z1000,Z1000⟩,⟨(R u7 Z1984 7),Z6890,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2813 126),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1009,Z5259,Z1009,Z1009⟩,⟨(R u7 Z1993 7),Z6896,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z2827 63)⟩,⟨⟨Z334,(R (R Z4800 u12 12) u76 76),Z334,Z334⟩,⟨Z1208,Z5388,Z1208,Z1208⟩,⟨Z2188,Z7564,Z2188,Z2188⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4934,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1399 28),Z5610,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u63 Z2407 63),Z3430⟩,⟨⟨Z864,Z5084,Z864,Z864⟩,⟨(R Z1734 u36 36),Z5800,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2643,Z3674⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4734 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1054 93),Z5296,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2038,Z7034,Z2038,Z2038⟩,Z2878⟩,⟨⟨(R u71 Z366 71),(R (R Z4834 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5438,Z1235,Z1235⟩,⟨Z2226,Z7627,Z2226,Z2226⟩,Z3105⟩,⟨⟨Z680,Z4963,Z680,Z680⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5654 u36 36) u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2463,Z3500⟩,⟨⟨(R Z913 u114 114),(R (R Z5129 u36 36) u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1803,Z6718,Z1803,Z1803⟩,Z2662,Z3733⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R (R Z4755 u12 12) u76 76),(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨Z1103,Z5342,Z1103,Z1103⟩,⟨(R Z2079 u100 100),Z7193,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2923⟩,⟨⟨(R u65 Z427 65),(R (R Z4863 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1291 28),Z5464,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2248,Z7812,Z2248,Z2248⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z719 7),Z5009,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1611 28),(R (R Z5689 u36 36) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R Z2504 u128 128),Z3547⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5201,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R Z1920 u69 69),Z6813,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2710,Z3787⟩⟩,⟨⟨⟨Z291,(R (R Z4777 u12 12) u76 76),Z291,Z291⟩,⟨(R u7 Z1137 7),Z5364,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z7440,Z2151,Z2151⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z487 u76 76),(R (R Z4901 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1358,Z5504,Z1358,Z1358⟩,(R (R (R u45 Z2318 45) u46 46) u61 61),Z3359⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5057,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u1 Z1674 1),Z5748,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R u50 Z2582 50) u54 54) u58 58),Z3615⟩,⟨⟨Z982,Z5236,Z982,Z982⟩,⟨Z1961,Z6879,Z1961,Z1961⟩,Z2761,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1018 u92 92),Z5266,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2007 71),Z6900,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 Z2839 63)⟩,⟨⟨(R u7 Z338 7),(R (R Z4804 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,Z5401,Z1222,Z1222⟩,⟨Z2200,Z7579,Z2200,Z2200⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R Z4940 u36 36) u100 100),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R u28 Z1407 28),Z5615,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u63 (R u45 Z2413 45) 63),Z3449⟩,⟨⟨(R u50 Z882 50),Z5091,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5811,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2647,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4739 u12 12) u36 36) u76 76) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5314,Z1076,Z1076⟩,⟨(R Z2053 u36 36),Z7088,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2897⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z4839 u12 12) u36 36) u76 76) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R (R Z5444 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,Z7632,Z2233,Z2233⟩,(R Z3121 u92 92)⟩,⟨⟨Z691,Z4984,Z691,Z691⟩,⟨(R u62 Z1518 62),(R (R Z5661 u36 36) u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2478 u46 46) u64 64),Z3506⟩,⟨⟨Z917,(R (R Z5136 u36 36) u100 100),Z917,Z917⟩,⟨(R (R Z1814 u67 67) u100 100),Z6729,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2666,Z3739⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z4759 u12 12) u76 76),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1109,Z5348,Z1109,Z1109⟩,⟨(R u57 Z2086 57),Z7224,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2929 u128 128)⟩,⟨⟨Z436,(R (R Z4869 u12 12) u76 76),Z436,Z436⟩,⟨(R u28 Z1302 28),Z5470,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2271,Z7844,Z2271,Z2271⟩,Z3320⟩,⟨⟨(R u7 Z725 7),Z5018,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1623 28),(R (R Z5700 u36 36) u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u57 (R u50 Z2509 50) 57),Z3564⟩,⟨⟨Z970,Z5206,Z970,Z970⟩,⟨Z1924,Z6817,Z1924,Z1924⟩,(R Z2717 u100 100),Z3801⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4782 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1145 7),Z5370,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7493,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z2961 121)⟩,⟨⟨Z491,Z4908,Z491,Z491⟩,⟨Z1384,(R (R Z5589 u36 36) u100 100),Z1384,Z1384⟩,(R u126 Z2386 126),Z3384⟩,⟨⟨(R u1 Z814 1),Z5063,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5759,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2616,Z3639⟩,⟨⟨Z986,Z5242,Z986,Z986⟩,⟨Z1972,Z6883,Z1972,Z1972⟩,(R Z2769 u125 125),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1022 u92 92),Z5274,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2016 71),Z6956,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2854⟩,⟨⟨(R u7 Z342 7),(R (R Z4810 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1226,Z5412,Z1226,Z1226⟩,⟨Z2217,Z7602,Z2217,Z2217⟩,(R u121 Z3059 121)⟩,⟨⟨Z657,Z4945,Z657,Z657⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5623,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,(R (R Z2449 u79 79) u109 109),Z3469⟩,⟨⟨Z892,(R (R Z5115 u36 36) u100 100),Z892,Z892⟩,⟨Z1765,Z5845,Z1765,Z1765⟩,Z2652,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4744 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5318,Z1082,Z1082⟩,⟨Z2059,Z7120,Z2059,Z2059⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4845 u12 12) u36 36) u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5450 u36 36) u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2237,Z7727,Z2237,Z2237⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z702 u94 94),Z4989,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 Z1560 63),(R (R Z5669 u36 36) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2487,Z3524⟩,⟨⟨(R Z940 u3 3),Z5176,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1871,Z6791,Z1871,Z1871⟩,Z2671,Z3762⟩⟩,⟨⟨⟨Z247,(R (R Z4766 u12 12) u76 76),Z247,Z247⟩,⟨Z1121,(R (R Z5353 u36 36) u100 100),Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z7262,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z461 u12 12),(R (R Z4884 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5478,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2291 u76 76),Z3331⟩,⟨⟨(R Z779 u12 12),Z5038,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5718,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u121 Z2547 121),Z3583⟩,⟨⟨Z974,Z5212,Z974,Z974⟩,⟨Z1937,Z6857,Z1937,Z1937⟩,(R (R Z2740 u54 54) u61 61),Z3808⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4788 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z5377,Z1182,Z1182⟩,⟨Z2173,Z7541,Z2173,Z2173⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4922,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1388 u92 92),(R (R Z5595 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 Z2393 126),Z3390⟩,⟨⟨(R u65 Z843 65),Z5069,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5780,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2629,Z3647⟩,⟨⟨(R u28 Z990 28),(R (R Z5247 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1976,Z6887,Z1976,Z1976⟩,(R u126 Z2806 126),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1044 u5 5) u29 29),Z5283,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨(R u71 Z2022 71),Z6987,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2874 u87 87)⟩,⟨⟨(R u71 Z362 71),(R (R Z4828 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1230 u87 87),Z5432,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2222,Z7620,Z2222,Z2222⟩,(R u28 Z3080 28)⟩,⟨⟨Z669,Z4950,Z669,Z669⟩,⟨(R u93 Z1487 93),Z5645,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3475⟩,⟨⟨Z904,Z5123,Z904,Z904⟩,⟨(R (R Z1789 u3 3) u36 36),Z5869,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,Z2658,Z3713⟩⟩,⟨⟨⟨Z141,(R (R Z4749 u12 12) u76 76),Z141,Z141⟩,⟨(R Z1098 u54 54),Z5324,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2072,Z7158,Z2072,Z2072⟩,Z2911⟩,⟨⟨(R u65 Z418 65),(R (R Z4855 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5455,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2241,Z7779,Z2241,Z2241⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z710 7),(R (R Z4999 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5676 u36 36) u100 100),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,Z2495,Z3531⟩,⟨⟨Z947,(R (R Z5196 u36 36) u100 100),Z947,Z947⟩,⟨Z1900,Z6807,Z1900,Z1900⟩,(R Z2691 u36 36),Z3778⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R (R Z4772 u12 12) u36 36) u76 76) u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1127 u94 94),(R (R Z5359 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z7392,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z483,(R (R Z4895 u12 12) u76 76),Z483,Z483⟩,⟨Z1341,Z5492,Z1341,Z1341⟩,(R u45 Z2306 45),Z3352⟩,⟨⟨Z800,Z5049,Z800,Z800⟩,⟨Z1659,Z5733,Z1659,Z1659⟩,(R Z2556 u114 114),Z3609⟩,⟨⟨(R u28 Z978 28),Z5218,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1951,Z6869,Z1951,Z1951⟩,(R Z2745 u61 61),Z3824⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4794 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1200,Z5383,Z1200,Z1200⟩,⟨Z2183,Z7553,Z2183,Z2183⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z519 u3 3),Z4927,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1392 u92 92),Z5601,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u45 Z2402 45),Z3424⟩,⟨⟨(R u65 Z851 65),Z5077,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5786,Z1712,Z1712⟩,Z2634,Z3663⟩,⟨⟨Z1002,(R (R Z5253 u36 36) u100 100),Z1002,Z1002⟩,⟨(R u7 Z1986 7),Z6892,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2818 126),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33801 ok33801)
