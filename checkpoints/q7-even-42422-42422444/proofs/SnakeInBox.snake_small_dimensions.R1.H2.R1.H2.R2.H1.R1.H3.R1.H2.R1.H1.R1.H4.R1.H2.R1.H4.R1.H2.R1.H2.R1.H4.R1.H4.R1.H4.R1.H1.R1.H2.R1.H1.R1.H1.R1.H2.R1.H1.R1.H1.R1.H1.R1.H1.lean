import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24551 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9329000548) (lf 90117) (lf 90117)) (node (lf 123705863905425) (lf 8043645209526441345082) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874249) (lf 1130512368456482842) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243913) (lf 7969849208440028119066) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 92919001325701) (lf 131951596797976) (lf 92919001325701) (lf 92919001325701)) (node (lf 7046766631) (lf 1035945568885194824) (lf 7046766631) (lf 7046766631)) (node (lf 1712209) (lf 16846028880) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 8781587035567761784900) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 963862685005971496) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1008926171754922074) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 666607513118081032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522845)) (node (node (lf 118757994471572) (lf 819754094939258932) (lf 118757994471572) (lf 118757994471572)) (node (lf 4362592289) (lf 1130488178260787212) (lf 4362592289) (lf 4362592289)) (node (lf 122610245099727) (lf 7674566187574735667212) (lf 122610245099727) (lf 122610245099727)) (lf 3408231))) (node (node (node (lf 1204359) (lf 756688307395821592) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 963872583295090746) (lf 12013854883) (lf 12013854883)) (node (lf 981897982156300482) (lf 16443015204) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7181262891) (lf 91270471270436) (lf 7181262891) (lf 7181262891))) (node (node (lf 42334217805837) (lf 837755299711893532) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831894059) (lf 131948912394312) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178579089) (lf 1103512763341062206) (lf 132505178579089) (lf 132505178579089)) (lf 7986798647)) (node (node (lf 99516071190675) (lf 981877084857778216) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841255) (lf 126458870415456) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287234073) (lf 7231844327605877866504) (lf 53332287234073) (lf 53332287234073)) (lf 3309881)) (node (node (lf 837755303000948874) (lf 981883681524891700) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14161633475) (lf 1130525561656688652) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 972858889278242836) (lf 123710025179297) (lf 123710025179297)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 837753098406936600) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 1035930177333149754) (lf 95119098552453) (lf 95119098552453)) (node (lf 121509793849485) (lf 1103489671985922086) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574827) (lf 8191291208715307974694) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253969) (lf 123155772080156) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 13691076684) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1130517868967493702) (lf 14295916691) (lf 14295916691)) (lf 3219847)) (node (node (lf 7822230218758660702340) (lf 6863008545114027376684) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557105689) (lf 15436071014) (lf 3557105689) (lf 3557105689)) (node (lf 1558295504352788506) (lf 118756383326216) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244363)) (node (node (lf 121506840682651) (lf 12080627764) (lf 121506840682651) (lf 121506840682651)) (node (lf 98530627489893313900199942) (lf 1103500665894404116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 936833390257324054) (lf 7047258181) (lf 7047258181)) (lf 11543830572))) (node (node (node (lf 73735) (lf 116558433779736) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 1008911876761583680) (lf 100616656707747) (lf 100616656707747)) (node (lf 6375989323) (lf 1130511270018580522) (lf 6375989323) (lf 6375989323)) (node (lf 132507124957392) (lf 127557308317776) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1187857) (lf 7822194198753371848744) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 14227947604) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 1103509466014089296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211535)) (node (node (lf 1677910025) (lf 112161729380396) (lf 1677910025) (lf 1677910025)) (node (lf 1126004372998013082) (lf 1103489669972656136) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305037) (lf 7969903241739952013320) (lf 15101305037) (lf 15101305037)) (lf 3391835)) (node (node (lf 6375596055) (lf 112162400469046) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 134702925594646) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 1044939574134423574) (lf 131407277777063) (lf 131407277777063)) (lf 13690830855)))) (node (node (node (node (lf 155659) (lf 819211) (lf 155659) (lf 155659)) (node (lf 1008894837687255184) (lf 981886979388538938) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1663051) (lf 1130534358689366042) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 108862389141536) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 756683911430455428) (lf 94568469331996) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7046766601) (lf 119853881704520) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192781) (lf 16846143582) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 8560226107782356140102) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 92366090862632) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 119855223963738) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568621101254) (lf 7969660047360073564168) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3162407)) (node (node (lf 1269787) (lf 864790091213045812) (lf 1269787) (lf 1269787)) (node (lf 12953567392) (lf 1103473177566429196) (lf 12953567392) (lf 12953567392)) (node (lf 123160269340878) (lf 7231889365801174908940) (lf 123160269340878) (lf 123160269340878)) (lf 3482023))) (node (node (node (lf 1335435) (lf 6715389545532692463640) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 8855419042361449857082) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 1130514568150859812) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 925803) (lf 8560262117887677497380) (lf 925803) (lf 925803))) (node (node (lf 81000834017453136398098442) (lf 105563585773596) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 131949851967560) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080978823360118928) (lf 1103492972534120516) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 135805122822326)) (node (node (lf 86321931657349) (lf 123156577386536) (lf 86321931657349) (lf 86321931657349)) (node (lf 135252682399922) (lf 131956428636256) (lf 135252682399922) (lf 135252682399922)) (node (lf 123709622493337) (lf 90169080578056) (lf 123709622493337) (lf 123709622493337)) (lf 3506491)) (node (node (lf 981886983751221386) (lf 1008905279691817012) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55530505183301) (lf 1130488178797658132) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622460577) (lf 7969714097152671875092) (lf 123709622460577) (lf 123709622460577)) (lf 954846692946640920))) (node (node (node (lf 9463472261) (lf 864774698452910104) (lf 9463472261) (lf 9463472261)) (node (lf 810742502202319010) (lf 131953878499386) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 121509793800333) (lf 1130514568285077542) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 7969876238833885413418) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647215) (lf 1035913683316555804) (lf 647215) (lf 647215)) (node (lf 95119165653132) (lf 963886875604074580) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569923) (lf 1103509465343000646) (lf 14698569923) (lf 14698569923)) (lf 3285391)) (node (node (lf 84022336846697872777953286) (lf 819749698637578284) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405158271601672216) (lf 16107159664) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 122610245001371) (lf 7305766411889671651336) (lf 122610245001371) (lf 122610245001371)) (lf 3260753)) (node (node (lf 121506840682637) (lf 837769593363054646) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 1130531059751780372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 972865486348091414) (lf 61029942616135) (lf 61029942616135)) (lf 954862086109429812))) (node (node (node (lf 1122439) (lf 963853891597418520) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 12885721152) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449862223) (lf 1130522265135022122) (lf 7449862223) (lf 7449862223)) (node (lf 16175136976) (lf 130856380121176) (lf 16175136976) (lf 16175136976))) (node (node (lf 2214731785) (lf 774711501595705384) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 8486484176279750525014) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1130531064315183192) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 2214797333) (lf 8486484153190006341676) (lf 2214797333) (lf 2214797333)) (node (lf 69823350956091) (lf 1130514566271811592) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832738461) (lf 8781623031379431981064) (lf 14832738461) (lf 14832738461)) (lf 3539291)) (node (node (lf 53328528777241) (lf 963870384271835190) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453641) (lf 138002265882646) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 972885277557686294) (lf 127008828350631) (lf 127008828350631)) (lf 116557293109332)))) (node (node (node (node (lf 548899) (lf 868363) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 102263037689914) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 16442982432) (lf 58829979607107) (lf 58829979607107)) (node (lf 16108036326) (lf 7674701306558673305632) (lf 16108036326) (lf 16108036326))) (node (node (lf 221195) (lf 6863008536317934354460) (lf 221195) (lf 221195)) (node (lf 128104447385737) (lf 15033172040) (lf 128104447385737) (lf 128104447385737)) (node (lf 101553901283135817486237712) (lf 16846274670) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9224480056518695862450) (lf 8781695123058330501190) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 945853788618653843) (lf 918826689671823400) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1098977826827436180) (lf 1080983764853407834) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603593) (lf 855758700152012808) (lf 48934106603593) (lf 48934106603593)) (lf 3195179)) (node (node (lf 85231410240267290920763402) (lf 12080185396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 16845471756) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 108861046964236) (lf 53332690018337) (lf 53332690018337)) (lf 3252619))) (node (node (node (lf 1597603) (lf 98966247473176) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 1008908579568877626) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436448843) (lf 1103509463061299236) (lf 5436448843) (lf 5436448843)) (node (lf 925797) (lf 127554489745446) (lf 925797) (lf 925797))) (node (node (lf 112710479093893) (lf 112160655638556) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 117661435084876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 1130522266879852612) (lf 5839167571) (lf 5839167571)) (lf 2007261)) (node (node (lf 117108257235077) (lf 126455112319016) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362526773) (lf 868452) (lf 4362526773) (lf 4362526773)) (node (lf 119311374647448) (lf 7674593206973476683784) (lf 119311374647448) (lf 119311374647448)) (lf 3162439)) (node (node (lf 15944730714125) (lf 1080962874132430900) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 1130496974890811412) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976446263456) (lf 118757188632596) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 85770967482396))) (node (node (node (lf 10000375941) (lf 83571340017688) (lf 10000375941) (lf 10000375941)) (node (lf 810742502202318980) (lf 112163071557696) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 990904631520952460) (lf 1130522264866586662) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192058031) (lf 118760409858116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 1080949679992946716) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 1008922871475208276) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 1130517869235929162) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178761)) (node (node (lf 84023517546408279781031942) (lf 105564659515436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814563866) (lf 134699301388296) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029609626) (lf 7453367386077380771848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3473749)) (node (node (lf 990879889489035404) (lf 864791190724673590) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023109831) (lf 134700912082966) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 13153894422) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 12214919222))) (node (node (node (lf 40133852274697) (lf 1008889886529028120) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486285992611741450374) (lf 12885770304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040730831) (lf 16845881406) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 7674737351848366751806) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715085) (lf 98967321215016) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 123159664394326) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1130534363923857512) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 5972959257) (lf 11543543852) (lf 5972959257) (lf 5972959257)) (node (lf 106115691405487) (lf 1130522262853320712) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701911) (lf 9395421196) (lf 69825498701911) (lf 69825498701911)) (lf 3408225)) (node (node (lf 87046200935750735069642768) (lf 100064014663734) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852101) (lf 138003608223766) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266394310) (lf 999913472794427414) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1035945568885194763)))) (node (node (node (node (lf 1204357) (lf 8855139800492854706200) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 918836587021303866) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1130517866417356832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957033582760) (lf 7969876233336327274528) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1269899) (lf 7084387479601361141788) (lf 1269899) (lf 1269899)) (node (lf 127554691563656) (lf 126450951569480) (lf 127554691563656) (lf 127554691563656)) (node (lf 132505178595533) (lf 1130517868430622782) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800679) (lf 8560289168072744091736) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801155093) (lf 954855487093506088) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309015) (lf 14630764634) (lf 4228309015) (lf 4228309015)) (node (lf 48934106505241) (lf 972852292208476168) (lf 48934106505241) (lf 48934106505241)) (lf 3506485)) (node (node (lf 102814874558611) (lf 954862084163272756) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 1130512367516958732) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 7969849200743446724620) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 819738702179123224) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552483) (lf 102263037919290) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535388872717) (lf 16443031590) (lf 44535388872717) (lf 44535388872717)) (node (lf 827437) (lf 8191237165519779430438) (lf 827437) (lf 827437))) (node (node (lf 7526974222789667537028) (lf 117658213859356) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837765199679471754) (lf 1080976068271964236) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107619411) (lf 1103512763743715396) (lf 6107619411) (lf 6107619411)) (lf 1720444884563640382)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362526745) (lf 1032292) (lf 4362526745) (lf 4362526745)) (node (lf 52232909840411) (lf 7969759126551875895304) (lf 52232909840411) (lf 52232909840411)) (lf 3293511)) (node (node (lf 1279038238836817932) (lf 1080962874132480052) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 116561454579844) (lf 1103489670777962516) (lf 116561454579844) (lf 116561454579844)) (node (lf 15504007363) (lf 7969930269934786052116) (lf 15504007363) (lf 15504007363)) (lf 94567060504620))) (node (node (node (lf 13221666949) (lf 8855355973274968883224) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 117660629778496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 1130534359494672422) (lf 5436465223) (lf 5436465223)) (node (lf 131407076245678) (lf 122059079008326) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 1080949680932519964) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 1080980466318475348) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 1103500669920936016) (lf 121510599237781) (lf 121510599237781)) (lf 3178765)) (node (node (lf 1677910037) (lf 11543314476) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 1130496974085505032) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 7674737322161552801800) (lf 14832853205) (lf 14832853205)) (lf 3408215)) (node (node (lf 2080595991) (lf 7822338321638029361206) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575865442438) (lf 137999849668630) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108608643271) (lf 15972810774) (lf 128108608643271) (lf 128108608643271)) (lf 12885426183))) (node (node (node (lf 79791760605864921497911300) (lf 83569998069784) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 13690830920) (lf 1384489) (lf 1384489)) (node (lf 14966972615) (lf 16845946950) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 8560181070686570725444) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 102265856147496) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 14362165334) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 7231754255613330292744) (lf 122610110881991) (lf 122610110881991)) (lf 3195163)) (node (node (lf 119307280490633) (lf 11543593004) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565935583406) (lf 1130531058946473992) (lf 105565935583406) (lf 105565935583406)) (node (lf 105785658223678075989245982) (lf 6272586616372495335436) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391845)) (node (node (lf 106113677893777) (lf 12214681654) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166948361) (lf 1130493676758532122) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 7010483408616565243930) (lf 1908841) (lf 1908841)) (lf 119855828156506))))) (node (node (node (node (node (lf 155653) (lf 131950455947364) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 864793389747929146) (lf 123708011454617) (lf 123708011454617)) (node (lf 57730333745161) (lf 1130514567479771162) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243881) (lf 7969876230037792391194) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 92919001391241) (lf 6346436651858344083484) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241161) (lf 14362001480) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412361) (lf 16443441240) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023603) (lf 8191327254005001420868) (lf 2023603) (lf 2023603))) (node (node (lf 3422773267) (lf 981877083783888936) (lf 3422773267) (lf 3422773267)) (node (lf 3557187621) (lf 119853881786458) (lf 3557187621) (lf 3557187621)) (node (lf 999917878962176198) (lf 6124985639985762959368) (lf 999917878962176198) (lf 999917878962176198)) (lf 3178785)) (node (node (lf 118757524668552) (lf 100067638165556) (lf 118757524668552) (lf 118757524668552)) (node (lf 12953567392) (lf 1103469879031496716) (lf 12953567392) (lf 12953567392)) (node (lf 1008928926708973774) (lf 8191075021639542636556) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457387))) (node (node (node (lf 1335431) (lf 8855193843688383250456) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 8265123232001670463546) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 16845668388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 7231871364596804927524) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 837755301054070812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 868424) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353681) (lf 1130534361105285182) (lf 132506252353681) (lf 132506252353681)) (lf 16577781975)) (node (node (lf 117108257235091) (lf 119858042454056) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322663) (lf 1080987063388291168) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 7305631303900850290696) (lf 123709622509781) (lf 123709622509781)) (lf 3359035)) (node (node (lf 981870491076804746) (lf 981883681927544884) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8338874188302428700867) (lf 1130534357749841932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 7010456383720266088468) (lf 123710025113761) (lf 123710025113761)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 837753100688637976) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 1080966172667363386) (lf 99517145063557) (lf 99517145063557)) (node (lf 121510062301381) (lf 1130511269750145062) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574823) (lf 108863060230186) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385041) (lf 85769021325340) (lf 385041) (lf 385041)) (node (lf 95119165653132) (lf 131955086458956) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698602707) (lf 1103500669249847366) (lf 14698602707) (lf 14698602707)) (lf 3227907)) (node (node (lf 7822230220957683957892) (lf 7084369473998944649260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362412057) (lf 16107044970) (lf 4362412057) (lf 4362412057)) (node (lf 12765570287405265141786) (lf 127552476479496) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3342667)) (node (node (lf 121506572230805) (lf 7527109351664846848054) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 1103503964429336596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 10737680406) (lf 6778560549) (lf 6778560549)) (lf 11543085067))) (node (node (node (lf 188423) (lf 8043744270026546003992) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 123158187999296) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449731147) (lf 1130512369530224682) (lf 7449731147) (lf 7449731147)) (node (lf 16175186152) (lf 130855843250256) (lf 16175186152) (lf 16175186152))) (node (node (lf 1140957193) (lf 7895981175048344272936) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 116556689129556) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 1130534362313244752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244303)) (node (node (lf 48929945346057) (lf 116559775957036) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126002723126591642) (lf 1130511267736879112) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101304989) (lf 7969930263337716285448) (lf 15101304989) (lf 15101304989)) (lf 3440987)) (node (node (lf 6375858207) (lf 918834387998048310) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 138001460477974) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 891820483057057814) (lf 135805324288199) (lf 135805324288199)) (lf 13690830859)))) (node (node (node (node (lf 548875) (lf 1138788) (lf 548875) (lf 548875)) (node (lf 1008911880453062808) (lf 1008908577555415098) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 50033081294923) (lf 1130493677161185312) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731139051561) (lf 118757993938976) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 756688309476966532) (lf 810733701544968220) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 92919941079177) (lf 14630469704) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192777) (lf 16443572328) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 8781587036667273412678) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 11274879016) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 1035947768177016922) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 720650709317632008) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227943)) (node (node (lf 50031738724379) (lf 864790091615698996) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581216) (lf 1130494775330652172) (lf 1581216) (lf 1581216)) (node (lf 122610177982670) (lf 7453250294686092181516) (lf 122610177982670) (lf 122610177982670)) (lf 3391859))) (node (node (node (lf 1597579) (lf 774702705905336344) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 1103496268921569316) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 876645) (lf 93469628776486) (lf 876645) (lf 876645))) (node (node (lf 112710479126669) (lf 864776898818342940) (lf 112710479126669) (lf 112710479126669)) (node (lf 96218878664867) (lf 1032264) (lf 96218878664867) (lf 96218878664867)) (node (lf 8855446076609906966672) (lf 1103496271069052996) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2056411)) (node (node (lf 99516339658901) (lf 92366091092008) (lf 99516339658901) (lf 99516339658901)) (node (lf 135252212596902) (lf 15033417824) (lf 135252212596902) (lf 135252212596902)) (node (lf 123159866687700) (lf 91268592222216) (lf 123159866687700) (lf 123159866687700)) (lf 3522875)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 1130491477332590612) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764496) (lf 8191075026037589147668) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 810733703893778460))) (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (node (lf 774711505958748292) (lf 1080966173606936634) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 990906280989769924) (lf 1103496269055787046) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110621361578709332299202606) (lf 118760007204926) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81605370723245044590002182) (lf 8855473069064303984668) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611177100) (lf 117661971955796) (lf 11611177100) (lf 11611177100)) (node (lf 14698569875) (lf 1130531063107223622) (lf 14698569875) (lf 14698569875)) (lf 3293443)) (node (node (lf 84023517438318590189256710) (lf 7084387488397454164012) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 1130480481410842632) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 7674701293364533772296) (lf 120410684874907) (lf 120410684874907)) (lf 3375445)) (node (node (lf 990879889489084564) (lf 102266795671606) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118211393151171) (lf 1103512760522489876) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029942616103) (lf 882795691481792534) (lf 61029942616103) (lf 61029942616103)) (lf 98965107015732))) (node (node (node (lf 1368199) (lf 8265123213309972791320) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 105561572802624) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 1130525563669954602) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 130857453863016) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 774711501998358568) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 981902373625217110) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1130534362850115672) (lf 52232775721031) (lf 52232775721031)) (lf 3162391)) (node (node (lf 1677893641) (lf 123156845821996) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956087) (lf 1103496267042521096) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 81373255860236) (lf 1826911) (lf 1826911)) (lf 3277151)) (node (node (lf 53330676293661) (lf 981884782781349942) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745223) (lf 134704133701654) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941383) (lf 1044942872669356054) (lf 135805726941383) (lf 135805726941383)) (lf 14228185172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138794) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 918836585679126586) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 16845635616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957033582760) (lf 7969849211738563002400) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 352267) (lf 7084369465202851627036) (lf 352267) (lf 352267)) (node (lf 92919873962120) (lf 123153758814280) (lf 92919873962120) (lf 92919873962120)) (node (lf 101553901350691461298487312) (lf 1103489673596534846) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007253) (lf 8191327260602071187536) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 918826690074476584) (lf 1220629) (lf 1220629)) (node (lf 134152566636692) (lf 14630600794) (lf 134152566636692) (lf 134152566636692)) (node (lf 48934106603545) (lf 882780298318888968) (lf 48934106603545) (lf 48934106603545)) (lf 3375413)) (node (node (lf 85232590831888008332066826) (lf 112162266251316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 1103486371706159116) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 118756651761676) (lf 53332689952801) (lf 53332689952801)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 6863008534118911098904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 102261695742010) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 1103512761596231716) (lf 44535388921869) (lf 44535388921869)) (node (lf 925773) (lf 130853024677926) (lf 925773) (lf 925773))) (node (node (lf 112711552835717) (lf 954848889621086236) (lf 112711552835717) (lf 112711552835717)) (node (lf 783720904639398026) (lf 119860458373196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 1103503967650562116) (lf 6107603027) (lf 6107603027)) (lf 16779215068)) (node (node (lf 117110136316053) (lf 1080956277062713384) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421737) (lf 8456585316) (lf 3691421737) (lf 3691421737)) (node (lf 123159866687640) (lf 7969741112153366380552) (lf 123159866687640) (lf 123159866687640)) (lf 3211591)) (node (node (lf 18143888187405) (lf 12080414772) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561924366530) (lf 16442884116) (lf 116561924366530) (lf 116561924366530)) (node (lf 1013430876934635680) (lf 130851816718356) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 85770967531548))) (node (node (node (lf 11074117765) (lf 8265060162915189489688) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 954868680830386240) (lf 1368103) (lf 1368103)) (node (lf 990906280989720716) (lf 1130525563401519142) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131957436235982) (lf 111063962566726) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695889) (lf 10469851164) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 1008922871877861460) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 1130522267282505802) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227913)) (node (node (lf 1253401) (lf 864785694911365164) (lf 1253401) (lf 1253401)) (node (lf 1414162721943142426) (lf 1130488177992351752) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224362949183415074970) (lf 7674728314962298044424) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490133)) (node (node (lf 2214846491) (lf 864791191127326774) (lf 2214846491) (lf 2214846491)) (node (lf 963883583311200390) (lf 137999446966294) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214782563847118798886) (lf 13288128534) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 981886982408585274))) (node (node (node (lf 40134926016521) (lf 8855446045267516456984) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 105561572851776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893198023) (lf 16443277380) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 8191327250706466537534) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 819747498272145448) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 1080981565830103126) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 630578716099051528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463)) (node (node (lf 5972893705) (lf 8855473077860397006892) (lf 5972893705) (lf 5972893705)) (node (lf 106115691372719) (lf 1103503963624030216) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451415) (lf 882782497342144524) (lf 69825364451415) (lf 69825364451415)) (lf 3440993)) (node (node (lf 88521223381137) (lf 126456051843126) (lf 88521223381137) (lf 88521223381137)) (node (lf 57729796874309) (lf 134705744510998) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394278) (lf 1071971067906097174) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 14362402902)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 954865382698156090) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 1103500666699710496) (lf 113813212455107) (lf 113813212455107)) (node (lf 16108036264) (lf 8191237162221244547104) (lf 16108036264) (lf 16108036264))) (node (node (lf 1400971) (lf 837755297430192156) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 1080990361923141704) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 1103500668712976446) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800663) (lf 8781695132953935151192) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691307031) (lf 123152416669792) (lf 3691307031) (lf 3691307031)) (node (lf 53332287332425) (lf 6125012661583527231496) (lf 53332287332425) (lf 53332287332425)) (lf 3522869)) (node (node (lf 120407060603027) (lf 116560312827956) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 1130514566540247052) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 8191291194421656813580) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063587) (lf 1035930175990972474) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724082885) (lf 16845684774) (lf 114912724082885) (lf 114912724082885)) (node (lf 630829) (lf 8560172046994641551398) (lf 630829) (lf 630829))) (node (node (lf 7527046280383705464964) (lf 119857237147676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 13691027532) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1130534361507938372) (lf 14430150867) (lf 14430150867)) (lf 1720444884563509310)) (node (node (lf 117110136283269) (lf 11275321384) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691323417) (lf 15435907174) (lf 3691323417) (lf 3691323417)) (node (lf 1558297154224275530) (lf 107761266884616) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342663)) (node (node (lf 1279039888305586188) (lf 12080463924) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 116561924366468) (lf 1103490770289606676) (lf 116561924366468) (lf 116561924366468)) (node (lf 15504007331) (lf 8191291198819703324692) (lf 15504007331) (lf 15504007331)) (lf 94567328940076))) (node (node (node (lf 13221798021) (lf 112160387203096) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 8265123235300205346880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 16443064362) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 130855172161606) (lf 1974385) (lf 1974385))) (node (node (lf 1695879) (lf 6715389554328785485864) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 14227898452) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 1130522267685158992) (lf 119311307415701) (lf 119311307415701)) (lf 3195149)) (node (node (lf 18143619768329) (lf 918828888695078956) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 16442785800) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 7969885227341442498568) (lf 14832853197) (lf 14832853197)) (lf 3424599)) (node (node (lf 4228112411) (lf 918834386253217846) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489704943750) (lf 138000118136854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643239) (lf 882809985133166614) (lf 128108608643239) (lf 128108608643239)) (lf 12885426187))) (node (node (node (lf 79791760605869319544422404) (lf 1080947480969642008) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 14227767368) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 16443326538) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 7969930296323065118788) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 105564391079976) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 131955757547606) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 7453115184498247565320) (lf 135804653084887) (lf 135804653084887)) (lf 3375389)) (node (node (lf 119307817394313) (lf 131952938975276) (lf 119307817394313) (lf 119307817394313)) (node (lf 105565935550638) (lf 1103463281961631756) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025195735) (lf 7010456379322219577356) (lf 123710025195735) (lf 123710025195735)) (lf 3457381)) (node (node (lf 123705863938193) (lf 100064014712886) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259970569) (lf 1130496975293464602) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243941) (lf 7674566195271317061658) (lf 62129454243941) (lf 62129454243941)) (lf 123154362826848))))) (node (node (node (node (node (lf 286725) (lf 819207) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 864793390150582330) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485877828) (lf 1130517866014703642) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273269289) (lf 104464342564896) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 6198790635083801870468) (lf 756690506419077148) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751766537) (lf 117656200593480) (lf 2751766537) (lf 2751766537)) (node (lf 53331750395977) (lf 16846094424) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 8560262135479863541828) (lf 2056419) (lf 2056419))) (node (node (lf 5570256915) (lf 1008898681950765096) (lf 5570256915) (lf 5570256915)) (node (lf 3557187605) (lf 1080983764853358682) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568621101266) (lf 7231790284410349322248) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3244321)) (node (node (lf 118757994471560) (lf 837768493448773684) (lf 118757994471560) (lf 118757994471560)) (node (lf 1581246) (lf 1130491476795719692) (lf 1581246) (lf 1581246)) (node (lf 123160269373654) (lf 7231871351402665394188) (lf 123160269373654) (lf 123160269373654)) (lf 3285391))) (node (node (node (lf 1597575) (lf 92369177608216) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 8486484160886587736122) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 1103489671851704356) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 58830516477995) (lf 118758262374436) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000833945388945089052676) (lf 864776897073512476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 8456585288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670284) (lf 1103490773510832196) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16577781943)) (node (node (lf 99516339626131) (lf 981877086199955496) (lf 99516339626131) (lf 99516339626131)) (node (lf 104465887019174) (lf 15033253984) (lf 104465887019174) (lf 104465887019174)) (node (lf 119311441764505) (lf 7674566185375712411656) (lf 119311441764505) (lf 119311441764505)) (lf 3391803)) (node (node (lf 981886983818403978) (lf 119858847760436) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1613893) (lf 134700106694676) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 7010483405318030360596) (lf 123709890961569) (lf 123709890961569)) (lf 702645113813434392))) (node (node (node (lf 2483200005) (lf 837753102030815256) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 12483117114) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724033677) (lf 1103490771497566246) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324327) (lf 118758665027626) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385035) (lf 1080949679992897564) (lf 385035) (lf 385035)) (node (lf 11611226276) (lf 1080976069211586636) (lf 11611226276) (lf 11611226276)) (node (lf 14430134467) (lf 1103503967784779846) (lf 14430134467) (lf 14430134467)) (lf 3252619)) (node (node (lf 7822230220957885309060) (lf 8486322023603420708908) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11511056562061215858712) (lf 131949851967594) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 122610379350171) (lf 130851011411976) (lf 122610379350171) (lf 122610379350171)) (lf 3178833)) (node (node (lf 88521223348365) (lf 8043618185729653817398) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 1130525562193559572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134550210374361710628) (lf 855771894291628054) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 11543863340))) (node (node (node (lf 319495) (lf 8265105198911463276568) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 105560230625344) (lf 100617059377319) (lf 100617059377319)) (node (lf 6375989319) (lf 1130514568553513002) (lf 6375989319) (lf 6375989319)) (node (lf 16175186128) (lf 122060286967896) (lf 16175186128) (lf 16175186128))) (node (node (lf 2214731789) (lf 8043555127638289121320) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 131955623329876) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 1103503968992739416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260687)) (node (node (lf 5972893719) (lf 117659287601196) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 1103490769484300296) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 8560226073697495678984) (lf 14832804045) (lf 14832804045)) (lf 3473755)) (node (node (lf 1318945) (lf 116560447045686) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 134703328296982) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608413863) (lf 909834881834975254) (lf 128108608413863) (lf 128108608413863)) (lf 13691347020)))) (node (node (node (node (lf 286739) (lf 131950455947370) (lf 286739) (lf 286739)) (node (lf 1008911880453062800) (lf 102261695512634) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979623499) (lf 1130494776672829472) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129453998121) (lf 130852622024736) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 756688309946753156) (lf 810733701947621404) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 128104447402149) (lf 119855223881800) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750363153) (lf 16846225512) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859763) (lf 8191327255104513048646) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 92367433039912) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751396) (lf 8855473103149164445786) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777753) (lf 765686706262425608) (lf 1777753) (lf 1777753)) (lf 3260711)) (node (node (lf 50031738740763) (lf 105565196386356) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 1130496974353940492) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 7674611223571009454092) (lf 1843297) (lf 1843297)) (lf 3424627))) (node (node (node (lf 1335443) (lf 94568200896536) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 981886981804605498) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 1103500666968145956) (lf 1679437) (lf 1679437)) (node (lf 876621) (lf 111061815083046) (lf 876621) (lf 876621))) (node (node (lf 112711552868493) (lf 85769021095964) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 116561923440716) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080987069898670224) (lf 1130517868833275972) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2056379)) (node (node (lf 117108525703317) (lf 1080956277062664232) (lf 117108525703317) (lf 117108525703317)) (node (lf 135252682399910) (lf 15435874404) (lf 135252682399910) (lf 135252682399910)) (node (lf 1008925627905638552) (lf 7231871349203642138632) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3350935)) (node (node (lf 18143888236565) (lf 1035926877187637300) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 1103473178103300116) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764448) (lf 104463537258516) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 819740903148535836))) (node (node (node (lf 11074084997) (lf 864774699795087384) (lf 11074084997) (lf 11074084997)) (node (lf 810740302977712260) (lf 12483280954) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 936861435992506508) (lf 1130517866820010022) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110621361574202983892762670) (lf 108864805060676) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187979) (lf 126454307012636) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 119860995244116) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1103512763877933126) (lf 46734814781461) (lf 46734814781461)) (lf 3318163)) (node (node (lf 84023517546404981246148614) (lf 102266124582956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371814629418) (lf 1103463281693196296) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675210) (lf 7969849198544423469064) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391829)) (node (node (lf 990879889489084556) (lf 7527136373262611120182) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007486173379) (lf 1130534358286712852) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 972868784883023894) (lf 57731273252903) (lf 57731273252903)) (lf 98965107064884))) (node (node (node (lf 1630343) (lf 981868290106933272) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 126456722931776) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448519) (lf 1130534359763107882) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 7305793463174249873470) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 94569274638376) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 119861129461846) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1130534363252768862) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)) (node (node (lf 5972893717) (lf 94565114347564) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 1130517864806744072) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775)) (lf 3318163)) (node (node (lf 53330676293657) (lf 123157516910646) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964745) (lf 138002668584982) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 936857579513495574) (lf 131407143297191) (lf 131407143297191)) (lf 14228217940)))) (node (node (node (node (lf 1106053) (lf 702645111464624152) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 8855355991966666555450) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1103489671583268896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582760) (lf 8560145022098342395936) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 614411) (lf 100066027552796) (lf 614411) (lf 614411)) (node (lf 127554691580068) (lf 7114358856) (lf 127554691580068) (lf 127554691580068)) (node (lf 101553901350691461298454544) (lf 1130512370872401982) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 8560262142076933308496) (lf 2007221) (lf 2007221))) (node (node (lf 29139004497941) (lf 112161460944936) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 119855224012890) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 891787497707847688) (lf 53332287348809) (lf 53332287348809)) (lf 3391797)) (node (node (lf 85232590957989897477251082) (lf 7896161325630509187124) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 1130507969470382092) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 127552744914956) (lf 53332287299617) (lf 53332287299617)) (lf 3187075))) (node (node (node (lf 1089541) (lf 7084369463003828371480) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1080966172667314234) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 1130534359360454692) (lf 42336231399437) (lf 42336231399437)) (node (lf 925741) (lf 7969849215037097885734) (lf 925741) (lf 925741))) (node (node (lf 112711552966797) (lf 954848890023739420) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654346) (lf 123158993305676) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5704933443) (lf 1103509465208782916) (lf 5704933443) (lf 5704933443)) (lf 69826438225983)) (node (node (lf 99516339626117) (lf 11275157544) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421721) (lf 16107044964) (lf 3691421721) (lf 3691421721)) (node (lf 123159866671256) (lf 8191102041038283653128) (lf 123159866671256) (lf 123159866671256)) (lf 3227975)) (node (node (lf 1279039888305635348) (lf 98964503035956) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 954875284410613892) (lf 16845537300) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913040483) (lf 7231979442191768993812) (lf 6913040483) (lf 6913040483)) (lf 10470088732))) (node (node (node (lf 13221601413) (lf 918817893578801176) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199971) (lf 954868681233039424) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 1103509463195516966) (lf 1695823) (lf 1695823)) (node (lf 131957436235950) (lf 114362497499206) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1433739) (lf 85770363551772) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 123159530176596) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522401300) (lf 1130525565817438282) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260681)) (node (node (lf 18143619768341) (lf 94564711465004) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276715) (lf 1130491476527284232) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956382669815962) (lf 7969876220142187741192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3539285)) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 134701180551190) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214755541699262988326) (lf 13959299094) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 102263910383674))) (node (node (node (lf 79790579942186610048679940) (lf 123155503644696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707362447494) (lf 131954281152576) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14966972619) (lf 16845930564) (lf 14966972619) (lf 14966972619)) (node (lf 2056437) (lf 7674737355146901635140) (lf 2056437) (lf 2056437))) (node (node (lf 10805715081) (lf 100066832859176) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 14362116182) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 6124949611188743929864) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326231)) (node (node (lf 88520954912905) (lf 126455380754476) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309487) (lf 1130525561388253192) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364418591) (lf 909804095509020684) (lf 69825364418591) (lf 69825364418591)) (lf 3490145)) (node (node (lf 106113677893785) (lf 1035927978309894198) (lf 106113677893785) (lf 106113677893785)) (node (lf 44535120437257) (lf 138004682096662) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076843046387410583718) (lf 1044953867785797654) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 14362435670)))) (node (node (node (node (lf 1597573) (lf 6346436649659320827928) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 116560715481146) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1130534359092019232) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960523) (lf 8191291205416773091360) (lf 7449960523) (lf 7449960523))) (node (node (lf 1663115) (lf 7527109337371195686940) (lf 1663115) (lf 1663115)) (node (lf 58827026571307) (lf 15435874376) (lf 58827026571307) (lf 58827026571307)) (node (lf 132506252353741) (lf 1130522266477199422) (lf 132506252353741) (lf 132506252353741)) (lf 8523800631)) (node (node (lf 46732801122309) (lf 117659019165736) (lf 46732801122309) (lf 46732801122309)) (node (lf 7986405399) (lf 1080987063388242016) (lf 7986405399) (lf 7986405399)) (node (lf 53332287332377) (lf 6272586614173472079880) (lf 53332287332377) (lf 53332287332377)) (lf 3178809)) (node (node (lf 120409073885339) (lf 8265105214304626065460) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 1130517865075179532) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 747678904554274836) (lf 123710025212113) (lf 123710025212113)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 819738703521300504) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 8855473085556978401338) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724082829) (lf 1103486373450989606) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 7969885243834116915238) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 1008892085149630492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 126457528238156) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 1130514570432561222) (lf 14698586323) (lf 14698586323)) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 810742498040643628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362510377) (lf 126452293779558) (lf 4362510377) (lf 4362510377)) (node (lf 1558297154224275482) (lf 111059801817096) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408201)) (node (node (lf 88521223397525) (lf 98964503085108) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 1130514567077117972) (lf 1630279) (lf 1630279)) (node (lf 126459072495778) (lf 8191327227616722354196) (lf 126459072495778) (lf 126459072495778)) (lf 94567328989228))) (node (node (node (lf 7231862348606289805445) (lf 954846690597830680) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952419553286) (lf 981890280339488832) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449747535) (lf 16845717546) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 118760812511306) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695919) (lf 6862963506918730334248) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 126458065109076) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 1103503968455868496) (lf 121510330671253) (lf 121510330671253)) (lf 3244301)) (node (node (lf 2214797335) (lf 918828889097732140) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078634) (lf 16845438984) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853149) (lf 8560181037701221892104) (lf 14832853149) (lf 14832853149)) (lf 3490135)) (node (node (lf 6375596059) (lf 918834386655871030) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 2007062) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726957799) (lf 936853181466918934) (lf 135805726957799) (lf 135805726957799)) (lf 1105992))) (node (node (node (lf 79791760605869320014209030) (lf 10201366552) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 981902372551442504) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 16845979722) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 8191291225207982391364) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 918826688061177896) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 14362329174) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 7674476113383164837896) (lf 135804250415303) (lf 135804250415303)) (lf 3440925)) (node (node (lf 87971199090824) (lf 1080958477025542188) (lf 87971199090824) (lf 87971199090824)) (node (lf 105015844192430) (lf 1130484879725854732) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025195727) (lf 87970325725196) (lf 123710025195727) (lf 123710025195727)) (lf 3506533)) (node (node (lf 123708011454621) (lf 131953610063926) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333810761) (lf 16845586458) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 108861986488346) (lf 57731273498697) (lf 57731273498697)) (lf 123154362876000))))) (node (node (node (node (node (lf 548869) (lf 1106020) (lf 548869) (lf 548869)) (node (lf 864779649611399312) (lf 105565599039546) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 99135754527523827993837576) (lf 1130525562596212762) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129454227529) (lf 107762877497376) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 684626317392527492) (lf 92369446043676) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727112224777) (lf 1008926169741606984) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418185) (lf 16443490398) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056403) (lf 7969930297422576746566) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 92365688209448) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 14630551642) (lf 3557072917) (lf 3557072917)) (node (lf 1108004270019068102) (lf 7674512142180183867400) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3277089)) (node (node (lf 972865490711117960) (lf 837768493851426868) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953567392) (lf 1130493675819008012) (lf 12953567392) (lf 12953567392)) (node (lf 123160269373646) (lf 7674593209172499939340) (lf 123160269373646) (lf 123160269373646)) (lf 3309935))) (node (node (node (lf 1204363) (lf 756688308737998872) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 981886980462428218) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 1103490771363348516) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355938164155175485482) (lf 127554355527716) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000834017446539126980612) (lf 864776897476165660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 16107044936) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1008921229322190992) (lf 1130512371275055172) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16577650871)) (node (node (lf 117110136283283) (lf 1008898682622050344) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 123153758896224) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509721) (lf 7969714090555602108424) (lf 123709622509721) (lf 123709622509721)) (lf 3440955)) (node (node (lf 8043618171440365453450) (lf 1008905279289163828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412161093) (lf 137998641578004) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 7674566191972782178324) (lf 123709890896033) (lf 123709890896033)) (lf 810731504870522904))) (node (node (node (lf 4630683653) (lf 864774698050256920) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 102263037968442) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301325) (lf 1130512369261789222) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291535) (lf 127554758180906) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385055) (lf 10469802012) (lf 385055) (lf 385055)) (node (lf 11611226252) (lf 13691240524) (lf 11611226252) (lf 11611226252)) (node (lf 14430134419) (lf 1130525565549002822) (lf 14430134419) (lf 14430134419)) (lf 3260675)) (node (node (lf 47832447000599) (lf 100067101294636) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405158271735889944) (lf 1032298) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 122610245066907) (lf 7231979435594699227144) (lf 122610245066907) (lf 122610245066907)) (lf 3244369)) (node (node (lf 121506840682645) (lf 837769592960401462) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768226848774) (lf 1103509461987557396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 936836688792256534) (lf 1892455) (lf 1892455)) (lf 98965106786356))) (node (node (node (lf 581639) (lf 117657945423896) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 1080969471202197568) (lf 127005338443943) (lf 127005338443943)) (node (lf 7449731143) (lf 1130517867088445482) (lf 7449731143) (lf 7449731143)) (node (lf 132507124957392) (lf 127557845188696) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5435957261) (lf 8264916056523206393896) (lf 5435957261) (lf 5435957261)) (node (lf 1071961176664260774) (lf 14228111444) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834291348) (lf 1103509466550960216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293455)) (node (node (lf 18143619751945) (lf 963864886713696300) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244535) (lf 1130512367248523272) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832803997) (lf 8560262102494514708488) (lf 14832803997) (lf 14832803997)) (lf 3490139)) (node (node (lf 35736342732825) (lf 117659958689846) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874311) (lf 134703462531094) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526599) (lf 936856480001851414) (lf 131407143526599) (lf 131407143526599)) (lf 116557293060180)))) (node (node (node (node (lf 548883) (lf 1106026) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 12482838586) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 1130496975696117792) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789404841) (lf 7231979448788838760480) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 106507) (lf 98966515908636) (lf 106507) (lf 106507)) (node (lf 128104447402121) (lf 123152416637000) (lf 128104447402121) (lf 128104447402121)) (node (lf 101553310987325458780586000) (lf 16443621486) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 8560262136579375169606) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 7822338313941447966760) (lf 14161240211) (lf 14161240211)) (node (lf 134152566751380) (lf 1035947769519194202) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348821) (lf 9126985736) (lf 53332287348821) (lf 53332287348821)) (lf 3309863)) (node (node (lf 50031738707987) (lf 98963160629300) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 16442818572) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 104463000387596) (lf 53332690018385) (lf 53332690018385)) (lf 3506547))) (node (node (node (lf 1597587) (lf 810731502521712664) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 1008908578226700346) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 1130525563267301412) (lf 44535388921925) (lf 44535388921925)) (node (lf 876589) (lf 118758396592166) (lf 876589) (lf 876589))) (node (node (lf 95118293049477) (lf 10469572636) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 8043744298613848326220) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080987069898653840) (lf 1103500669115629636) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2056413)) (node (node (lf 99516071190661) (lf 11275108392) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161190) (lf 131948912394340) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008925627905638552) (lf 7453232278088559411208) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3547567)) (node (node (lf 18143888236557) (lf 98963160858676) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 1130494775867523092) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976714698912) (lf 108861583835156) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 954848891969896476))) (node (node (node (lf 13221568645) (lf 10201137176) (lf 13221568645) (lf 13221568645)) (node (lf 810742502000967812) (lf 12885491776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 990906280989769868) (lf 1103500667102363686) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192058063) (lf 114362363281476) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187975) (lf 1035913684658733084) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 981901275455766612) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1130534361642156102) (lf 48933972254741) (lf 48933972254741)) (lf 3350935)) (node (node (lf 84023517546408279848181766) (lf 837764097147093036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414164371814629402) (lf 1130484879457419272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675162) (lf 7305793433487435923464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424597)) (node (node (lf 990878240020267148) (lf 8043645207327418089526) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044291) (lf 137999044263958) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 12751192086) (lf 61029808136231) (lf 61029808136231)) (lf 12080734260))) (node (node (node (lf 1122313) (lf 1008889886126374936) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 1080969471202246720) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14966989007) (lf 16443228222) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 7674728344649111994430) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 774711503340535848) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 981902374967394390) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1103512766159634536) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 2214797321) (lf 1080958476085919788) (lf 2214797321) (lf 2214797321)) (node (lf 106115691405495) (lf 1103500665089097736) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701915) (lf 720652908340887564) (lf 69825498701915) (lf 69825498701915)) (lf 3375457)) (node (node (lf 87045020344130017658339344) (lf 12214632502) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259986953) (lf 134704670638102) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805189808295) (lf 936859778536783894) (lf 135805189808295) (lf 135805189808295)) (lf 1008923970718318603)))) (node (node (node (node (lf 1138821) (lf 702645111867277336) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 112162668904506) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 1130514567882424352) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15638249640) (lf 7674728328156437577760) (lf 15638249640) (lf 15638249640))) (node (node (lf 1155211) (lf 819740902544556060) (lf 1155211) (lf 1155211)) (node (lf 127554691580040) (lf 819272) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709085573325) (lf 1130514569895690302) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 8781650092559614853200) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 954855486690852904) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309031) (lf 1080983765792981082) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348761) (lf 936823494652641288) (lf 53332287348761) (lf 53332287348761)) (lf 3424565)) (node (node (lf 85232590957989897410068490) (lf 954862083760619572) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 1103489670241091596) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 130851279847436) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3219847))) (node (node (node (lf 872488965) (lf 819738699897421848) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 12483067962) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436448837) (lf 1130496976098770982) (lf 5436448837) (lf 5436448837)) (node (lf 827469) (lf 7969876236634862157862) (lf 827469) (lf 827469))) (node (node (lf 6346382602072256233604) (lf 116558702215196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837764100167843978) (lf 112157300392012) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5704933395) (lf 1130531062973005892) (lf 5704933395) (lf 5704933395)) (lf 1720444884563640414)) (node (node (lf 117108525670533) (lf 92367433318440) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362526761) (lf 131949851967588) (lf 4362526761) (lf 4362526761)) (node (lf 1794139) (lf 93467615510536) (lf 1794139) (lf 1794139)) (lf 3260743)) (node (node (lf 1279039888305635340) (lf 126455917625396) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 112163408068740) (lf 1103486372243030036) (lf 112163408068740) (lf 112163408068740)) (node (lf 7181492323) (lf 8191237155624174780436) (lf 7181492323) (lf 7181492323)) (lf 10470121500))) (node (node (node (lf 11074183301) (lf 918817893981454360) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 116561118134336) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 1103512761730449446) (lf 5436465227) (lf 5436465227)) (node (lf 131957436039342) (lf 118760544075846) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695883) (lf 131951865233436) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 116555346903124) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 1130534361910591562) (lf 117112149942421) (lf 117112149942421)) (lf 3293449)) (node (node (lf 13745439023113) (lf 94565114118188) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 1103473177297993736) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 8560172030501967134728) (lf 15101305051) (lf 15101305051)) (lf 3359063)) (node (node (lf 4228128799) (lf 12214403126) (lf 4228128799) (lf 4228128799)) (node (lf 1035945575395639430) (lf 134701314785302) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777123) (lf 14496235542) (lf 131407277777123) (lf 131407277777123)) (lf 12483387450))) (node (node (node (lf 79791760533807327459983364) (lf 1008889887871205400) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 12885934144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 16443293766) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 7969885260326791331908) (lf 2007267) (lf 2007267))) (node (node (lf 14026940553) (lf 837761896781660200) (lf 14026940553) (lf 14026940553)) (node (lf 12550856883) (lf 126458199326806) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 76974940848136) (lf 119311441748167) (lf 119311441748167)) (lf 3162395)) (node (node (lf 119307817394325) (lf 1080958476085968940) (lf 119307817394325) (lf 119307817394325)) (node (lf 105565935583414) (lf 1103509461182251016) (lf 105565935583414) (lf 105565935583414)) (node (lf 105785658228184424664121374) (lf 936825693675896844) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3514795)) (node (node (lf 123705863938201) (lf 1080963973644107830) (lf 123705863938201) (lf 123705863938201)) (node (lf 57730333745221) (lf 1130491477735243802) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870067985174806694) (lf 1071984262045827094) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 14630871130)))) (node (node (node (node (lf 1138823) (lf 6715371531134182948888) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 8043744288718243676218) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1103473179177041956) (lf 120410282221763) (lf 120410282221763)) (node (lf 7181459499) (lf 8781587015776552484896) (lf 7181459499) (lf 7181459499))) (node (node (lf 1155085) (lf 8043618171436002656284) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 126452293746760) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556881) (lf 1130525565012131902) (lf 123709085556881) (lf 123709085556881)) (lf 7986798679)) (node (node (lf 86321931657363) (lf 8486484150990983086120) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307581975) (lf 15033204832) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 7010483398720960593928) (lf 48933972287513) (lf 48933972287513)) (lf 3277113)) (node (node (lf 120409073868947) (lf 117659824472116) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 1103500665357533196) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179345) (lf 936830091722407956) (lf 123710025179345) (lf 123710025179345)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 7084387477402337886232) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 126456320278586) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713566560397) (lf 1130507971215212582) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 7969930279830390702118) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046286980775231620) (lf 1008892085552283676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3020251173) (lf 1080976068272013388) (lf 3020251173) (lf 3020251173)) (node (lf 14295916739) (lf 1103496271203270726) (lf 14295916739) (lf 14295916739)) (lf 3195139)) (node (node (lf 7822122132367603810436) (lf 98967589650476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362510361) (lf 131956831289446) (lf 4362510361) (lf 4362510361)) (node (lf 1558297154224209946) (lf 114358336749576) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195211)) (node (node (lf 88521223397517) (lf 131953475846196) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687899719) (lf 1103496267847827476) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778806341) (lf 765696601867108374) (lf 6778806341) (lf 6778806341)) (lf 11543085063))) (node (node (node (lf 1105927) (lf 954846691000483864) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1008911876358930496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 1130507971483648042) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074449) (lf 118761215164496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 927837190414745734) (lf 774711499716657192) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16040452267) (lf 1080980466318524500) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 1130525566220091472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162383)) (node (node (lf 48930482233367) (lf 8855355984270085161004) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126004372998078618) (lf 1130507969201946632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305045) (lf 7674755336560062316552) (lf 15101305045) (lf 15101305045)) (lf 3359067)) (node (node (lf 4228112407) (lf 8855355989767643299894) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 2056214) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 972881979022753814) (lf 131407277777095) (lf 131407277777095)) (lf 1138760))) (node (node (node (lf 92918464454789) (lf 10201415704) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751782921) (lf 1008923970718318664) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092566125297862) (lf 16443375696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023651) (lf 8560226106682844512324) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 954855485617012776) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 123159932829786) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 7969624018563054534664) (lf 135804653068487) (lf 135804653068487)) (lf 3490077)) (node (node (lf 972865490711117960) (lf 11543756844) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1581121) (lf 134699569823756) (lf 1581121) (lf 1581121)) (node (lf 123710025162959) (lf 7010483400919983849484) (lf 123710025162959) (lf 123710025162959)) (lf 3359079)) (node (node (lf 106113677861009) (lf 12214845494) (lf 106113677861009) (lf 106113677861009)) (node (lf 48933703852041) (lf 1130507970409906202) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273498665) (lf 118757591285786) (lf 57731273498665) (lf 57731273498665)) (lf 9060565092))))))
set_option maxRecDepth 524288 in
private def p24551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a4169809304f21aac5c88bdf00c63bc475986651902039c22e80cb1f1a1b845ae86c105160a3c3888c23191a0af4109865d054a25cc322897c9de32f7c169809304f232242348f8d16ba0a2c7788c231e6e3d940de80fb1f162ed27c6c063006e038c0b08f889de309e41458f8d198f012c77848e39df2331a411c07b1ede094462e408580f63dbc128808518b91bb607d81011e6e2fea001c07500060522046c04d1d9d021664882d3012601ec7b782e100d61ab4344867517223cec1bc837d062a2f7c0428c890dda11a415e808d18462ff410b8f371eca06f400c830f048d02165ef806305a6024c3558eb30cca3204073845d010a2ff47c7810101961b8c36286ef02a2052427481650b0a168464240858d1219d479b8f65037a006401681f503f20c3c5da8085048e05645ae8c23050a208a376cbdf05a6024c3448675191211a40468bfd1e6e3d940de8019005a07d40fc830f176a0214123815916ba308c14288e2811b07840318101011a1bbc37686c503621b8c5da80cb01c2038c5ae817500960212046c1e100c605240a9815902c22ed45ae804b01ea0232376c6ed0dde1b0436286f90dc6064c065853901c2039c63e8c81013a3e5e23580de9e770b8479d4f939f06032a413c7910ddd208e41088230c82209a7c1c6ef1f031e443714ecd9dda052203dc2e11d9a3e0c10b8053012e3e040358c910d5a0de41be80df06fe0e2c18a84551eee3e4403d827904e2171c7c78bfd18ba2f7c169806302023e4c2f2808918f22d740b081490dde1bc436286c90dc61cdc06580eb00e632041e1846b072231f27c9c279191a0a240448b5c80f73e3c03d4c078dd6301c0f08bce8dd707640ee8bf080f7115418a86ab17fa31745ef810100f63be4236847918fa19946408c890c4614e458889210cba0a34646407b80c631e47c9828b051a2d7464681610b920fbc0a486eb0de21af436486d10e6e01ec7cac00707853e4e031821700d602245ae816102921bac35e871d068a0c041264f918122024c5fd4f8385c2025c7c086ad06f20df418a8ecd07163ddc7c182c507163d1c1bf8f8d1f1f2ff40ec8bde9f1b2ff46118bdf176a04047c54f47812e07147a34f8b80c60c1c0ac834502921c747c2c7950dd53e0e7c280491f053e2603a80cb1e933d243684f8789e205427c2c27905c2025c7c082c500d61ab41bc8ecd071602dc0fa80851f07308c1428b5c9d9b1ab47664f818d5a087c15c4f7f85ba3df6195837c9eab3d543844f7b8d1219f41958f609ef307640a44f77837e3d927bac069010d3dce3ca87089e771ab479d4f7180d202127b7c6ad058e3db6165809b05ba3dae10c82b89ed31ab40688ecd86f203c41c54cbb885a1aac77c843f087a333c65d8ce300ce11641c783dd1e7a33b423a85870b1616342748ecc9ecf1e543984f3d88b2019c0ee80cb0dbe1b8c35e86c50e8a1cd4247856d07811c0e3568f3c83df07bc0658f490e053d9635686ab1ec702640d24f618d5a0e2c1bb4f5f8d1219f4035832b11cd3d7612c8f5b8de21e143864f59829201d47abc6eb1eab1e5436842518d5a026c1284f53887a109a7a8c6cd0e1d3d3e1bc82e106553d3638780cb0d9a1b9a128c2dd05690926124801b04a13d2e10a82589e931e5436f4f4780a202da7a2c6ab08ca1184477cccf1df2335a473c6ad01b20df2471c6ab0d0e19f447788e5103a15cc2b788e311ce149c2824f438d5a3d06068837c9e7f01ac170821704dd022e034808a9e7b034479dc38b06f13ade0278eb69e7303bc0444f378d5a1aac79ac09903513cce344867d06553cc63568f2f85ca0de2796c3730cc619a423886588447088411186909e571a4c3594f2981060612793c18b03691c563cc87149e4b04ac78fc6951e3d3c8e0f2838a9e431a7c1df84f29e3f0bbc1874f1d86f203742c44f1b9e2a166278cc69d0d753c5e2cb8f158e9a1e643b84f138d2612ec2928567025a1382788c69305e204cc1874f0f8966134a3c6c78d0ce13c3637e874f8f261d3a785c0f907153c263b387770e511d7e3a5879d0ebd3c1e279874b0eaf1e743ab47178dfa12be3c9871685630b7415844a5894a034c2574f058a223c0e25884d09e03086c10c83629dff0d7c1b18efd8136086416e82b29df715841044ec787363b1a77cc09d08e60e6c2154ef78d2a0c321f3cef71ac60f9c6ad4ef79de635941f58d5886c71ab41b14ef581a60822779c3fd07ca3572778c06901ea05d40434eef8e6e3bb63c286f09dd70bc41864ee981ae036c01945038d46140c036847307a93b9e036847307a53b6e03480f91db53b9623e80de9dc715842274ee18cfe1a2c2824edf88ae124a76ec0f500d23b6e0bd80869db305dc29a4ed78ac2114a76ac0cf04193b4e2d1846f09593b463568a469d9f01a414880889d9b0f042478ecb8e621e543a24ec9824208f40194ec7813a11cc21145098a121a042814ec58d5e16ca761c5a70d653b062ce86b29d7f141428186a31d793ac604e83951d613af62368ebb80da0e4c1ea4eb988da12b275bc0691d6b03dc0444eb38b4611bc2c34eb1887611ac2114eaf88da0f4a756c6870cf23aae2b486b29d53087c15847798f321de2753c6870cf23a962b086b29d4709a4195479b8f3a1e6a750c10f03453a7e25f84c100653a7610f82db04ed2ad6243848b1569) (q (ReplayFast.packedGroup 6 0x18479d46cf8d9e333c22f8cd69f9f1b7c0654fcd8d92325a7e5cc8d1947177c63c4c3f99460b5c16c8c3e9947316416a8ca291c7238c66a4fc98122310c5c5803d035e02927a6cf4d04b529763cc878b8f1619c2500c219059527ae35586ad13d60d9c1b58a2c939f1aac35689cf14ba0db45004f5989d216342c24f4585a231c22f6c5ed0cb11b5e16c8c6c801b171c138400380c2000c3b6870f04b200340028f588007018436b86f3000511a62348f449f033e0412e49eb8d561ab44f5836913893f1e638831f17bd3efe4e98a049ed71ab46118c5d01363daa7dac24d04320b1a39dc72d0e753bc677880ca9f6731741a58c7097f3026c5be4ba780c2038c05180770e4b1b4c36e4247861a2ff412387250d1219f47bb8f6f0651091e1238ba71845091e5fe809917f209e433a86ab0d121ab47df8fb51f66091a7dfc0990d561ab400c81a8974f0a145fc4b7d8d5a3efa392cb7d17fa01bc5c2817c834b1e64392416781321aac35681a50d5e3cdc08381d1013e059a5becbfd01321abc35586ad170a06940e8809f10fe059e5be8ba702ce2f4a7e2c2e106f13f0e344867d064d3f0610185b29f7f087c16d82b89f7b3ef408a811911693ef642f811b102d0e1e0f283869f6f1db43654f4981963d2403b4fad803201240e881a6861b0c344e98fb110552ffe35786750d0e3eb2186c9f9061a2fe433a86ab0d121ab47de8bff01323ecc7db4fbd84f23d845fe86750d122e1479b8f77061e00b400c8f6f048d0c3633a8689061a3ede5fc833313753b4629e879f0ec31e643b0474d8f321d325fcc935057f0afc6388bf91f6e1a2433e832897f31a2433e832913a70dfc35689d317f23b427dbc38510571ab44154faf84ca0c9a7d6c52309c120ae4e98a04857f0afc5fe8fad0d561ab404c8b851e6e06941bc802d07160ae47bb81f5058e20ac5ef8159176929ce7d68fae93f709a419349d393a60d9c1b68a7293a727ec1b489d29f5f1ab41bc4bf986d6272215fc2bf17f23b44344867d0d5a0e141948a0513920dac6384fa783fa0e22796c49d0cc92fe65fe8fad0d5a1f543558b85034a0de45ef8bb5071605640fa8842857f0aec344867d0d5a3ebc1288fad057e3edc195837904d21b047d38c5d0caa0af4796828d18450afe15d8faf04a22fec15f8bf89f771a6c2b886ba97f33ebc5fc8fad0d1219f4356837d06f20cac134828d1e5a19543604faf9f5e31c27dccc9708c6328a7dbc6ad1f5a0df27d7c3651f5e0db41b3838514e53ed60168f369f670c3c08381a89f630d941c24faf86ca3ebc1b486890cfa0ca41c289d29f5f1a2433e832913f53eb617286c09f4f3e9c5c84fab85da0db41a74f4781e23d1a5bec15b02ae2eac7bb8b7c9f531cac39787690a793e9e7bb838a9f4b0b94238865f0cad23a631588e89f472fec3118c028e0703d43814f958d563acc23e86690cad3e1e342867d0cb2195c30785f49d9b11c406f4bf788fa161a376c06318d6318c37681e11f0d2ea60778a3a970b041c79b4b81970a2ea45be81ad17012ea60d981af17512e165d58bf703622e125e7cf95179e074c5e946479d9a0194372870d0196191c12f4fa18d56319477c8c62976308542e7825e96b32f6c5d88b591f3f055c0a447058e0a1b4e3c886d29f3b188c6244f9b80c6032c7c181509f331aac27484f10b16314a391c79d0e453e560ea81d917ed3e3662485cf19791b6e3cb86da9f033e043854f7f83fa0e2a7beceb307153d4e3208b0e9de31b7c3ca86d89477025c02480b691971ab4520864114751ce635686ab161a28f40c588ca8e131abc024804b039d1b2623586c88d9f118c2338cbc8d9b1cec06586cf0dd11af6384870f0d7a1b3436887391de11b163628f438dc6032a79dc0cb0dbe1b8c35e86c50da21cd4778cf9500f1257606583c30dc6239e3c887348d93025c3558f528d83239c06086c1192201ec61d82d700ca09e45ef8ef118ba08544ae8b5d01d2304c7bb831b17fa0964080870d0d921bc44bec1610291257603d8c3b19221b047788c5d042a2f7c47380e101820b5c032827900d201247bd831b1eee09645fe870d02021b24378814902a6021a473c6c1012e01ec61d8c9112fa239c4ae4f338d5a1a2433e8f7c9de31ab4344867d1efd25f6356809101262ff462e8f3705ba25ce01682b892bb2f7c15282d700ca09e406586e30d8a1c2c18d894580ca1ab412c8f4b041e317416e82b891cf25147c788239eee304a360cc91054a01ec61d82d700ca1ab43558f6f172209440478c5d0d820ddc41188e701960df406e894518262f7c7c781e11eca32240fe8586928b07545ef48e785ae019413c86e30d8a1c2c4b98f4a90471b044738f430d5a0ddc7b7825118ba2e4403d8c3b1922039407380e3182632045ae837d01ba208c4a282910cc632342e58b411676190459f49459722308c15e895d18f2173c4a2897386362f7a4aecb910d5e1aac77c8ebd18fa31d42288623086a2572411c6af0d561a1433e85f30bee183c77c8eb90952080c228804f010d1b0603d8f32854b1aac2318467042731f4042cef918f101ee64886af0d5a1aac170807b104602141bc838b17222f7c7c781e11eca06f464481f503fa2ed4759858702b2320423a8c7d089e188c2198856810b3244411808500f63dbc17086ad1e760de41be837f062a) (ReplayFast.packedGroup 6 0x3be434285f7148218fc5258665032311ac0c848cf80c20fa404e86ab0ae615bc1e0848f071a10b42144493800a235424988c997f201ec62f449391aa317424982dd18e1124e62e800519223f5c5c584930e730b5c61d44938d56027435682b9006210a4216842b08d6086415a82bb0cfa3be434285f708d20774048806101961b7c3ca86d90e8a23645c3843f016a1994467856f11921ce42498c4d0b9e3302464c6410c86232c0c588c891ab2e647eb809d0d56235406e842b00620b343568b3d056e2884518c0eb14221b246404a218576001433e86ab1fae3be434285f7013a10ac1ca842708d20774356868719221ad446786c9171a291c520863f14961274518856d0a1628825c6c09100c2032c36f87950db202743558427085a062c0548b90919f1abc35684530cca02d4467818b148e290431f8a4a967b3f5c04e86ab11aa0374215838d084e10b416680051fba31b47f48b3d01c62e3246acfd7171623545cccbf918b92e2e04e86ad01c2038c0758b8d0572008c06f846b190123560028365187e19f43558fd71df21a142fb809d08d2077404880610d5a032c36f87950db22e6c35a8b3d056a0ae40188219085610a423588d50316291c520863f0cca292a46cc037014d235621682bb00c2032c36f87950db219f434285f701522e1c05a8665119f236446a863f119d2e1e5ce8b8b17322e1c1f485cf04f63cea59ec6b5000a11a404881dd06ca30fc03080cb0dce1db43c3867d0d563f5c77c86850bee3f7461b85cf167a18a43254b9b813a024435586ad18da0ad415c82bb006208642148c35085a32ec01d80a717452e5604e84770d5610ac0128a199736195a00fc45700c20e4400f48ad80c2007e1f483c2800b0014644401180c21ab45be82b918a6086416a8fe3185d00160088005059a037406a853903ba007c04886ab18fa3be421386c9087610ac1c68a111432197c24e88ad172a329c1fd8cca972b0fbc1f18cb69433194c2e38c790d8b018423286c5054528460718b908547018439a83c307c631d2008c005059a037406a85390d5631f477c8010800b14e400284710cae31f40c8c6ab0321001600f86af0d560a8c002809d1df2109c2158025072a037c22980f10b5e31e44568a0b87d20f8c65648ad8d5a28442b78a0a800b0a8c32c8657000a14e464b86690bc23cca151c53908ee31f2002c5390d560014238865718fa064604e842b004a2e6a055c6ad01360ae40118b94800b1aac05582d1000a027477c84770023109c215842d071a004463c400581560b4429c81dd003e02440308fe119a20404075845b01961b7c37086e30f2a1e5c3c886d10e8a1be438887350e16064400286570cb2196c2e3800d197a17b4624831f042a097a002ccd108b603ac06b80db01a611ec65e83e9000a286415140ab8a72077404886ab015622b404e8477004a10aa5cdc6ab013a3fcc2134b958d5a026c15a82b901be08647f840119fd23202006c45b01d601841f484950ada0f1a002c061041e00440028215078601e40068c48943306ac35782bb143202dc05e805508952866668845b0d5e1ab42278b9b014228642b7848e915b14e40ee809101563fbc7d08fe7182d02ae3568cd118ca116c04d8b7d05723f9410782191851007e644801f0156063e1728c70815702ac23886ab0cae3f5c04e84270856128401280de8157007c04886af0d563f5c04e8477084e10ac216838d072a114c04f80ab059a0b945ca8f3d1fbd02ae7eb809d0d5611dc21386af08560e54229838d004a10b47f78ef90a72063c0c6865901be171c07880ab181e31e44568c80981f303c7d08c6717b611941f48fd49faf14e463e401f8a721aac356834b1fda008c00f802501b2036c15c8fd6915b062c1f48fe9054222b27f9c4a101bd3fb629c818d01221ab41a58fed1fba026c5be82df056a0ae410782191fde32f4614846d01be3fc607982ca9fdf1ab404d82df057200c43558477085530a60308cbd19a23124614847b01d6116c16a827b0cb2171c7a64fed869614e40c5818d0122018435583bd08ca305c7f3848101f211c47f58c65171a027421380e3006e037c21680a5059a3bc27f3c4650a72024435786ab1fca027423b8427085610b4018838d072a114c7f380f11fd2037c16f8c669fcb01843568c6519a2026c5be82df01d63f9260bc3bd182e31747f5c4710d0a19f404d8b7d05be195c32c865f0be9305e232853901221abc35586ad182e027423b8427085610b4018838d072a114c04f8fe71fd22e3416f82b89fd3024479ec0eb07d23cf27f3c6ad059a0ae462e4c1780c21ab460b8c6519a203a404d8b7d05be3f9615c83e91892086416a8c291fc7032c13d803b0dc61b4c03c4fd18bda31e2577c6870cfa0ef428586ab18be2f6c6358c6d09e21ad45774fcd8d5a3f425cacc9f19322e5429c8fcc971b31ac5c68c670a721b2463244199fa61062374c6e9019510563118fd308293f865f8853917d123be35588ee9fbf1aac64a8c9f1df214e464b4fdd9f4214e46354fdb885a123a7ecc15702953e8e030801b006a3f62604c2471f46302220cc62308311b5e16886d6801b09e40064fd980f209e41384fd7885631927eac06102b613c40a58eef078d226e0d7889a882b0a9c31d84149fa70b441a5800f0022065c20882a89fa313c435a8a209e77))) (q (ReplayFast.packedGroup 6 0x3b2c24a442188ce0ef435586df0dc61e543c887450e6a123c1e083c7085a0e342108f8c8bdb001423c8c79000a11bc6408085000a11f4362800508fa11bc3328c910bda0b4c23a847908aa024403086850cfa1ab42fb8c7d0c46226c065818d1086291c3218a4291371b8c3c887350322007a2f6c00508fa0214464800508fa11bc3328c9108ea11e422a86850cfa17dc2f6818d0322210e35688cb147917b639c8b8c810b001404282d181d203ac151c6ab18263acc640408585460b44042446389021174477840b85c6102a042c6ab01090b4616880050546233c22c82e688172e6c32b42e7813a1aac23a842b072a0d2c64086c91d661abc0c481cd0d5a31d45c88c1307c6226a168c6ab000a0a8c23a85870b1613a404e842b072a0e34213842d1df2233c16881db0122018406586df0dc61e543c887450e6a31e40308a4b07820fb41f18cb10b3e32b2151c2a318f90aa617185ec8547001446782a3054e1aac22a858706961ab423184570816103c50982e719220b8c15442e78d5611542c3858b06ca1aac344867d0d5a31e427c832f13a628141c482031d66210c5f6816319b50aa632b8659093a33042ef8668854f117c63e42a3919e0b440ed80050122018435580cb0dc21b8c3cb87910df21c4439f86ef054e0a8c1738cbd08f22fa42c5810109d213e40a5816319a50a8e15388cf05a202440ed806101961b8c3c886ef000a1aac5ce858b09d230bc61a8c1705520a8c5f44c3585c63f42617c6ab173a162c2748061199e2fd427c81010296058c67542a98d5600145ce85870b1a162c27488cf05a202440ed806101961b8c3c886ef0dc21e5c38886df0f2a1d141a586ad182e0854154840d05462fd461486530cb63b7c5f6849d142d30a603085c71e9a0a0c7e542a383b602441514b9d88f211f4667441587da0fa4669859f19a10a9e46782d10122076c03080cb0dc21e5c37c87110e7e0a9c63e82e786960b440ed809108290a9e17382a718f92e6e32c85e10cd10a9e46782d10122076c03080cb0dc61e4439a86e10f2e1c4437c80050d563f4c15380dd05c6162c2c384e907820fb41f48b9a85cf31f446782d10122076c03080cb0dc61e4439a86e10f2e1c4437c86df0f2a1d141a5829b06ca00143558fd318522c8c5ce858b0b0e0b9c27483c107920fbc1f685c70ca632042cf865f19d10a9e03588cf05a202440ed806101961b8c3c887350dc21e5c38886f90dbe1e543a286d10696001435586ad1fa62e741f4801f14960f042e3842d081a10cc2748fa30faa0a9c2c582bb01a611f405d8ba29853018435583e914960f0420684e90552162c10a847d18b12e7603086ab1646162c2c384e907820f241f685c70cb22e6e671859f19d52c8e237847d19c5292e03086ab07d20f047ac848e919f076c00280910d56292c77c88cf18ba3fbc63c84671921233e35584750b1613a404e842b072a0e3477c836500c2233c5be8fef187e032c37187910e6a324463c806107820f241f185cf1885233e35584750b0e163404e842b072a0e34213842d081201847d08c61119e0f8c39887350f2a1e443a286e3091e032c63382cd172a1b5a525cb231496118c63e4a4b9732292a467c0610d56162c2c384e907820fb41f488ce94972c8c0028a4b173600140ed82d90122018406586e30f221bbc5ce8c1780c21aac623847917b2162c08084e909f2052c0b18c50973b0b6403080cb0dc61e4437783650d562e7406e858b09d231e4607c4f900c23f1c6428bdf02c6053a5cec09b0d5e1aac35682b50572008c10c82cb18f211e42c5858701be02ac27c80f10b652e6e16c81db171b31f40488b8718752e2e628859f18992e1e1c8806101961b8c3c887350d56173c00f83c909d2162c2378c80967b01842e7827b1e99292e16c809103b6018406586e30f221cd43558c65186e2cf4631847914962f6a59ec0610d560e442e783c9003e13a4633846f0b152c8e00288d51921292e2c58101063e13a47cd48d5973211f451888d51482288462e4a41948232f463184571fd63302520c3bd08be11646328feb19a128c616a8c3a91ab076c048806101961b8c3c8873511aa31e4355847d0b1613a40ed8091144230dc1518bda94430b7c32b86590bbe02ac33448d58d5611f42c584e90b0e0184249839107920f042e383ed07d2196416f88cf98ce167c6344493877a31947f58fe485470404006c31f1f3500166448493000a003415186c580f631c2326c09d00c21aac1f4825f0c7e193212fc3e9013a0184355825e8c9b1254248856d085a0f041c6842888d318fc55242a38696324435a86ad1499097e45683c7071a15b47ed8428801b3f5c51880051fae0034648809d0d5603742158395071a0b3477c81dd012231e436281918b9e30ea006cfd71462124c00288d519220b4c3558fd71df2027423481dd0122018406586df0dc61e543c886d90e8a1c2c63c8191001a097c3648eb108d6109c215842d004a0e3406f82a301f2173c7e48c0c801b11a404881dd19220b4c03080cb0dce1db43c386e30f221cd436f87950e8a30ec2e7800d0c5219320c8c70b0e6a0274355856f119e097c758846b0322109c2158025071a037c151849f0c8a190c591425f85a601843568c4d193208542e7837d062a097a46ac0051fae124c1a58c910d6a1ab4523867d0d56) (q (ReplayFast.packedGroup 6 0x1aac356810518f200ec5108c5d1f66124a082cc7103b6004464083bd1fd602160a88c5c8023001435586890cfa1ab4240801108aa116422e845708b623bc2318843020a3be464b8c49010a2352082c45d08b2115c4778455000a1aac3568c95197a02742158fef18ba0e541a58ca707ea2822042c32f17d20d2c18f89c480771aac1094011802200ec042807b192231e439c84810cca02440c48061187604147c780ca820b018435686e10dc61e5c3c8873f0e16041462e809b05ba0ae41be8f6b041e0c5413d8258820b1aac77c8c7d000a024431184171622121c5444085890200ec3328011000a024403086ab18e231e4648808503b60b6404d8b7d019630ec37187910dde06340cb8c890d6a04140ca41978d56162c2748c0e832b076c048806105b2032c373876d0f0e1b943c2876b000a1ad42bb864b091615e20c6c09b16fa30ec14d82d903b6001404880610d561ab406e847905723dac644820f04f61ad47a68105962a18fc58b403b8022120401d810398f211ec421403b8022120431e80050122018435586ad18e231e40ed8ef908f6288463e82a918ba3ecc61d8a31042a289c5168c29019618943298a250dc219a434c87970bf2174437c8781032e1e6408281030f15004624080050d561a1433e83bd00761994008807b192217dc35e8c3b0b9e3d4c5854011890200ec332800500222fe4042401180760044002809100c230fc0c680cb03b631c20c6c6ab0dc61e4439a818d09d2162c0b1c3bd0cfa1a142fb86ab18e230ec6488c890d6a173c587403b80220fa41de8481000a1aac205803b05ca3e1c481827f187500ee240801108161aac01d81db11c6162c2c384e90b1a292a01dc03b02a302440308f4501961b843cb86f9053600147d9819702022f7a01dcc7118ba3fbc16f88d502c63222008c481000a00445fc803b00f61994042c6ab0d5a3ecc6488a27145a1904514403b88fa1bac23b847d00222fe406e83e9077a001403086ab0cfa1ab4343803b06fa0c54285808502a2063c57582a1143d05461f4809100c2032c37187910e6a1bbc0a8818f97363222042c3bd18d631945ed83910dda13c437a873b078100ee23b847d0022034c06e80db01ae0fa4002809100c200ec7a280cb0dbe1b8404287950f2e171c36887450df219547d1865b092a1244216818f19aa327c219834b174206540d580b8831f1b8c3c8873507d2001403086ab115a325c1c88b8d078100ee5cc801187d20ef400286ab0d0a19f400885f70e7200ec0ed81dd192231c461d8c89031e173c23a8b0b0c4631f235ec6ab162e2c443228b0c831f03740308c3b1ed6063c2e7827b0d7900ee008873901ba024403086ad019600ec37187910e162cf41be8c91062a2ec461d4b3d80221ce401d829b000a0ef433e86850bee1aac3568c3b1f6632442e78a24928b31c45c58c908e731ce4648403b81ba00440488c3b1ed632441088b3c802311f4375847d191200ec00882cf18750046008809100c2032c37187910e160374356837d062a035c61d827f128900ee23b83e901ba018461d8c7d1ed60e4401d827b00f21b443ca873107822e6e2788bde831f0374356837d062a035c61d8f6b04f62512008c47d01ba035c1f4800501221aac3568b9b193e00440c74b9b88ee0374638816387d2001404880610d5628c406586df010a058c3ca85c70e8a195432d8495171b15c45464b8b8d561ab41a586b51459063e0c78c6a82a30f04007839102a22fa251ec6ab0d5a28b45118571143d238e0ed81dd193d22b600286ab0d5a058c1a585711459021637187910e6a1b843cb86f9003e22b40428c968d8b3e0406545ed859e3d2a2bcc6ab1519124e3108a26884f0274213418d80c20fa40c6445b8d56116c22b88e285a31ad42bc418f869628220c6c3bd07820f1c1c6839114263e3466b416380c21b8437187970f221be439a83c1010b076c0028091001e0e440cb834b0925001600282d1000a1ab42f68085031e0b8403d83790cb217847ca838a810b1b143558005010a32047598f7a810b28f431e818d010a1aac64a81631df23ee251ec6c5000a063c640889b99220b9435683790d563df2362c5ed010a226c36284810815226e35580050bda162c274889b1922117439c8091031230ec7c78bdf02020c6c7cd4163987e063400286ab0bda162c27480850122018464a84f917c6327408081d902c623260658f830295226e2f68481031a063c421c2e50cae1964210cca30cd1063e0428c70831b17b4042818d031e1b120c8c0cb0dbe1b8c3ca87910da21cd403b80070781063e1de86ab000a161c2c5867d0d0e0b8c32b86590bc228f4334418d831a17b4002809100c2063c648846711961ce439a87910dc60644065418f8bda0634042818f077a1a1433e86570cb217d432f8c808323074c151418d8d5600142f685870b1a162c274808500c20fa40c686c505c6210a0c6c3e908b21aac00285ed0b0e16342c584e9010a02440308a4b19221ce40c8818d0196226c21041918cfa0ef434285f703222322525c3e900c2063c4214a3d8b3e141a421c4590cae196432d85c71085232e23383bd0d56162c274858700c2232c1c6839114263e3420a83c694271aac502c09d0855233e7af80de9197119c355858b09d2161c03083c107920fb42e78b8a9193119c4658843878e) (ReplayFast.packedGroup 6 0x2647b281fb0d561ab40d48021020e0b9c16f80fb1462018410a858b09d20a9461b8bd9175e3124049815702961bc43c286e507b6032a152c06f0d56004416880990d5a06a4010802f054a0f5463c42a580de1aac00882d1013207ec35681a9020e28c415243db8d1219f41978005048e1aac22b840f1902084c7598388854b3f1c5ef8bb51f96055c1418002842b30ec037801105a202647b281fb0d561ab40d48021020e0b9c16f80fb005e28c463e8c791f8e2f7c15280951f36085427483da85cf196432b80df084202163578084842b3174152821518510b460028c03000a30045108bfb0c42091a008c06f0d5e1aac356825f01323d940d48021020e004420582e301be021607c80f303a1004603783bd04be0b3c0fd86890cfa0cbc00882df010a31f2167c6ab0cfa1a1c0ef81d7003e2f4c2c58587054f168428341fb81d2208c50840858722117c04a8a310d561ab404c81a9020e03ec03080cb0dc21b8c3cb87910d7e1bbc62e808502a32f645d78f991fb1021635586ad013206a408380fb00c2085400980391769004635586ad013206a4083802f003200847b283bd0d0a19f434386590cae037c2e385f501c2197c008858b0b0e141c5ff81fb0a4e0ee40b38a0b041d0046518801f18fa117c0088c8080df11ec63c86ad01ba035c355825f035200b415c80a9020e11f400f847101b601bc0a885c7010902a67a28c5c810b02a4640406f88e2320463e839108aa28c423e801f08e2021403086ad01ba035c355825f035200b415c80fb020e01bc04980cb0dc61e4439a83e9031e0f0212fc00517f9083e356883710a20db44204195800a30220c6c0dd01ae001412386ab0d5a11bc5918475180a33440d48623005a0ae4633410588aa0014123806100de024c06586e30f221bbc082862318922fa40b18bbc820b01845fa8bcd02c63162037c45501ba035c030806f00e230dc5ed8095063e032c7c18b5881530fa4075845501ba035c030801100e22fa45de80930072055c7a4400d8d5a037406b86ab035200b415c810701f6001412386890cfa0cbc00684750152077c5fa8be90c462f6a054c6d701d61154002824700c202a40c6809301961b8c3c886ef020a01842e78bf5179a058e18f8f9e81530ef433e86850bee03ac22a80dd01ae01840088cd7189201c45f48bbd042a024c0b1400d8d1219f419783bd0d0a17dc35680dd01ae1aac0d4802d05721b5c08380fb005e3d940d583e901d6120422a8005048e0184343801f08fe142c214842d032a0034577809301961b7c3ca86d90e8a1244247858d0b2628f414f80a9041e18fc60e8f771745083e3558b0f0ae22ba20cac01f077a19f434285f70dae01846768c6b18a62fc45e280930b9e08540b1c31f02ae191c4fa400d8dae0fa40758005048e01840b1818d0126032c36f86e30f2a1e443a28735091e19342b68bf5001a31620c6cc6d0b9e30da0b1c3bd0cfa1a142fb86d701d601840c6809302c506366368c3717b61ad418f89f482c7032c36f86e30f2a1e443a2873504bd0546344867d065209da039cf670da101c600286ab0d5a300c63289730351007e0ef81e317e1004603080950d9a007a002c6ab000a004407080eb00e2284464080970d9231f40558c910d82054463c846d031a31743118073124102ae1728471119d01c600880eb01d20014055807105462514644407380e62a22038c005002203ac0558c8101d21aac50882a318e2324462e809719122df435a81630ff231e423681951d7a31d41ec8a8d161201c41fc83ab10da32142928ace832b1aac0088c710156324407580e90546322435a80051902284404b8c5d16fa058c63c8195124a11b460980e10d0a19f42f9860f095a12a454685a9088a32141fc8c74832b004400286ab00e62a32055c00518e2083c0ca8471002203ac0558c7106961ab400286ab01c2284404b87d301be0b8c7e14195802202160758c80802302140cb8195010a18f41728011172a226c152cc7d08c23222008c011190106560428195032d0a867e1820f870a084a0cac08508aa0044640819505c63f445ca82a6832b31c40088c81032a021400286ab0d1219f4107803b08c232247598389065e084e4f589ce841f0214008845f08ca31f41738c88832b02140ca8197854a32420cac08518ba11547f78a21148102ae6408c5d05be02aa082cf9d18b1021600880050d5632040428105192201ec3608c3b02a231e401d846d031a3174311827f1241063616e80aa82a301ec61d86c119221aac342867d0d5a0ef42e785f71616289448f827b02a20a6c311829f18fa25a436482c682a3317416e8f6a820b02140088c8101220184356863d08e23e941728c8d01560df432c8c5d062a171c0828fd11876226c14182cf19120774362410585ca2e5463e84710cb2171c7d28c8d00c20fbc1c883c317be1cc43ca816105121b4403e408580223204002809100c231c40ed810519220b6406586e10dc61b9437387970f221e143b686f90e221cfc377876b0f0e021463c803b02a22fe420c8c5c82a311b40368c7119220b640ed80051876065c644894505a21ad462e84e90aee02ac2c680d11d72196c32585c707b1021663881db012201840828c9105b2032c37187910e6a00440028085192232040b1846f119502165fc8084820b00446408471000a)))) (q (q (ReplayFast.packedGroup 6 0x3a72002c00516e9076e0028b70835700145b641a9800a2da20cbc00516cd06560028b62831f00145aa418d800a2d3a0b3c005169505560028b5281f700145af40c5800a2de205dc04901de3dd2055c031049d02a62d08208810b161c2c484c30aa5000e18d800280df09fc69e40458e5a1d0a020c6d90f2a1bda008cc7d18e201041c280451eee0624344867d06520c340088bf917be024c07a86ab0d5a02640d480210d5e01bc18c82e30176037c238844e802301040c486890cfa0ca41868385008a024c35586ad013206a400c8f770d5e1a1c00880bb089e3acc76d850517be322464284ed13cd011663880a904f20104049804505162f7c79b80fb020e077c6098c23176a0c64055404580821a2433e8329070a02a4049804503120c3404280c501321abc33a86ab0d121ab47b281a9005a041c0e8830f016a093a054c0930082031403480990d5e1aac3568f650352041c79c81d0808b0e24344867d065e025413c8189057e084c20880a914622f7c04c86ab0d5a06a407d810702aa30346058bab063e0844022825900263edc38741558d561ab404c81a9020e077c51880a918762ed46118fc704223d74082c0fd02aa0522065c02f00320ee205dc0bb042502160428212811301a404440c58096026435786ab0d5a3eb2055c3811f15021620680ab0632021205dc40d010b02144e640ab97b22f4c1c08317139902a6031806517b101065fe8c71008207940628bf90d5602ec1a580ab01260a3c63e80a91d6619a406586ad191a01bc64882a30cba290a065c2e31f2902a61a58c890a7202a2055c041018a2fe4344867d070a0ca40c682e300d61a2433e8329042609d42f08f95015631f205dcb99018902a635586ad145501066388c7d071203145fc86890cfa0104194818c810f085c1254041818a024c0ed8bf901523e4403582e3031e059c2388657020a31741a581971d6a0a2c16280cb032a021c0208c1301ca2e42043c0f70176021a0cac45f18f1032e0338c78817703dc35786ab0cfa1a1c04b8a3b0176072c24e81790329010606586df0f2a1b646098c23172206bc02082bd0145065e35786ab0d5a012c0248709009e2e04228889f1142103444e410585c611c407b8bf900d6041404b80de82cf0314171838917f201ac20580d708fa059c08241958a0e16120c7c47b055103165fe80c518e1040e16f8658818b31f40628c91070a1a2433e8327020618744e94085810a0da44f1418d8d5a01bc7d98fbe8207187441540c598fa040c04d82df0d5a0ad415c821905960634078802301be11f4062400d88f611c4342867d0cd200320c6cc7d0206026c16f86ad056a0ae410c82cb004600140c6847d01be03bc5ae418d8712059e00286af0d561ab45ae8c13191203bc29c80df08e216bc640859314b6288c1b48b0082c7183c044415181ea3dd2082c6af039a31741a586ab0d5a304c5c88c89035e14e444f4103987631741a586890cfa1ab41938317139503166448539054102ae29c8c88812700145ae40858d561ab44e489c5081a270a03dc46f01bd01c62788aae80773bc40534011862e004200fc89106d62262008c31917b100362fa8654800b001401d801f0019001601d800d00f6004404c82e100d63d943568379071607e406f847d000a2f7c0f08c88802300ec5fc80050d562f3c6038011032900ee00686ab0d5a021404e825f035200bc21580dd1e65001600680050076007e00f807a8077001404e86ab0d5a097c0d4802f0856037401d4005820a003404286ad05c20de45fc807104be02647b28b85035601ec1c58f7703f202ac5ef80c5001a00141238bb518ba2e440818c810072055c14e83e9174d01c600680850d5a0b841bc806b00c21aac12f80991eca06a407d838b03f2037c22a81510196024c04a807082a3003435682e106fa0c5403086e30f221bbc4be8bde820b07ec12f4085800a091c006803b05ba0b94037403b9e6600360068c70802311f4759840a801b00440068bf9003e102401d86ab1df2027433e86ad0d0e097c7b281a9005e041c215842908d611d428581ab000a091c6448bdf031e2ed462e8c9119021ad47e6803902ae024c1f4829f174e259c05a8b90803f01ac23b82e31432102a006c011081200ec008801f0d563be404e86890cfa1ab4343825f03520cbc017842b001a11ac23a8bed189a338c66f850b063e1ad427889e8803f001423b8a13005e3cdc5fe40118022007c5fc800500de091a00fc2a5003e00ec0088c3f04be065c04a86ab0d5a02640d4810701f607ec03080cb0dc61e44377806117be2ed40b18c3a803f00440028247003e2fe4037cc7d18ba188c648401f877a004412f806f003e0b3c006818c80df004461f825f0d561ab404c81a9020e03ec01686890cfa0cbc0fd83bd0d9e1a1c03780850b16161c28385a10b3e149c0b3820f07d210546718c4d012a2e1a042c011187e097c04c81fb0d561ab40d4802d01f6041c03783bd0d9e018408280cb0dc61e443778151002230fc12f86ab0d5a02640d480fb03f60ef43678084820b1a1c33e83bd0a161a142fb809519ae2fa466a8f8d09e21fc2042cc7d1f8e2f7c0c780951f3501be35680dd05720412008c0050d561ab40378011042a01ac20582e30552300404c8f650352037c0838084842b0854152c1df17bd0856037801105a2) (q (ReplayFast.packedGroup 6 0x1eac08c87ae8f93045c08a87c8955f1ab43594a898d4e296e261830f0f22142a525c56f0a75290605a82c6947b0aa451dc175071528c63118e32945b1f3c08d87b69457372c18d8e22945328a46bb842f1ae528a621984351bcd289e2148012941715845054a258f361ae250cc09d012e00ac00b8a189447108423184d0944315a42274a1f8c7a1ae250cc3b908a128462af85230ee9282e04e8097093a113a504c51d1e1d27d604e80990ab227d2270c4e10ea927d625e8312939f00dc03a48018bae1a423dec09701360b1a3ddc09701360b1c3dd87bd0c7220023ddc62b0c5e1eea164c23f059106b604b8099139e06b46d281b11afd273e4e78df893d712b422749e9804e005c34a86930285278e7008e13035e36624e9c09d0132130c18947a1812e02642b181f7039915362a687a0939f368c0d98d7a835b06b40d78d6c939b0b6c10f8270921f245c48783a911fd089e25d82cf0a0a141c23c8eba844b0894113869093931d843b88598938b085c14682708203040446449c3825e0aa24bec97d0b1e165470d497d9d06164c70c497386b206824b4c6990d71259e23d825e928b00bc4678e9f027d24966a1827f1c61247e07a804d1ee11d9e26187669207236406f809906c501ce03983c091df01b428448e380ae050246cc09b05ba037a464c0631191235602d8032919f16e43528690919702b4163479188e61e42456c1d51f26053a450c569016a074244fc9bf11e218244d9489d8f361ada44dc20307150e1e41b850f0ae222441b2874d070d226618c8dcc912312c428784d2906f12c441b48518962143c2b88f1b09a5210e2cc8841892a1e8a41bc50f1f76134c3a787a0905704ac15a482382660ad23fcc55f0d651fc62af82ce8fa7130c1ae479d820e06823ccc6ab0f2f1574359479585ba0dea3c9c4bd059d1e461cd830c877701641db43b3876600741dd43b580aa10fc1ca83b48f1f15bc2cc478d8ab212f41b0478b85e20d8a2a1c5730a851e2625e82be8f0f0da41a847858d561aca2cdc0b50b351e0e17882b48eff1a9c285477b85de1db23bbc4bb05a11dd625d83608edb1a9c19447278e9e1c9a3b5c6a70a4a14123b3c19d06b914fe2b7853e8ebb0b741bc475b847e1b8a2cdc1d108a60794240859a8ea712f418747458ce61aca3a1c13906211cfe09683608e73046c0dc473586a61cc639186fa8e5f0bac1a9472d84320aca0dbc1eb036d0e1e3b883870b311cae23784a301bd150625985408e430b741ac837c8e3f025c07880de8e37156c189471180aa02e2387c427140a0e5476b46df81f21b7a386c2d91b1d041607c807a814700fc03180e5014604147c286d8814706cc051470b8ac60742039c07300ed1c263848e5707f23932384c3e307da3942383c049017116062c084c3061d1c1606980d10cad1c0608381bd03411bfe124824b05e60ad2053c0e7008610e405345eb8cf61aca2f3c5e70bd61a4237cc6950d651bde2b28f2a8de3159c35946ef873e0e7434846ed838e1aca375c5610895105613f84148dcf11b418646e588f60c32371c2ef1ded1b862b186b28dbf168c1064145827e05140848ef68daf013404446cf87320ee2366c39304b11b2e1728ee48d931c140f8465d8cba10521a6c2eb06991b1e21c80a48d8b15941b044199dda1062361c46d094d1afe1c984f904b11af601883b68d0b1b4c03c4671871e0f0a32ec70d084a0d12326c2e506f5104618d84151eb61042325c2e501bd191e23f84208c4b3e14208462181de022230ec393077117b60b5807482a301340a845a181f208221ccc399072e1a42223c4470d6515e624a85968aef03e4253432d809a3dd2192c3250d060cb2055c01d015500ee047803a8aab012c7ba45038a0614122a9c12f1d910f9e2fc83e68aa315a477d454f8d5a3bfa082c1d50209003606e800c82c701a40b14413811e23621e4c3ff1de501e6030807880eb018403a407780c201da03ec06100f9029e04780a6832702440c943c580ce0f121e1c0670785028e04780a28783019c1e043c780ce0f2212dc067078d0196032825a84bb019412e414b80c6052a0a6c0630299053e031814e8293018c0a44095812a104a052c08f014915363c9878c89cf1e4c3ad44178f22105a272c7951f9d138e397872a89c31cbc38d44df8e5e1c0224ac7770ee9124e3bb876688ff1ddc3ae44638eee1d4a230c7770dfd116e3c4878288ab1e243bd442b8f3a1dfa214c76d0e4110963c2871e88471e1438344218f1e19c2009c6cb002510663638012882f1b0c009441580ca17b2208c10100c63de2158c09b0561103e02d8ece87b701b475743d981ee3ae21ebc0f91da50f5604e8422817f025c05f43118d2a0c42137c06b04dd0f4e04e842484ef01ac13b427380d609ca138c06b04e10ae604d82b88567026c15943bd81363aa215bc09b056d0d7e356835e86c31a4c270435d8d56153a1a5c6ab0aa10c4e3558552861f1aac2a6430d80da0f5205cc097017102de04b80b6817b025c05e42e78d26139a168c69309c50b3e34984de857f1a4c27242b58d2a0c3a154c69506250a96356836085471ab41ae42a181323a820d1c0990345068604c81a0834f02640d3429d8d56155213ac06d07ad097e03683d884b301b41e942478d2a3baa10ac39b1dcd084e07b808c841f013c76e41fb80d6) (ReplayFast.packedGroup 6 0x1fa401087eb0fce0e1410685ed095a1ff435582bb0d66227c12c852b0596086415c82df0cc6084c01d817f0a5d265e529862b14a900fe02187eb0f4e10ec20e80a50ab6107c355842d0e8a1fa425687eb0fce0274010854b070a08345c289970ffa1aac359889f04b214ac6578bc1173e330c6278ce517de306c08c8067071e119401f489f8a160b2c10c824d05721afc44f49978a1a140c3da497386d20eac649489f85be198a3fec21f05b60ae23fdc63114c900ee5bd8ba500c600ea3f5c01903411fa606882b9005a06823f3c10702851ed628d850f15051e9e052855b08a6107c1dc452f9f7a18ac3d3435b82fa14ba18fc62914cd010e052855b083a107c355809d0576067c1ad8359055e1acc021859300661eb407c84a10596015c120861b1916227c5d9831f171e30440d988b68f5b114c02d82ca863f046c46981b98c5218ac46240438ce610b400a806b02860cbc0dc843b02b61fac036806b00d2017c18f803b02361ed201dcbc3176e2ee45d68bbb169a078c02182d508ca038c01d431f80d62e4c5bd8b7f1712046c18f87ac83732c3c22940a58ab6107420f809f087e10f405980ad014a06e23e3c6290c562c720dcc09d0d561acc0db85930e6a06e4568862b15a506e60c4829b03721f1c08d862b11791f1e3ce8bb2837322fc0dc8a2e8e6b269c31589a88b270ab406f41b78ff618ac3fe40a5813e02942c985ed013a00840c4829b070a06dc39c866505be0ae401180de836f286c45a8a5505d61cd40db402185ba25cc01080de8e7318a43158ad88dfb2b7c37dc63115ad17b64cb862b1331164e04e819f055e00cc2c7c7e90c561f9a257cda91b72164c6de40a5813e062414d85ed014a00b4010819f020e0ae446c82df05b60e14106858f095e1bec314862b0cca231237dc8c30c62199446844af82361ce437e86fb095e1d3c39184d309aa19bc18483530b860c943e38331138d02960a180a48f8f280c45281b982360bac39a81b8814b1aac35987c7014a0682406cb430c622cc2052c09d0149200e40686290c56200a406c7ff0c62203232bc2df0cad1f1e4b98384814b0abc019820d014a163c4dc8cd88bdb1aac2f6802d033e0ae416f8b3c8b1f14343e3858f0b2a25f42678daa8f8f26c473e85911c2d17b62f687c716791e1e4c3878713792e164d9898b8c5626ea4c4c98b0c56262259ec6650f9926e660d859319c91f1e4b987c7070a08323e3c2df013a1acc3e389b89647146c4c849b9982a164c65945ed813a17b40d082ad0f8f1f1c06f49b1899e36ec2c88da68f9b1f2c4d7862913611f2e318862b13711f1e3e583ab0f8d17b665586b282b71f2c31587cc81d303a40ad400781d6001a001c27f0005089e29282268aab03dc2aa4039807217b255fcb231679150e25c854283b315a40ec4ab78ac228623b3c36b1e3118862ae87668827038c2094049809218821dec2db0779202e02d83b68de7014c12746bf8c1e0c32139c19d04bb0d743478362832311f416f80de80e711e435f40018322000400580728293085c13940c38d1a17d2060c31b02c209fc07e80390186052406380c104ba3d5403a40c3807209fc3798eed1ea21b5412e80c30bd90f161c783c4817b03cc05e47af8f5e202c3198631156d202e3d78b2f0c6e2afa3d7c6290f5d1f3e3e7880b0f6e1f9408d83ad17712c5e2af8360953f1a7c34d8b40953305b468047078c0e1c1a300c6070c022cb2234c73708d22a7a39bc6430c822a62301c90b0c062a721f3c73707cd0f2639b8d650792359a39bcb170e6d2e0608d883696fb1a9c19548fd952e1c1e306892e8bf70eb41d588fc8a8f17ec3038a9c821f043c2a340ef81de1c1a5bcc4bd06b92dd62dd803296e30e4c1ed4b6d8bbe1b9232ac21704ed194e32980dd0ca92da602a80b696cf34240b08da096c7144c28b8ad496bf013c7ba48278ad2074236ec565057d105e33c86730a15095625984d0814b01b433c86930ce6142c295403f807e023c07e81d5014a039436e86d9104e105c272825502912d760f084f102952d662ad844e814b06cc07280a491df23bc3f940478ace1dd2020c04700812d566908d2507ba348a5a9c3dd1a2d1b260108015028614a409e415b82b61b2403a4b4f8d1e1a0c2854b4b87d60fdc6a74b3d967a39dc2018e78967b0fe41fd8e8e96470f8c1f783ed1d092c5e1f683e907de3a52113c6a7044d2c566ae83df1aad2c3e0128015161b1a4c1dc44359abe10d467e47378e6e0ffc2008e8e8e6f3a1c2018e8880131cdc4738eed1e8600240a54b0b8d1619fc2834b098d2a3aaa580c00b078d076605a8452812b0e4404a410183b20402577c3070b892bae2ad86f895d3159437c489d82ca342a3d5c4d90d651e9644e876e8af31aec2bc87a28eaf1eac3d246c785ee0cba323c5590d65077634f86471e4106c62588f210b2e1d5c3b740078daa1cdc1f483c1000e01da001c161000503fe345868f0451010607381dd036214e4363804101fd1a163428746959f3ba418649c58bca27120f7c0d301a219620c9c1d7070207ba07fc0ff0362064a2a3c5471e6922ce111826e90bb156c20e8580905f0d0c19f88f08f93081424f85ae8f5f18b43158ab88f53232c06f47a78f4e1ea440a811911651ea608a811b10b91e9e417888b022e265a3d2c7a50f52046c3d347ab8f92))) (q (ReplayFast.packedGroup 6 0x6dc139c27316610d6e58f850f15e909ce3168aba84bb1ab417b88ce84370e6c23983d2836f156c0008273002900fe19889e4804723c419b8982802b000400a86ad058e067422086b3140a19ec017802183460d8a00ac389013a000420e855b04ba008c010854b0436005403680d90fce0b1c21e81b706b60a8c1bd877f0f6200fa1adc55b0d5a17aa01fced500d20d6c01f421b813a000420e855b04ba067c20f821a80431274557867b0ce60a8c2cd806b01b200822cdc5ed0f51086e3d4859b058a0b1c10d843d054617b617286648b3700cc05982c68047156c20e86ad013a1acc465867b058a0b1c151843d01660dc4332866901be1964011860f0499150e0f581e710dd14fe2b28693155d0d46502846b08a50c7e3a288a4836b1ad4538405f83d6205a021c53f14e10096407862b100d000600081b5004a0d44021873915c1010e77c80b50ad2150c79a81cf039a166c0bb850903ee07d440680b50ad2150c79a81cf0226017c314862b063e1f1c0218a3506d220da2cdc8e30595150e016802f057203745024409805e00740a0435186a20e262498ae086a300040da8025081202d42a1838906a618ac58f83511671163e3158a688a8715a42cd849d0b5e03740fb82b9003600b479a8141039d0e264dd838914e22c4c14d8409168e291459283690d923c241a64389816a15a40ce82cb140a3db4017838903ea238c2a0cf35039d14fe19f887e89c7131401944938c562b6a1a8c4b30ade1b243b187610e9e1dc4423835088b718ac59c43538c562c1a1a8c59909a6079408988a085d31a741b586b8836b0004012829b08120ba40da835108b618ac3148ad9118a0d4c51a445b8c5618a458243518002009417481b506a21d5c0da829b08121bec0c5872f0e52124c2a086fc86a3000401282e9036a1e1458841b5836a18ac56d81b50c562c1c4638409053618ac1a98a36836b0a6c2048b1306a2286c57188b503161cbc39484610926150c29f8ac915a6158424e85af0b5607942938fbd03690d4658983510536234c204811b06a6291c5198665033a127421d8a05145e2834017801d0ade0eac0a18db686a7062c2a08f090e5d0d4623b82df0fd50ba601280010ffa0a6c20485ed0f0e18ac4c289a1111626d40c585410eca1da422d84e30b1e0d441a98fab135a0d9417489810d4a0c9a3c3c987134622343fd818b0ed2138c3c383511f6226223fdc987134622340c585408fd70ae40188a048fd319bc26947c9866227f23d6c0f90959009601280a5814a20323d3c1eb03751e163188b028e6f19043228a9a804b067401246c98966292a279c4d109e60f742cb43e7898e1a421e4c3e70791164e02d83b883c71b245924025855e0004502801d004a02740f1859304991cd629581828b27164c25086650cd2183c08146c98ade2c4a0f1c001140a0094156809d03c60b2a35ac33d1269195e3158a5e8b37127438741e3815a037a0cec499033711dc3324001813a107c2ad8001016a166c0ce86b50cae066c36480a5013a02d4165821903c6090439a87fb0c620cf4495473594de0cf449946fb948618c45194657839e0d7426586568d93166c3e646b5833a02d47b683848caf1ad4155865703c51ad650082b88caf015c165459b816a107c04e819d0cae066c2cd8a010572078c16e82cb04820e1435a85ed0c561e9c4cb46b59332295419e89188caf156c32b459b813a107c0ce80b50ab61aac14d81890336280415c81e305ba0b2c02b805b03b212741c286b30d6a166c5c246b58d6a26244de8987131e25cc4d7459b8c5628dc3978729092a2c7c423859a8d6b2914592872f11de1ecc2cd419d8ab6067432bcead06b9189e1df85d08b1f16dc322862680bf18ac02f452f86d228da257c3ab1e09056e591899c800300040ad432f8e6e2a8216ac2590bed078e15c80d9006506e62ad878482b7156c1ae80cf8cf21e12052c62b1185010e315862915e500ee534833113dd0086195837a800300ec0ad80010fd61f9c355855b0ffa107439a809d0fd2008432b86b30cf619cc19780430c5606e402f80a502361ce202fc629166d010e3ab804300be029408d86fa814b2f0c5db86b51795017e52189f715be0db408d8bb680872ccc3188b448003107420f809d0002200c157819f0ab60292000c7ad0d56156c35982af033e056c20e841f013a12742d585af0002033c0568043006500060f2850d06b2062404e8593040e017c034806b00da1b242c78153095e14bc08d8bc3176e2e945d68bbb169a2efc0f182d508ca13c407583e300011eb6355855b0d6619cc2a5841d013a1f242c9806d0a16200c24e85ab0b5e080c298415b82b61f3439ac49d034200b415c82df0cc9056e2ad841d083e02740cf82af02b602962c98033093e02b43d6404389421eb201dc03b014a010c04e841d0fd200842ad841f122e10ec39a87eb0fce0e144d3862b163d269e56988bf164e2c6c5178a8f14c2046c1d583691b69245e3f583b908a522b603188ac91df1c8c3b748d18a3622ba461c6291669227e28d8a96908f146c3158a968f67146c551431f8c560c7a3d8c50d0a1e23ba3d3c33d122d1d5e461863111a11d160f488468a5f046c26a8f0d036912be3d8862b0f6500fe034817f0eae12ba01dc0a50a96156c20e841f0d56027421680430fd61e9c21d803f0e8a) (q (ReplayFast.packedGroup 6 0x2b4a3e8c32b0fa12a3e2ac8b788d3f1a7c51140d981b201ac5478bcd85ee0caa39fc5670e7d2f2e08d84d4978b1a3433f832a9787071c37c4bbd81720b2a550cf1f0499001e22c8006928b02d455047d38aae1f4a3c9c5590f25040601889448013018c004407787ea00f403b4091812204025ddc23f05312ede34a86e0976b08fc77b4bb181f23b325d7c529162d2eb611f8246975712cc08b84d31e1a3c9a5d3c1eb0b312e962b78f189747025c04e84509607026404e831287c32afc6aa83e11acd241628388b5964e14120cccad71605047e45a8033023e06644824ba18d4a09a4407486590ca392a2c0c55d0b012e7e1bc8326973b05e414b483386d220ca2c0c58101bd2e6e35285f497332b6457fc1f9071525de3fe85f30ca20ae23f5c7eb12ee2bfa526ca4d14ed2e5626283a297270bdc5be49998d4e26625c8c21716f92e3617788ce8fa715ec3e943e78d460f9a5c5c09901360d8a5bac09d16e92e267228d93057a38924a0c36b06d225025c3c46f0b110d2e042834a96f70cec1a0898296cf2d9c0b581591a312dd61ca8032829703f40a54b6385ca0df25a6c47b0a152d1616e82b89427284c00843d587420f5259ec2bf166f1a3c15a4a65953e2992599cb7d0eda2cbe17082708cb30b9432c4b2788f20c32526ca4d06ce27fa591c50d0a121ed258ec41f0895286e0ed8b0887c30f846ad46e58dce1b943334905898e04420dbca1b036e2b3247fc8ff106e241256cc66915b2198a58dc90b1236146c49449a18d4a2b5c3484925924a2682588c393159d2c3e1c98af2960b247419e8a5896071a9c1f34af385e60bd40194ad785f22b5a576c1ef0cc925ae4ac896b0a36258a571c6a7134d2b7e1758a2295b311c42534ad785f600ca569c46f094d2b461718270940f3cc400849a1940e0db44ea49778ae22bb248bc977122e268456a4a5f8eae1424262830c944302d451049cb82560aa24b9c68f064d21b648c886d0662238e4b989e490db293c52b851b14c521ae5558ae70a362caa432c3811c1521161b3884490c7218c435857310c921a6436856d10d120be52f89cb105e238a4e5c8fb0682212a41dc9cb10760cdc19c8824907720ec1a188f49397275447d833b109524961b5836913950a064928289050234aa084c10902161a42564c1f301bd073e0e68177039d2a862b4845090df12144374a8f86f20c92437c3a70a3639ea011c86f00452a061b880de8a272a3c540851f0a262a0a0a0c02702812a6e35185f2951f2b2c430851914f52a06427851110cd29be6f38d1307d2378a533c3351049299634c8af694bf2634417883094ab03441bd41b5836a26ea529c235046623b2525c39304e9291e24d84a31205290e2fe8b3e946b1ab437c4a3393d63bda517c563155d050600b814111192896069858a8f8318e43e04a1b896612e45654497893e125c06f4a0d8c0e2642504c6a30d2228062dc8b7493f70ebc15f49f780b60edc462c031049519be337853c8f5318ac3d4488b911623124f5c23b048600ca4dac979136926f64e08a77066227fa2a5c54b14a126e626288ce936b25c43178b3093631bec4d547c98f9226fa2a5c54b132526be121831092f318e43158978904f1a6c25c85731da21aea058c0b1104d26b62ae8aae9087210c35d47a58f4a1662431c56f0ae2218a4d4c399076d269e282850708f2161a4d1c2e3116526862908a7a90bf217c1a18a54933b28943a54999898a1a424cbcac1131f0e9c242851b1e2e09523cac3630f2a0d7a4c4c6991501261e08c8a08930b0cc452c498183ea0e2a4bbc9170a3a147c548497393da146c4eb496d93ca24f6199891a923326444d5851b133521be4378331066623ea48bc875109e146c43048e3867a2092465c097013a033406b89ea8f6b238c3da88ca91df238c3da886116c62b2a471cad51522144457848cb9596145453d48c59062260c19c898c8047008c4c642a586be0a9404d88b49187026404d82a4916b0bf417f8032911b026404b81ce9117222c198833f1075222e4ea8335109521be47a833d13a90d461a884509007200c317862912f5211e35289fa902f11c4256480f8bea17cc23d82589007200c31a863112d9200e597863912ed06f60de81a28f0b1a4c3c247fb8d4a16ec34846fb8df6298a3f5c5730ade2bc23c2c567155d008617b8021020e0d8a159c36306be0b7415940018fd6000429f87848fd700043498559155d0eee2ac84bd07751fa6351869087770b3c3c6839507751f9e43e852515e91d9606f8371070906de2588aec800306dc00087648f8f1ab475547b188d61ec2363c62b12e11ade32286990d6d06de0008744802b09a43634001836e066c2138015000229023d8c49d084d1ea631c893c8f0f03c405b402185ee00823c2c19b084d1ce633986770be1189e2b087388b6f15c435b44f38b6e1914313447f892a11fc231869b096215c4279476985ee1d3e352832a836f06dc3a78765966218e44bc47638fd20c223abc6a70a091d3e0db87458c5618bc4b84739893a16aa363c6a50d8d1cbe39789790c762b02397c62d0c5618bc4ad472980a602e237ec99b007f00fc52b46fb866227b2364c09f058d1ae62208b308d6b18b43158aba8b3703cc05c454b866227820cdc46b03350e6e1b78384836f06dc1cd84738c56110631b8ac08737) (ReplayFast.packedGroup 6 0x19ec349869513a61cac041889b12321ed426786110bca02345be88e3060e307c18d8bd4899f1cac44d8081182a32d4267869307b233841f88a7a964f32d4523c05b1829124e2498ae093a7125c1c5850d0ce61a4c33c897b8406141c3da44978e56020424b8c150a1a044c33986930cf2060428387b50cc307dc04244a98c62235a24bc97b0e56020c034803f01e61ac4339867b0d261a543308cb5099e0f7c1f886fd1992338419583d908da12a41328ba3092d19863958083011a0a3c33086730cf61a4c34a8c25099e0cac37e466193a60c1c33049d38cf61a4c34a8b7d13a6133c37e49d38d2a3104183898306362f924bdc72b010603cc34a897b196a02346128307132125ee34984cf14f5227e1fc83ff19550b5e16b8c8e8f93179414946618d2a267a16fc445076506fe34a87c881b31a5401d89b2810b1a540df403f810a226c042889f0a1a23443ee87bb01b200fc06f40d98d6215fc24d85aa807f021406c850d0226198416f897b0d2a2e14349811b007d25ee463862b11a52516349869514f6264408d88ae91a32be43158af48cc319cc33d8fae81b31984339867b01b23d3c2868085113e1ac433d8b8b06ea291c06f85ab117311f433246758ce619ec33c87dd0eae0cac2bf82e112060de2330c0850a1a1ac433085b3093a1ae2330c69503ee19840dfc1bf133d1986339867906f60b943308664837f1a4c565811b11710216079889f0a1a044c33986930cf21ed43ee8c8b0c1e1eec2828507164e1e4423c802f0726060406f84790d6219d404281bf03ea0e141b881a0837f1a4c35886730cf61a5410681bf08a21b0c33282e305ca0c9c43648c18d2a1a4c48c811b11a22f7a249c693092522ee460811b15a904163ee86730cf2041406f489f81061cae2868113030508d634a8693123225ac11a817f95b6227c58f40f382fe03cc39541b38d621a4c00b802b012e033406b89d307720d4425340f3928a14343ee85f90d261fb407983eb07fa100c1fb8c4f1176245c251849d076632945b08f75017600743738c3b172e044c38581b29177143445d897b188d313e3498cab16d632fc626c04f0c39311e3f686950d2614343ee86730cf619e428286630d960ca41c2886c982b1a4c30e497b8d26020c5b08b6b09420eca45dc669022619cc3498679093a0ecc6528b6105be03bc5cb81b30cc3168c28241b3893a1ac42d68c150af606cc76388b1117632a216fc1f7030103ce3f681130d261a5453d8991152e133c08d8119115e213c07982df0cd21274280c63714f103ce35881f303a203cc33442df8a1a19cc33c82df12f61404236847b0cc125ee237866885bf1a4c28687dd12f6037c3348ad30cc60b7c5518a410c5e25aa4bdc50d0fba19cc33d86930cf214043ab89d701be19a4331865105be0b944358ebd0546324c1b68a0e928b251454b8631154d25166248c470a1a044c35886950a3625ec4d98b35163e046c46381f70b5a16cc385857f01e612a421e8445128a18d44b8497b9892044c35886950c0e26fc594811b11ae07dc2d685b30e1615fc07984a9087a11144a2863912f531263498c48988f1a4c6218c4718932b6c572860714f5311e08c8a2c988721f44408607109d28b634a88310a3e264243bc16d10c121a634986951336218408a88b68feb22dc08c888e830f07d40c347ed82261ac43498695111a28b43f647dd8ce619e403685068e5705fc3498695133e2b2c08c811b10ce22e43f98af50fea17e428686b10cee19cc34987b5150607dc2fe86070b5a16cc57b8afb0e56099c32885f282ff05fc267886882ff1f7428688690d2a23c408d888702322094089890b0a3624a40fb817e8fbb143443485f910ee17fc30586090fb930fe08c88808fbb044c34a87dd13221f7c54e8aa70232046c42788af02fe19a461dc6630ca22ec20bfc6b102fd21de286886902261ac43498695152e147c28d84030e0e21f44d98b1f166a046c46381f70e1616cc024849d07662d820bfc1d1009205fa434c69310d22b6c349860b14f521a6349891a90c7218c43488769537186c54d46f18d261bc261bc5f711660c84348422185c23cfc13782211ded22ce17088b2986b042401946bd80361af2617c3f51ca106660cc80329853156c187427b9a8638c413d8e26984712ec60ec6a70a0d191e34986ab0c8d306e509839500211dae25d876a982f28442af8523182701641674c0f9e0612c47834c0d8ace0afa375c49d0dd525ce340897298170b841374c0985be0ae2603c46d04bd22ee469840d117508c649788f1046a23b2117c22f046226ca301c603121624bc30389388c07180c553860d8c162cd2301c60d0c0505c60ae816f02e23462602c02b076d300e2af8f2a85db089415841559eca0552108c01904210b6e176834e842300bc1db40658b8e0844032421f843e0b6c1374c018492021c5ffc2ef00ae0ad25fec0bb05252fee09982a897eb0b8c32a449197222b5c5be445788ae12425f8caf30066048415a4b918b720f3c2fa4b3385de2e445994bed82723c7a2a6c54d0d752fa634786830a092e3634a8b8c97c70dcc1c24bdf917a18ac45f4bdb83fe0e2a5ecc1fb05292bae3558aea97a7016c5ba46b98d6a1ae24f9c9f314da0cc44db4105820a11b42804bcf813203e47cb44158636105203dc0f700d201ea5bcc0f70b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c60b8877e892f14943ba4457848a04ec18841bd820e06f21b5cb6702ca05cc54c427d84fa1e2c1b5836d107d01c629c8070857b391c15e8e2680f32a5c2a38aa6807b00f41fa807884e315140d14223807a0fd422b400b844609c2004c45903aa057c1f284ef0012002c24b400982be0f940ea84ef001119c622c83dd0ce122761c98b6c87a728141e9855b06b917be2f485ef0d210f060878c36801300241e0488f844a0ae2434c6f50e76096a426ceef029d212e278825a908b0b945b6847b0056037a41ecaa3164a146c570483587322352419c217051609c203cc0eb00f1201e1458086854f0a9c28548018bba20023f6c7ed1aaa0fa473d47ed87ba0f8c6b147dd9dee3c7c3eac057027d14be2978a688fa327c45358367147113f627e89d106da280a27ec36b06d2271a27bc4fd09ee1a423e6c7cd1286252c1b689528f9b25044a48367129d1e2e13e8845109909f613e883c8eff1dfc69381611b911dfe0b9889c8e4b2494526468594ae22a408d898c88af03ac34284568e371a5410b824c8dfb0754277814e8df733bc66485cf18a91736028814285bf1a4c16f45cb80b2050a22bc42f08ad17262e485cb0b9a33322e4cc570b923112379c04f0111015602a8c148c9b0e541dc44979192002400783c0850f169c2bb427d906620d213dc5870512037a086c10d034107ce13d827d03e634a213ec27b050e09f469544138d3626221dac1390ace22321a5c4b3022e134a04cc29f013a025c04d80990142362c6bc840d03161f52152c37d07090a2635580d7013a02641a542838d061a342f8420f84d20a5a0f9c283050e38820f8cd3719ee0af469441d18c56204a061c683018506fe25d85230a0d067e0d781f082db026c04c878a82d309a43078294823b08fc4e540fd805e13240d0871a81e700cc0cf82a481b310742be830e80ef08fc162400781e60c1c03b800702261ac4349869501b20e2c52c8a6914ae03f408d8a631152074408e8a4f075605a4029816d19560ed41dc80310de628841d9416d8716293c2458a750cd20a440be41698d26295c5348a4f075630941d988a10c72254208ec04902f9036606c80f3060e01dc0038c21022619cc33d832b02fa0a2c4e940d981e60cc41bf8077000e044c349869513ce1bf406c80fd023627b444a89d718fe12144f088a10c72251a079c077000e00fc089869501e6267a07ec6b10a4e16ca079c6950716263406d8c7f1906149c4d58991091626fc3348665123203cc3268c6e81e719cc33d832b051e05f206dc3811821030631c882c80ef001c34a807710621a4c430811d071620bc4458279062a03f408986b102da02ec0e84077800e05640b48bd0800f1a4c34a800701b6030403b80f31366266c418816b022e223c0df8b6b01ea2d7c4c883ab195506fe34a81bf1356122c34a8990837f1a540fe87dd111503ce06d80c1007e05b434988c101e505b643481190236206a079c07701e61a4c425811914ad03ce19f84968183036c003869301e60304572811b11ae07d453a87dd037d030600388d101b603cc18381f302f6149c3ee86110c36171c060828903ea1bec107848b02d90a263498945091622ea060cb6b18562fac14680c11895083e3188a6883e700fc641415b8e4a104a079c6950f99036e06d86951709036e079866511a21fb4339867b0232046c0ad880710fa231c0f981f501b20cac3b682e306f2036c481415b823218ac43f811b11a21fb4469866503ea056c1988a7082b719cc33d815b041e2b2403587d0841f19ec1718b7d13f1056e33c847b08fa1dfc4fc40078cd2001c57d863115e901de3498695137e30fc57240078cd200fc0ad8307127a054c03b8ce719c230c40bd8b77000e083c198894503ea293a03bc66902b624f43f9830716b601dc200896d185501de3348b5b051224f45538a97128a242c2a381f5052e09a4527833100ed25b61fd840107de32ac5238cbe927b0c1c49e8c430232312249ecce1186205445bb816b109e083e1f483f5041d056e34986951366056c4cd40fd96b62f7433a80fd00e92466339867b0d2a008c30b861b0656178433247dd8ce619ec3ee832a918307f429a8c828fe705ec64147dd8c3609a430840db81b619cc33c86cb169919862fb861081fb03f47ab814c80ef275c4f786070cd227f2003cce118622fcc5bb80fd029a03ac77686d5000e01dc107cb27199105b619889d682b726fc0ad816d19c226441d5848b196a26ac107852716ee05ac418416d8d2a28344d9415b8d2a26cc5068ce6810b021461e831b17c1021618c831717ad00fe01f816d145a19843ee815b010911e6349869512da266a0adc1130a1a056c3f981ff08f21a4c34a8919118224f223cc6730cf2141428384790d6219ec3b6837301be2c0c4d347f3841a03d40c1415b8d6219cc33d86950cf222340fa81f300461db419587570a0e0b8423c80de810b1984516816d007e056c04281f516091f7628687dd0fe5056e349869502b6265233ac0eb18fd1986516816d0402080c01f850d0cf61a5433080230cea1db2330ca2d0cc205b2516c16d022614340c0493d927a238a4e9c695009a093410c824910ef0124163416d82da1caa24bc63110f900fe24b803f145a0464395c87d099f18ac43f4497807e1a4c43b449385ca2ec2079c693092500fe24b803f01e6) (q (ReplayFast.packedGroup 6 0x3dc06989c9042e1c6c286899905a62fe42f885db0d4a093403582ef1e4a03b426586910542162c28685b11caa37f47298e4d1cb20fc429c85448147143406682f709961a440cc8e9f0f6a28942d84071900e0324026828b01120344419808b042e09bc2e3831501ee272402482bb01ca01c47318e0d109a0f941b3407181ca0134145808901a220cc045821704de21a45fc80c70d4a171c0a9831501ee1c6c03884ef029e0f941ef806b1c9d01c60728069009a0a2c04480d11066022c066821704de17c44348bf90576176c352831501ee034c4e480490e36028c1908c37099606640c088a3106a0e841cb80e7089a0d642c5807083030a2c02682170116060413740a385b21c347028e4b014605e46d640e581ca0e36145804d0116085c1378dd7030305e455040e59bb20b64034804d0516022406888330116033410b826f0be221a45fc80c90bb61a942e3815301ee2724024871b0a1a373c6ea83c3064230dc1f28181106a0e841c6839701ce17ec1ac80e490d30a2c43b484d9cd2365c7068179014636ca169ce5b05a6390a0a7c869029d1bf60f084f1109a1bf20efc1d503be38421d0c09d0d220e8441a40ef81de0b1a502c18b104d01c672b8e511cca397472f8dff085e01c21e2ce8b078a3a024ccc6a70a0e2c2c343868f033125761c78066833326640cc48a39b26382c0518db08e93228c706406780ce119c4ae44238d4a108a2cac84b05a1108e1778328878737546e185951bad03b604e8a05129d039e3fe82c681cb039407380ed1add039624787470e92239c21183c301c9132e3558691099613240194a2993de24bc19b8a68941b01341264a0587422e32501cbf9058d17ee51485fb1aea10e46f749fd814636ba072ce571c1237f46c8859501c917c635282170be209342dc894e9147002472d486988ce21a21b3c15f09de21a21abc23f0551064604d8190821b0d5c086401f803e0d9c45149fb870a0e2c0ff864a93e315bc2b68a8493db00043a9426f81120344137483580d2012c61a45178986141226bc2ef1e3e1a4426b86ce80d7016c10b824d00d6026c10f82ef1e3e20d409386ce80eb2a4428b884e806f01d401b49e190ce2a0c2908af093af1a0c34685f293a3113c5b4844a83bb145425c856d03b9044617d8110939f3c543c749cb8976125c292891910960e4c16749c981ea1b5a4e3c017180925a62f68378835b06b43db4951805e00740a148ab831612cc7d482da87ab3b1c1ea8506912f016c30e401f86ce007a449c239048200ca1b3c367112622aa06ac0d506f1224e1b6889290c3038c4e747f59d661fd2418c4bb0fe11fd625d8ebf0fe1045e41887f5022e04544cd483190c2206c08d88308f171e2c440436786d20d9c44b48bf8f3625a241ec17f0c5620f219ec92f14d20cf44d94841974e210435b487196422c9435b8b2a90ab127433447d18c6218a4598476792a21d9a32bc65714c113863fe82c283cf2154318885880bf017c53088bf03ce21c2184c4e1061113f627e87d0867f29a443e833f1365223e341867b0d121a3c44742258d1a1a0c344868f044a1ff460485f2932b0684189498d86da3eea1a9c353162526263f58b189097048c098803281cb074c072447f8a2211fa37ec46510950026076800882bf057c37e45b78d3616da07ec41f01f9025622f809492db15844814807809a201a4abc56513f503662ab80d89233149461148a78d462e423a9c5590ea507160e28918909312ec60b4101805604023e7c6950f9d1fee2ad8b1c8fdb0be43fd471187260e7415f454594fa2a342b88a86833f03c438840e581ca067a138c5610b65070e08381c304e107a60f487ed07da0f941ef8d5283d307a42a283f907e235622a2ce7507fe353a0f4c5451ced017e02f81e903da229a02fc05f1091254e2b8857892a321045d3494b8cc6252c334473f8cd212042bc46458a521cfa321c5ab1d7e0b3a2e8c5b50bfa17422a2c5451d0d18fe29d81fb0545095e4df89fd066229d203ac075167e19145a140758c82190c59d403796822d2431f8b46801f038c01b80750da23e147b3808f00c207842328b5d09e23e24007814f04ae0f1a4a7cbf1025e3c7a4a5c471070a0e2c07c864a92931594167440989b61022488c2eb0611002e194832b05c2002a3afc2930a770b8413b44378c56255a218c4b9086210dc29d875f1e05243e59986e28ec33c7c371812f010d19be7da8248869f1e7c0d287610cde0d3a036c06d161d10ce6a984331aa117ee5148de4826b17ec09a89108813016420483b884b31bbc12c4907803600b409f40e983aa03a209ac90f0bf60e9c4834125826a0494500494780b21b3a2fdc5fb121d2516066820c89c7042c271494383fe3ca24a0c26506e60c9249ec57f0b6211b4284410382061964151491981e2014405c48bb8d4609a4195868f0d1219ec3468507079e268404088bb0525235e49289fe8f4b15bc3d2453d8ade272429e46018fd62caa03cc0790c02235c59a49038ce619f435948d78c02290a46ac02d0032092a045c04d0115234612082ca91930ec436e48c197fe1b8a45dc057009a060a454c03302422a82450c2ef16f920fe017801d02790af615e8d948f17235c08a89be8eff24741a0899e8eeb1dd46cf816b1a2d1dd60ac81611a0d151e340868f065115163f683f51ab5) (ReplayFast.packedGroup 6 0x1172084c109027d205e263886889573c2c25547058e0a205a449c5f1175d21de352865104da17ca434c6a71209213639482c69097013c0c148458cc619a441ac493070920ce250849901bd043e2af8693155e043a418c6ad057d1fbe1b487ee900f09941bc47ff870216623f7c1eb10851fa6018801d049512f63dd85f90bb50c4e25e8559132a041c18947c187861a423dcc6930d5612f434847898b9605f23b2c30f0d621a423a4c2af05890dd61ba80de82030074080470d82761c323a3c64f0ca2037a3a1c56505ce0d8416783af0be10b9e2b284bf078617c41d882e68e7716ec34585b90be20d82306c2c50c1a0b1a393c8490e4d1cce60983608e4f0edc418471f82a20e2a0d3c107034d1c6e5398a128e23241c304470d824e00ca383c2fb06551c0e17786fc8dff0bdc37ec6a51d451bd61778f1f078a3bda092c78305e23bdc11d8243175a1a5435684e30dea160c092812702421b6237ac4e30fd1131626285828db708141c546d985e23bdc121854f0f06041c09f434f86da2e942b7818b069d1b5e1e08a968d971aac2ab86f88c8712ec2af86428ce3148c41846438a46190a28bc57b0a2d09c624e82708ae715142b7857314fd073605a85690399192e34386f88c8b2ff4165463b87660e8a306c0530499029e02d83c2814704cc05380a2886b12ec2c1442f81a20832103c0d3040d0d662fd816106b210d4217843919f5182e6b381611be90c461dd8752821f159c322812d0a5207dc2d6810f039506464838310804b00940c84609804a26622cac0250b29181601289fa8147009405145ff804a272a2fac025112517c6012884a8927009424945db804a252a2d8c0251151138e01284e28b2300945004583804a2822092c0250249160601288ba892300942484553804a211229cc02517a513ae012864a89cb00944d040f3804a03ca13dc02504f5135e0128bce899700943b2448f804a2fc208fc025023d119e012858088cb00945ba445d804a2a0222cc02515e510de0128ad6886700944f54101804a0402211c02511b1102e012871e87bf009436543c5804a154a06fc02501bd00ce01280328787009474f434b8d2a0bbc12c40c9819218e421b42db83160d2c39382da878318ac55143a1998e0e2a1cbc5250f190e3e090838d804a28ca03ac07513c10d9e1d7894886b310cc67c432197860e2a184c5a50d650b662af86f885a70eac51542bf8ac21be2145ced9071509be09c87430d1e0d8212dc1c70715077e3478b1683af15643c441d38af6296a048c1390121066605a82ca830304e459b8c0c82bf057469040a790460aa43dd835705ea029c4f587c10f7218bc3ff414f92de18ec55c40a786ae208c34789570e5d028e05188230d1e04cc154814f014e0afa0a7c0a30aca1cba076c0ed029e2cb43058a9c829f18142ff8a9681db242c49785fd1261029e02d86fe81471eec41182f50d1e028c09982a91e2209140198957014e1c442b3838505520e2c0ff8729018e0b1a053c69310461a3c34486830d1a1eec09982a906ae029c07682f501460914331868f0066255c3d740ed97b604cc15483570d26208c34786890d061a343dd80a705ea028c122803312ae1b5c1c2817d092619a43d740e78d1a1a0c344868f0bea268c14140a78c36185c1c5838503fe029c61b40e58c3617d2070c28d0cc1032654a862f12a9031e16e888e814f193c32540a385e6208a048c56705cd023e0bd85ae81171ff4162407181ea0e2a035c06b154e183449c406b8e0e23f4304890a80d32c1c2b78b1e8013013410b828b0e360224137808b01a220cc00486a5019a01a450682ef0846253c38186ee80130134145808901ee034c205800880cf27241c540639796046c1844009842e0134145826f0112034441986a50b8e022c0a980f701c2034c06689c900921c6c03485f10bb601ac06480710a1a26640318067001237440638d70801311641f28315001213bc37e825b11ce1d1c047850d0b1a029c6c180c712f9023e2478e07087235f2033c6a50b8e054c18a80e101ca371c70b8d811c3e3064277838f07be023c23386fd00ce024470e81df1bf630dc051810e81cb033428689990d4a171c0a9831501c2034c07380e5014e3b1405180ed09de057c37a873b029e119c58088ac829f3a041ef83c481db171c6f98d771bce023c1ef895d03ae074c6ee83c11b81039628685b101ca13ac2328a7f0fde0f7c4568de681cf0c542c68591014e03966f88e971b3613bc233808f1159029e28685830f261ed2031c28b009a022407b8e55051601246c88dd3051627247048071051601ac4e487490516013404480e100d60754031808f08ba139436c804d0516012410b826f0116022406888330d4a01a406685f10bb6032440382bb014e3932038c28b011601c407281791cad0396026828b042e2a8413740718516013404480d1106601a404580cd042e09bc2f8804901ee1a942ed80c900e22a840bc8e5e81931c6c10b8087049a280c26b4071871a01ac026828b01120344419808b042e09bc2e380e11392012403840c78ce21ccc36d80870576029a038c04d154205e47348e0b1b2639440ea808f07ba2572035c28b009a022c10b826f062a27240248071100e0aec0358dd31cae38246c8817913f901ae038828b009a0224068883300d2022c066821704de))) (q (ReplayFast.packedGroup 6 0x24c3da8371114a0c8c1a5894707c203221b8c385052e0b845ed87bb115a037a176c17d04061cd215cc285001e0e2c1018057022609fc04382811252246c48e8387127509fe3de8844801f003c38e8a3c801f0a1413f889b0c1e14ac0c1800f0dc6096677b82f30ebd003e13f823f01920a1413f830b024224dc1c2823b113614ac3da81db0c1e1a54007892706de1aa44a382590e123502007c28504fe0c2c49b8bdb047e02dc1c28efd051a226c29587b50c1e054c2a782b90cca259c4ee81e907720ecc07e8bf7001d0ae60ed815306fe1a54359857308860eca13fc69504fe1b8c77b82a90d1e1a24341812f11360e2c1c287b50a5607fc45980c713860b1405b8b8911d909fe44d852b0306226c29587b503b60a141c28365071607fc0a9837f0d2a0c0408980570572270c31d8f471dfa2034208892705da0dc447f84d703d2085422681351aaa09fc71b44d78cbe135c23684990e121cdc4428cfe8823015c142889b0a561ed40ed8695070a0e2c0ff82b90c76203477e8f4713860c2c32e89c302a60dfc2b981e9042a113409a8e031c9237a42088e368ae7270c0ed869506021894603857307b5189644c87091a320c6c312463b8616048402b838b03fe0e1444d86950f7a08f448983c50c2e0374327819b0b7224b4332863b0bed0ae610b8f3f05c22cbc1b782b90bc22314125465d921218bc46f427f889a09fc1a2831b0bf624521a2c27f0cba0d1421286d510c236241fa8d8c84bf255c12f48d991b223ca037c27f00dd270e717827f1a8122664e18d32862f226418d83171bbd226644c8e34801f35046eb8e571cca364c13f800e93bb34cc71e83e91c7d18ee33f868110661b0c31d49138f7a108c27588c5858e213422386649177019c4f0487991760e0a42bc8790c6e215a410c82106b2244a41cc83906b22772455c8d315c229144558b12901b23141dc4285850a20324fec453084d27ee79f838493e33a146b383e107ea301c74a49eb805e007409f49cb828a0aa24e1ce3707c638f2068c0d1041122ee4ab8f4109591c7614880668d8f080c0bb86c68c4b0d1432e871d1a1a189468e46c78f6a399a142c6c711760aa414281450a62144c02589c30c1601ac4e58802850b22ec1548a3b11760aa436389eb040605dc3da829900d638a46b3828513e127ae0c2889b0a5522ee4f5871f13d6270c28985310d8e182c03588bb00f127ae4f586c700d60e2c10187b50a56399a4f8c62b125d1b1e363861b119e200a4e4c3db0bed1b1e30d89f10552091c44d87b50a560e2c0ba82930ffa27243638f47171127c630d89eb847e200a4f4c2ef0e9d27861d082a8925b178c12cc6ef1dd209621a5c2ef0d2a0d2c3778ee88ae7178c37745458ae615144f88a92921b0ad434486b290f718dc43d46298c5224b2037c06f0c4735143118d3688930ecc37c8449058d24066c383f51b0923fe48688ff120127667158a311c591cde69c8d690c463582234c4690e6d229614b853b070921d60b0887514dd057e0af8a6e90eb0fd41f18dec8ebf1d7c1c2464180b2016c15441ab99e605646b5403990c200e46b54197957e2c520a3c8251272247447a893b028e19046fb4195835606541ee819690cf0cb47ba813b0551148626d83af1149146628c85210a2a219a28cc8750a322bc22d8c5b1071925f634685b912f9103648a840d1245270e315887c885710ac3a547378e6e2aa24d0c7ad0715255e06e837c925b18ac496494f8bd20caa499c2c90c3524ae77a87ac919f0d5c5d6823f13860512197c32f1549145e35385270a2d230e17b80fd086d22f6467859109c91f764d0869506ae2eb411f8bb51d4a04bc05cc2cb0fba02e23a4c0310bea1d22452c5b10569223e4958631126520a629a850683b307642328a208fbb034444782c48f9f0f0c15780fe83f70b1416581fb17f9195e41c862f105116c6347894e871f0bc41c742258cf608921aac49d1dad09be2b3826e818f0d540634543897e255a126c5b1049912463538490863f0bbc3ee42ed82da132a128c9e90f9d03ce46180f283db0944176410581f2041202fc05f0c5607b42a1831f0cad07b6452881503da22f24e5cbad06ae08fc4e1814505930d5c09d8bad0591011e09c804693932ed41ab8bad047e0b143fe80c7052605d41c149c380a2012c2708292935f08fc1ab8199028a02cc16542c9847e0b143fe8bb5047e0a4c05d8f750592034444749a9838a0e2a4d1c0bb0595115e34a8457135126863448bb49333183c10480f90cd126561d589d8928f1a544a389af0d9d25f62dd88f6886b05b41788783024e10d24b7cf2f0bed04960b6812492bb12b422649558e1a10cc154472d879e1cb24a7c2f30e1a232422c494b88b2252a498c4bf0719247e48f838a84c7098c498412d825a159c0e5494b891e00b41c648bb9176200a1c7c38f0f0524de12189c292630abc11448d1815e2342475c01b04722ef2073c67b01cd221644288eb0142244a32ac299052e19541708384924f04343ce82b48e5b1a3c283437b86f60bc4123872d0545235677b82b50fab23543ea419185e60642490c077047e2f622bdc57b0c85213642682c4920b0c4c3c644358d2610d247ec45911ef1c3415a48d9926e249c47b8885069e248245dc695047e2eb403b82251ded22b63278662915316442f948a397b6) (q (ReplayFast.packedGroup 6 0x1e0c02b800f0d2a19a433286170bae1a8c21a8108808f011c48b81da839714d40c0c1810396100c1fb83fd1aa5065e1f08abf1696065a0e0c8c7160e28dc5d58ada80e3070403883e307ea39c20e0ce6f1a8e0fa4736419187ce13140194187903a2394470888311b60b6c46e4181839606041fc83f11ac906066ab83ff1cfd05464b1851f105904ae37c84430cd2227433240a7910e23d4494892311f20d3c49d409182a20642007c0a70122003c154838b03ea0542053c3a1012302440078f7f094e14aa048c00f02560244007825f0766271c35e813904de029c1b0412b82563dfc03a8a1a825704ac0c340918302003c04881c10a26286a108c46d1341060634a800f0122070428981db03021aca0e5c34b03960fcc1fa8d668397358c1fd8e94830306040078563094a02440e0851303960adc72f41cb801e158c252855d0a8a16147498aa714f2122454841818302003c0e0825b001e14c429981cb076a14820e5c1390ace07f40e5869504223cdc370425b8302003c143825b027209bc164836084b7003c0e0825a850f0604007825f8ace15a41d94195906a0e2a0c0c181032a003c0e0800f0a6204e43258c0c84b7144c12d4181832a003c0e081811efe23bc12dc1db0df1065600781c10ace158c2968194838307d4095817c832b003c2b1856917320cbc00785670ac62604477837f0602065413c838b070a183c146823f0476071c0e08f1f0f061b5c158836b04be18920cac32f001e15a412d8f1f056a27ec341868d0c2e1b5c176865f032a17dc1c583cd050d096e12d800e865f003c12d82a885931a1c25f805b053f1bdc1db41958cbe272204dcea50dd6127410a819480e335241ee8d4a801f003c051809b00e2219a0cfc585033e218c749419f833e21cc243885284ff09fc1c5421f8d2a22cc1c240a1843e0a7c0b0831b1036216c41680a112010a7e2fd88b1142e2584559829f031636fa04dc09b001e024c601428388ee390210fc6231a79057e34486f8818b20e419d887e8137031477b8689001e1bdc04d872e828f3bdc154868901db1a543d540c796aa057c0ae8b531a29031600780c7018a0e2c05183850a6601d40ed86f71dea15dc4cc86590cc9031e00780a30a6601d40ed86f7013627dc06380c5001e028c299807501361fa433483db07c21b5a063c00f014614cc03a81db0dee026c3f4880b0c2e026c00780a30a661e4c168813b0616021c4f4838b070a03440de854f06f9031604d880280eb146403a409b83de003c05182c9013603141c5861704fd031600780c70136028c16486950c2a03b406240c78136003c05180c70716082407c8aec818f026c122823d001e028c164861509ae031c0768a4b043e0f240a384a4843f01d43298e9b08d20cba063c0a301da031a0a3c565075e232c47e40c78f26031c28c89f0818f01d42a285851d31026e007809b013a031c0a3864707160e140cd87b1040a13ac33241478d2a028c164893300d6031606287f8818f026c007823d048a027447e83950786028c26b87931292109c77a838a8137091411e800f01461a5404d87bd07160e141e1827f018e157c6018aaf040a1a245a2884d056a087c37540c781a23bd4104840b01f20b1c7b78665018e200204dc1470135067e242848b10b1051e11e800f0d2a051c3fc838b070a1a247b782b5012e067c10fc3af0e19051e122823d001e028c16484d70c3601ac0a3821f1e3e1e0c15a822501ce0b1c04b806c843f091411e80a3043e0edc1c983c9109e01d4305421f89ba0ebc465870c828f12945b884430e0a0a0a04dc23d001e1a5404d855f0ff20e2c1c28aaf0d0e3dbc7b48b450fe221342d4844a8137091411e800f06b2135c168809b012e0f0c4a489a88137028c164861b00d60314168830b024e091411e869509260b1c04d870d12fa0f0c45e83a3043e179c14081471041135e00784a7814614ca1acc00f01460d62141c3af11960a0c47b42d1966e0b42249c56508a111de69a83f51c711126308829882d705840b58d9c86b324ac1c542b7956a2b0c572886f16510a164ca89da819320643188814801f03244f0800e8323331c154400f801e03240c886e3050a0adc14c860f0ebd0d2e7428e7b0802355215bc0c9048e003c064834b0a260d640c882b707161b8c1548f4717120e1460589c311d9111e02c83b8882323a446c4359819207be1628385018e3bda064c00f0e3e07bc0648669050907be1c5800f0696144c0ed869506e103261a5800f050a032428981db07161a541b884110c1e090c1428385001e1b6428981db0cca1be4172896703de3c7c1be41ef827e3d1c01783b903d207bc32c855108ee213c1ac8a7888231a54142800f07160d2c064851303b60e141b8866505ca1f5478f83878f060df2064c34b0716003c1428695047e08f412285130c2e076c37c83870cca17742eb8109070a1e0c06443879d8603e477a8551094d0dc676185a08697003c2984323985e397a064c6950dae2d1422482c701920bb60f485df0cc90326223859a801f0a1400780c9057328ec1c583851e3e1e0c3dd82b916c6199a15cc4930cc5032600780c907160a640ff8ef705e60bb409786e30f76123c34186890d1e1a5436380ed01ce0f341c288b309d6275a064c285001e0bb4090805706160ae45da889b070a0e2c11d8177052e) (ReplayFast.packedGroup 6 0xbbc34a82bf0eb601bc18f84c7054e0d64005406f88ae19c2029c0410dc6003c35382ef003a0cac10b8f1f0716226c4608695180209a4029831f005e131c184886880a71a543388127037e0e645674041803a1a54029889b070a0e2c10280870082244c76181db12ad010600e838b040a1a540298ea5012e1ca41c280870442226c007865b06fe27dc33888d50d1e1a0c178830b021a0a9c0f6837d0dae1f4c10d82e506e2096c020806f0189025e00e86951d4a07bc3974087803a226c1c5820500a61eec1c28695001e021c11f8371012e11742bf86430db1025e1378384808302a402086570142215a020c775012e343c02081ab063605641428d04812f0824141816a80af21d40634053803a003c04b8053057e08fc4fd861b00d6226c1c582811216015c1d981351c7637ac6ab831b02c2207a02bc5230af61fd406683c880a7025c00e800f0f760e141c580530f060ad434786830d1a0bd417982a700ae255c4fd87e9061a08144ab84eb1535015e0078433079e0bb2029c01d11360e2c3dd8097001e0c2c02b805313f61a5430d824b11aa0a0410e84bb0a46190c2bd87f512161a4427f83c880a7015c1c5800f0476138c17686a300a5025e00e82a9012e0afc1c581c505950336291867107261c9a04bc0971dee0bcc341868f0552091c00e800f0f76226c1c2838b043e0d9449382b11e8e1f4c153806d0ce2186c36b806b03e60af40a88186812f007400780878f763bdc341868f05520e2c12c805385920a9a015c6af0d56004460d89fc803b024c068800f003a1b8c78f88c100561d6c11e80870f7a09fc37b80530c2d021e00e86e3005608f4068875b001e1a9c17788c11e3e1a541b086cf012e138c005805385de1a544dc86a7049a0d6416d402b801e007435382ef11823c7c37180d10d2a014c043880307160e1437b8ed906e61b3c143832b00561f7c14686e5032d025e04b809d019a035c4ae4087810e2282061c60f041d014e00e82ef11821b8c38180870e9d0076068869501860074095838b070a1eec029879101e2176c2a986650932244c00e87bb0bb6014c30b80d1070a2bac1b080e50f0603b2078c4a101e21132076c36501cf1d1407640e586c20074029865504b208fc13c80c30f2203441c28aeb07161eec1b2812b06fe1a541808ed91e8e1134250849906e2197c22e842302a603940bf862b01d903961a484250daa03b439b88611b25014e00780d1003a0e1457587bb06ca030c1b083cf01ca088407382a90f060ad41be84590ca20b741228ef900a601bc076cb4701da27e2073c00f01a200741c583611db2039c185805715d606f41c280e50442030c1e886a306ca1a540928ee10322042411e82191e02181477c80531386238c43580ed00df01bc4ec40ed83c622aa073c38b15d63bdc0928be880a723643178410803b030c1b080d10f76072c3c88211003a0aa43c182b500da1134029845901fa0d1430c8149050203b200ec0e70c3200740a4828100ae1874145890a803b039c30c87bb001e3bdc347868305e601b400e812f091e1b5c1e589a105170a2c0c041cb81a21eec061800f07a20f3c0e582a90f060ad434782f500da116421980530c361b5c19183cf07a211340c084f903420f4a0e5c00f01860f441b082c90396015c30e89a10616015c16483cf0d2a186c197823d078a138c1a589170bde06044e1890a865f186c043824b0502087448584f70301072e00783cf07a2091c0e583238f5a21e2164c695054a015c185823b032217642f48296854b1f2414c41cb9dee01b422c812f0c36072a061c36101a2003c0618aeb07160b24092cbf71d661992076c62911b1030e09287bb018603b40a486190502099e314888e824b0d8400782a91dee1a3c341833a81db1eec06180e781ce0c8c77b40e785e60bb2061c00f06c203440618aeb01ca039c15a8ef700ae27ec1da802d120e03b4327860481cf003c351868f0d1a0e2c19782c9055227ec5fb85f681cb0e14092860f052e0b841be40c3801e1a8c1b080c3072a039c15a8057076a087410b80e481cf039c061c00f06c204941cf823b04860ed415a868d076e030c13382a4876f003c09286a301c22d8c1c243b58d461a5418584e30b060484414439f801e049435182a91dee1a3c19782930706099c1be439581ce3bda1b0cae901a10d661778695129e0422068c0d10f5d0a1621c828486971a5429a84f7073e123a00ec535028a007445a41cb83961b5a1a2c32305510cee1c5832f9db2141a191c23b05db184445240e78c36039a16dc6950a6a1c42164c2c9169e0ad2164ced90a1103b635185910bed01b6320806c81a3003c34a838b070a03440ff80ed0dc63c7c46082ef11420dcc0bb82870f7a30041468ad881db0344076838b070a255c2bb826f8bda0df2076c38b03fe0e14007816d11461e0c097817701da09bc1e8847b0796199c4a5861684df22e428440ed8d862b4c28440d181a214d413780ed1e3d0a0e180831b02c20d12104c2091baa088c6e842099bde0fd46f24041850634c46818d1b1a5e33d40208d2c81a30e2c10480cd01a2003c34a826f0dc63c7c46082ef050f1a9c19582170c12138c4e286ef0bde1b92137c385071603441be838b1dea15dc0ed825f975a1cba12dc25b04be0fe41ff8e4e84bf34fc1f88d3a84b70c8c6a041db848e)))) (q (q (ReplayFast.packedGroup 6 0x7ea008c011008220c400882f10d5a1a540b6801d071e009c377839d00a201040178bad0016023401a855b09fe0c3a026c08304020612013c041004e158451a8010804f0144020801102da00741c78bad0016009c01ac02f05e202342ad84c9061e00d42c44027802205b434a801d126e1e0c1c7803109c600bc17886ad0b06014402081131e222eb4005804d0cfe2e541d28057175205e4284808d0ad620f401384d50e961d343cd877110e2165c2408b5880af002c00e893700222eb40b6838f00821e0c01884e300a200bc1788057011a156c18781850f0e1b7c5ac405780a200440b6801d071e002c49b8041009a1e0c01884e3005e0bc427d8c2901190146020801102da00741c7802f05e2002c20f808c809b05b43c1803109c60bc435686950a161e540e186b28097144456d404184be004201ac0dd06f5009e56a88b714ae2b9c3b389e48023009c00887dd003900ae31886371585009e0088357003a08fc5fd8bb505e61a0c347800b06ee24dc015802700ee01043fe8035052605e44d3404180161c9201ac52b0f6a16140078e7280570074008823f176a24dc05c401f806a010456d40119006007c0058377003a24dc34a872f14163a9424e894b0d56004420d870f0e4a2ea407d401f8056090c11d800b003e0074392872f01ce009e02980fd004e123a020c3a707562aea01ac3a907562ab2015cef705e60074154812f0242002c00f87250e5e014c073401f80160ddc00e813317f60ad411d82f50e4a007c05f8954803f25140d6401d806a0074005807f0082272c14880f701a6295405d802b0122007c395804b0dae1a5475283b30e4a0132025c2f100961e0a026c0d7010e0fcc6ed815d1c1d010601a801d01ee002c05d8695003e034c52a802b0ff100d601a82f10f06091c121800b0082012e09f81070f29010601a801f0abe28d201ac7bb0096233c01a806d06d6015a01ac04b13d6111c005804b13d60ddc00f8695009a00d410385a714261aca01ac04d0016012c4f5806d06ee007c34a803504e2126c05e8a1302e209f437c85570b3a069c050851317d23b84284838d07ce1b9a01ac06d003e05c401a856100e100d6005837700da012c0b8827d01f601344f5801f0b1a1a540208075003200d4028838d0d1e01bc13c8e131bbe353407481a113c501d624f89eb027e02dc08581070192278c037c5131d82140c228404d80161b5c02589eb00da06040f4806f040e1afc026406f80da05c402b404d8016081c1bb8f4700561a5430885d90bc60134121810880db007c34a806d176a1a241848bb50d12028c005801f057e01bc1bb80a900e3079c319887a80df13f4318863713be2b141b68a1480db007c34a806d0b4a243400f806d0d2a16942d4806e80db002c1bb87250152015a025c04b003e2ed434482d88097007c025806d03be0ad2036c04b003e157c005812700ea0b3c038837700da1c9404b8ddf02c2353204bc16502e6344203ac68f126101c61d785b08097007c2af804b167a1484397406f9e8e002c1bb82070189013636b837705320a4c30883bd0bca01c413e87cd10ea07c2025c4db003e148c401801f0d2a1b5c04d872e803f1eec00f823f0096268c05189af0f5d012e00f8bb5047e1a3c17889a301460bcc1ab800b04161c34025836700de1a3c1b384a50892013404b406f87760c4a026c6830e59012e00f835709b2057c5da401f803e1b6400f80750096245c02680568097002c1bb820b00de012c0a28009122e031e432831713a901be005891700ae0ddc105806f1a9a05bc709406f924a01bc46b40758a6a007e00f800b018d007e00f80d105520ad416882430d1e1a0c22c83930a0e015c03a804c81a304ec093801f01ca08ec21983c301a1039600f813b1dee1a3c22c80d186ce1cba00fc1470476090c47e801f017f150c3974057905a18bc43f401f828e08ec12188fd005e200c005820b09b6136400f8ba9017e02dc02984a108961b5c77c8056803f1364005820b0d2a03442aa86b306ee03ec0aa818f02ce06bc00f40d189b2136c06840d79bba057470840d188a61cba063c2f10f06049c323808c818b00ac35940a9815205bc0ae8d10815337140b08d1e814708fc0fd860f1775015e1bb807100ae09f2050c9e31035025e03a853302e2213c1b3819e811b068c3ca40879bc2057470a406f867229da036c87f0c5a216a033cb250ae22be2029c0fd0ab60a24019404d9b6205646eb404788b62d1a020c0410c6a18cc318895a8083053c31b863912bd003e3f58601131215b457e400b801e002c36d889b003b0cb47ba804b0551003e00e800f1302011a00ec38b0016331c07a80910552023415c400f8016003c45d800b07420d5a007c00b003a019c005801d001201343dd8ba9001e0a4402082b50dae1a3c3418459114e01e402380a300a60f640368791089a0e2c76e82b71cc1014e1c58edd0a0d011e0058091071501061d0800a803b2784005c00b1efe003c00e800b17da3c94020800b003a1a5478f86ed07150076005801d03fa3e9c7b0800b176e0076007800b003a1a2441582b50272010629a8046803b002c00e86f907160e140e381c9058e0b741c3401d80160e2c0fa800f0d2a007415a868f0d06010429a8797134d010637b872e803b0c84005c093003a003c0208f1f1182226c1c580530d4e) (q (ReplayFast.packedGroup 6 0x29401a80b384d2183c3b48325178a21dc1bc406d84d2183c24882410529000e01380110f6a000c02883ab149e26445488a8315561a6c2e085c30b7e0372028c02700e9000e01380a500ea1ed407a801100da16d405989ab152201445788b2b02ba12c454f83bf0e7a1d643c08c0f080e101427a85d10baa15d40758649000502ce01380750f6a02dc5278a8315563c0c3a5874d0f361dc405940b7804e029403a87b501ea01b4008862b15f2019e2fe85b509622a7c78180b70ea2118c03389c080db1ed45908a6d153a2bdc5a0847f1e061e8c3a6877100d903d635282690c1e083c383808101061d1c0b040ef8c7225d2076c63912c5037609287710f3e02ca036caf700da02cc5a040cd89621a7a05bc51b0d320efc2b88c0e816715c43ff8fba81371d44231806788aa01762e283030841014e11b822d0606288c25a84b708320532015c51b096215c47904027804e157c294807b004e14a4015810f0d721d0c138801b04c2056c11c8137052605d45d74033819a043c294855f010605d42d685b3064a126c019858a8057009c401802b0a5203ec3a1810d01ea194c01b80790c2209d47488e9b0c5637dc2778af880670104188857d06e9009e0b2802700ba0294019838b0c8e2f6c0ba80bf001e161400286f7025500ce019872f0aca2504029405d804e0594052839b08e601741c2827f0dee0dcc0458f3280bb15941cd80330c8e3d8c029837304ca0172029c83315da014a02ec97307061b140ff811080a720cc06f819d13a100ce00886a504d205a430781390e0e0a5c018c081049e16440188ba0804f25e40528033004e1ae40648565024604c40b2869300a62abc07640538022230c029806713da0ebc5c387fa80a7014c11c826102ce19fc114832505560de2013c03304d202dc01380a50c1e2e740aa402792f200cc09881230b22009c13486a502ca00ac307815912ee03bc14b40278d4a1a4c35682f7004e1f02019c9790d7215942a1805d03ae1b741a884c1016617d4019806701fd017635c85650d262abc02e4067821600ca02ec05d0d7225e406e809b02ca019c076c62b164a2d1c55188d315f229c4589816b1489019e2a183b1086e25e40b2878d0a1a03b40ac85bd0f721a5c3158067164a2d1c4698a710fde2912076c0ed02da0a44093416d864a0de478e82dd0ea610fc161416b83d6145425c818b0a79037635282690c1e1c1c14a820f0bea020c2a18ad880bb25e401585650a86125c02e80dc826f08e413087cf01fd037632980790c2200dc67886f680bb159434986a504d21c1c2fa8aaf00ba03742c8813709c9059e193879d1e3a2a3a05bc10d12320f3c2f8409b821a12ec292809b021202da06ec4bf01b905964c086b902a3159c34986b312060544539832880a3014454840dd8d1e1a2c3408269108e03741bc40ff84c203fc3ae897280cf019c5a3407b840616b47e0894100f60612088c1770a860c942a3826504c223240888ee901bd058635282690c1e22a20afc0110ec105763bc874d09a213543368aee821b0be4086415b8aca1a4c294849d01f609c4313820113a211d438d8ea482ab03ec2b286a502a9056613082390529055639d880f04d61d0a08fc3d514be281c1ef8ec10cf61db2017ca41005e099416e8324805f066411c88d102aa047c419802f03b105561bc876d02a31a2433d8eaa829f173416540c98aca089a057c0af01910176040805c82932b44332414397c6037a073c5df0bc22abc0a140e58a4a246430b80e7079e0be421b80e50be2212a0a3c62b036905161c581ff1099050e352896f064d04fe0c68bb31d4904ee29381f7026a06141478b7c81a70044120828d05222df40698135028503561348527064a2e4c06a8580825723ac09541399282149448c876b017e250c1e8855904f504de3448a73108d04d6344867b0dc104be37b8f6f0176024a045c28d011504ae1cd838517b62d14426412992da2f342b0849d12d20c9c34485ea81eb14a407d856504d21a9438386930e7617d409480dd06f21ab417b80f505ce1a4206ec0dd05ca0b52094c269108e25cc17c889281db098414789f501fa03b42f880ad041a05f202ec0b302620ec402e4127847217c40be8325085e0de2092c74d0e2a1de42e28763060a133452e4121816a19bc0cc40b1825202c208ec60f04fd04361308b7c819b033448c40278472009a085c0290e9103d62dd80f4821300bc40b410780222cca07dc4bf06cd0386070861a81eb0bf413140f18d561d92076c28d09c103a634d895281cf24642f28b7c81cb12ec292859481af157c11380bc81531a9c05440d38a4e060a068cb930a4e0a3c0c140c98ace006409b8540818b16245c388b8817f12ec2928ae2817b284425d8523107e21a205cc36f168902de0c18c1d009e2c42054c55703a5028e0ad886081430044487409b8a4a1dda04cc2a10565025e21885968123163c538408d86b62b6a043c631149101fe3158934802300443ad89b480ef20cc33240758c562b82038c637158d01be2978b3880db2bdc56e850f1641015e40987b70fae1f143f280990fed01462fe8b2080830eec48240278b76098a00ec64d1dc5004600882f1176a26d2008c011136a2ed403b8225124100460138011003a26d201ac62b16750076307801c804f00443d78803047e066200ec23f023a) (ReplayFast.packedGroup 6 0x9c2af852900f500ae015892e802b0d9400a806e805300a405f40319066113a014c6ab0d261564014402b93660d0443e402980a2089a00bc51b0ae211fc01581b10f461d64273848d090616dc7dd874d0ee6192444885990236064a002c83308a5000e0018005005201c400b86e30f7a092a002c07100620014177869500be25e437a85b90016029435c856110aa039c796405f80e20014001809b015e25e404f86b9047a0bbc2b08831093a240c0a4832700be0b94796409f8006184c301809e80bf0bbc5cf400580e21a5404d89791e3e1b8c122823d000a138c01886f50ef62284083825d1f8900c604d8003016100160388f1f0226026c059807112f23c7c371823d0062001404d811300bd00165f68004806301c478f8113013600c4059c13300bf18ac5a38ae115f229c40318b24806301c44bc86e3047a3c7c089809b05de000c018867d017202cc02f8b090c6e02da02fc0711e3e044c00180b30c56017c42f8af9168e214459240b9800601c44bc86e3047a0bbc018867d013601fc31b86f7016f216c1a18a50816318ac05840b3925223ec49d891b00c62472002c6e305de1d3c00486a50d2a25f43dc870d0b0a003c0028100813f194c04f40b190fe24d41a18a70815f1b8c038409f806e39aa04dc00b00e30744038401d821e07dc05a849d016200741aa407180e2000c0a34071931601c44c080a500e2000c4da838b07360e140f28043013e026c05782330c562914469808b12221c5c0dd40af800601fa04dc27f070a0d941cd864701ca18ac52288d3168e2c4c5028af88117234c08d8ae080eb046c48d40719316022c0388003105e01d41c5838504fe08141b980df0936199404cc64f0c2d022e03a809b000620bc038838506e60d941c581e501322094494891b1276046428e883701161dfc0fc80df0336119c49189cf130d0266001882f00e201d41c583850132026e1a084ce81330dcc1b7864701161bc40fc80af01be3dc40908935033610340d4408b86de23e4412836503ca221c043c11500a501d600180750682030203ac63911d901c60388631137e0d044404071800618c449c4063906e0e04428405189761fb42ff403186522cbc195400383a2000c008803100a2018c1cd8f7f00e2045c4bc838504fe1b6c021808b0c8a04bc3944071806201440318f7f0736000c0088979070a09fc36d81430936066c33283df0116010c32280bb0e521bac3138409027d018e01880511efe000c00880630c621e2a031c03110060e141b7838b03ca0d9400887cb010e12a4029c053122208ac16582c5013e0a6c0dd87310699014e38987190e4611841a681bb05361b22028c03100a20e144da8043016a11ca028c031000625e41c2838b06e63bd42058043858e0b2c10c80b8804f00440218a111092009c09e40439efe02f2018c003002218ac02189ba804f0bec37e400383a2000c44d80310006009c008805100a6029403380630a4e042409d80d3029e0342033c2f70cd2198c24d810280c7009c001803100a2029403a82f708e615847968ea7120618f40818063033611f40db86eb0c4e0e94286832909a218ac1b2874b167622fc5a3406385ee3cb406c810280a7014401882f70006009c0088053021a149c28b876d009a0dd449e857f03ee02643ab405381da014c31c89590bfa25d2029c7a90c7225644b28975075612c454f84af0b6a026a028c6ff006302940018031004e01d402885f90cd22154331849b094618f402986a70a4e145c08f40538a0217f40294051814a00c44bc8003004e014435c805d8a4e04240868f2d10aa302406982c480a3009c0018031014a01d40088051149e26445078aab153a2a0c209836905d616d431b84b114f22974796879f143d014601380030062029403a801100a23cb431e812904a60eac31580530b6a017433585d30f021de43a685c5095e0c0c4cf405d95f21444066405394da2bdc5a08a3f06d22a7c4ce84ae80a30eac038863714ca2ac455e8993142e12c428885b515bd00c607a80a48027183c42a400382a609e418a800306fe0d1c2148027002202944c0839b006204344a0805100ea004c5ed8143071607945ed827f070a00440298a9115562a7431b869914f220cc42e866517ee2a2c31e855316461e92029c4bd075618ac31b8b250a36014c3b8874d02ba09544c9885d1349014e1c581e50b321ae45a3885d03c5004e07785b50c7224fc4b5894d111225643e187bf12fe0bac1d5869900c6288c11b822d096a12dc0094051802204740b480c30102093a018c011004e02940018981073600c402887b5070a0d943158b2500a626445418aab170222ba029c38506ca01740298af880bb26dc57b8b4117022332029c3ab00cd01463da852b15ce2b7450e8acb14f6266c56a85b50c6e0bac1df857103ba2ab456680fd018a09d4746403180221a9408e826902d2183c06187070061000e1e0862b164a18ac00889bb016e0294001805112f2009c1d585b50bfa18ac28d8b470d3218dc0598153062a014c017805d1796234a02ec2790ea2118c22a85c500ba08dc11680dd096a12dc3ec87db144e0d1a06ec22b060e066416584d5013e1d5426f87a711a5014e0ae879f0ee213a40a9831507661f8c52887e100a617143be846304aa2f2c55988b10aba2a242b587ff0d75014e0298dd0816f))) (q (q (ReplayFast.packedGroup 6 0x1e4402d80370cb631fc5ad822318f5016e01b86650cd2105c44e8c7280ab002c03f892e807f1ac433986930cf214342d585050f6900f6349803f09d21ed201bc06b04f200dc02d869318fe2d6c61c8675007a1b447b986d707ea0fa42008c7318ee322c44b889d0c22308416b8064807b01f401e8c730d260fa463b839300aa111c5d9803902ae2f72035c61b00d6322a01bc695014e00dc3098603139a01d461882c5006501d634a821700e900de01b80a7089100de0018217051a029c33d8bf50a7618fc4528037013d01f6010807c814f029c02d8c8b18fe2d6c2f28c7707d21b5a053c05b16b631fc20086d680b7029c2fc805b053201aa057c0f90845029e0538b5a815b0b845ab40a780b602b4057861b0c220a940538c82815f2ddc6738059014d02b6056809b8d2a026a056c69301f20f5c2d484ad0a5611b420b40ab8d2614d4298859f082d029e36b83ed18ed018e5ad83f918e5016623686b10dae029c3668c1509d2016401f80628153038c5c740a38b921bea03ac60d0491016e03a805b18e5026e1c5809a80b7028c055805b182a1ac433b86730d261a5436b83b3143202a40708195013502a634a8b770e72065405440ab8c2201e45bb40a38d260ecc34a80ad01560aec010800b085a11140518b8e815b016c5864075815a1a541248003005627ec30d8074815b1a4c34a80af07160e1407c80ad00061eec059828d042e0b8413b873908da037a059c0ad0cee19cc14b80b308da0382059c09d0163226c4d040ad874a1ac423880ad01622e8c0ca40b18d261a54057c03b07120eac36b40ad813a014444d84aa80a31a4c34a803b07120eb402840a980de181c01d40a788060fe465a40a1806630b204fc72519410276010872a813700ec318806e813315bc259854c8123158c3d08140810f002c49740778cee198202fc05f0dd1005e0058003014d002e03b800b002d01ee59c88c7163e0d3c51b4017802e0cdc0484077970a0ccc00b4075852e0a0413f826680db01d4478406780760eac1c4405f901218ac4084021802e0cd4010403b807626ca029c00313dd013600189bc8077000c01d404781f2019a017c00308f100b6001886c804b000c4d8402386da209a00cc04d1305001600189f8800326d400087bd000a0b2c16280ad055a009403b4005800a156c35586b315d61ef437b800100320ab4160805e803319ec3de856b058e0a8c056836507be19943318481093a12641ba845d0032183c011401990da00d402980470af226c2002c0010ab61aac2a4841d000a1acc33d835f06c6108c05684a1005d0016000841f083a152404e855b005a006417f80f306c6108c15680ad0596001400c86ab00d90006000855b019e0c3a000caeb000100be16382cb08a60abc29c40178006005a010c153004201ec005802e80f700445c240718c5627e2017c00316f6000c01740278006302c1c24021804e0082037c00304ad01b614f859280cf168c569406397922f1c359405f90662d6201ac035165901760018a2880a71a8434c89fe804f004401340518006152a026c89502362792025c003133e26144f3404388de037a019c231006608bc529893e806724bc1178970805f23d453388f08057000c011402984261992013c00310750086001888a803b000c4f9401793f218ac4f740138bbe259a001c7bb0026005c00e80030d5a002c3bd88a104da0de2001c01700260bbc34a801d1372000c45086f502bd007600b80a10025000e00980110006002c00e40178026009c79280170041009e0098003002e009c78f811300521b2c4638af5160e00ac418827280572ce40378a05146d00a60018b3915ea29a456d8063163d009e00982ef002e208c010c01100060076497887d068629a200bc00b0027004c001833d000626d400980a5070a0dcc1c5827f005607fc06f80990cca20cc35c40138006004c0528017003a3dfc09a833f01aa04ec5be876d00ce201a00ec0a5002e26d40098003003a0cfc06a80d704e6149c026851710aa3cb402e862701a20094010401d80062a5c44d811d07160e6c013887d03ca02a456d851f0381005e00b80a5002626d4001801d067e00bc35c401d80060e1402180b504e5005e00188c7002e1ae400180a5136a004c19f806d165a2c7c53481eb1366032456d817f1672046c00a8b070ab62a24598856b1081005600a878e802f26d4009800307160e141cd81e506ca28dc4d988c7002e00a456d811b00a5005e463836503ca021c43e40159e2a3c3a009c051000626cc00b833f136a005454b8af516722cc40198adb00961ae4258869b00062a5c00e801310aa231c59685f9023613cc21584d28067000c294805f0036098411c813705262ebc0198cc704e1017e349855f0a52043c5578743118e14bc51b8041140a2c1a00bc9b5002a000c4d9889b1efe0e2c1c2839b10fa231c0f28365010e28da00ac0031672014400189b5163e2bd402f8a69067e1a6c2b880170d4a09a430780c3002a1c1c54b8b310102145435a8591108603a45cd81eb0902085451088c6802f014400189b3136a2c7c57a805f067e2cb454b8003163e15c402f8153100a202428a801715b61ae40018a69163e05444638ba70ede1e6c35b8b3080bf000c08e838b070a2ce454f81e506ca15c454b85151085014600187d1166900560018014804f) (ReplayFast.packedGroup 6 0x1aca00bcf230029004e0a2838517b6108c390819b0539003e3e380078dae001c00c800f0d26004c332801718e6013c30e80250e7201e466483e519c1005e009809d0dae001c286800f0d620fc400f838b1f82331c01e8bbe80271b5c00d8013006e006c236800f01ee0274003850d003219cc349867907161eec1c281f5113602c4663845d002e1ed436186630d7e03f44d3401b813a1b5c003850d0ce61a4c33c801d0036007c4bd838a803b003c07b80190cee19cc00e8009081e17cc0518034803b0b7c0078eb70d260ecc02780f70dae001c00c82cb003a08d463b8f2d07d60094645401d8dae001c00c800f1866309c1f58c31004a0a3c0b18021183d006e04e86d7000e00640078695194a0fac65a80250036226c015828f0c1e310400e85cf1971006e04e8007001e1a4c34a803d005a28ec5dc40079906009c00380190e72198c03c8c8a800f009c0038019001e1a4c0128665005203dc5bc80ab003605ec040838b005e0ee401f402f8032199433b867900620e8c16f802e806310f4017c2cb1369009600c8024804f001c349803900e613e436b8531113600da003c09d000e003c3f980190cc6026a003c09d000e003c07b821300360204003800f01ee084c00d80310c2200643498c831db60e2c01f83b30c3a3cb420b852a80371b5c007804901121bcc00d82cb0d2a000c005802b005e23d44978033004e0b4a018c00f000e006433b86730cf60a3c37e860f0bee0274236801301621b5c34a801f007618ac6208be5063627e2003c00f190600c4274809d02f2001c5d94031801e1ac43498531011e14aa012c00f0ce6186c1478076803302740078695004a226c015808301021a4c1c486d7003e000c35886730cf200c400c81f7008a05e42d985ad07be31cc30e85070096010c28882e3018d0116012809d003207dc44d86d7003e1ac438580450b5e0b7c6394045801e027401286950d26226c1c480310056020c01d800308fa0f7c06f82e3010a01c200cc0250d2a1a4c04e889b071200c4007802b0106020436b80030ce619e402280cb0c3a172c0238edd0a0e012c2888bc119862fbc00c84f1063233941ef8c9a808f1a4c007809d0d2a009444d802b071200c404180030d62011c342801901b601342d683df18dd013634a8693013a009444d838906621b5c00f863d0a1a149c0258f030e961e6c17489c0808f1a4c34a80450196172c5d94045804a027444d803f8dae00de00f8c7280631a4c34a8ab70122271c1284025813a003c358867b0d2619e40188179004a2c0c5c587bd1432223402b40258d2600c4295800f013a00dc20b856b0d2a05ec1c5803b004a18c4037802b0106143400183df009a31bc5ee8c1107022754007808506320c74147873e806f0274007803102f60e2c36b801f002631ca018c09d001e19cc34986950cf200c40418c830f6a00b41c287bb07be1412018c00b001e1a4c34a804913a60b2c58d80a08027003c3498c4c801f011400780130dae00c41f683f907fe00dc01f849d197d011600986d700621a4c0078037008a12741d98062801f004c36b80310a1a00dc33986930cf21ed4283800f008b19a4332889d113d003e009850d0d26245c0c180130dae00c420186730a1a1a4c3da8679001e141c02c846f122e00dc34a800b005a061458d81f512a21afa018cb510062004c36b80370cd219945b583e507e22d9444e8b608063004c286809d030a000c00786b10d261a542d180470f6a00b44718a19020a0e1418d80ac80272d6c0188c83001e00dc27c80390b3e19a4009866480731a4c27c852a80631b5c0188039007f1a4c1d98c7280631b5c0188c7300730f8c63b403198ee1b5c01b83e90062127463f40318dae0fa463f86d707de322c641800f08de00dc01880010b0d00c6222800f0d2614d406586b10d2a00c479a8eb3039e1e22018c44508761a4c29a852b09d21ac450c842d006e14dc01882cd18f602a40a9806108be0e4404a8741008a239c369805f078e171c30b827910c200e45bf817703aa2e0a010c5cf0069005e00586930d2a221c58d806d1781003e5ad803f0ce619e400784e90a0a105c23686d7190e005c010809d0a4e06cc00f8385071607fc057817701be0b845ee8c391766316c0f0814b1eb6105200fc6930d2a019a00bcc730d260ecc01b803f0942003c33986790a0a105c04e8527036611b435886930d2a3af41c985930876111c152830f02fa00ac0fa84cb002d003e5ad803f006e003c0288ce5003e331434986d70a560f8c24e83b31965007e3498b710dae14ac659849d003d01460078b5b007e01ac6628b7100aa32ca007cb5b007e003c028806517ce01ae1f686d680cb2dc45f2805587f21b5a028c00f013a00fc01b805117dd003e01f8037001e13b404e8c8300a31a4c2958693093a226c1d9805118e5003e01f80550d6219dc339867b0d261a5433c809d00961eec5ed83850716003c295835d01e2060c380846b08b9015602a805b9136027202ac695009500fe01f8b51006e19a4332803f00aa2fac20b86d7113a0fd45f24055807e00dc332866900262d4436b8beb07d22f9a01fc0370cd2199402a8013007e1a4c34a809d00ca2dcc5b7805b16c9019604e86690cca004c36b86930d2a31dc1f48cd919ba016e29584f11136012a02ac0370cd201543078279082e)) (q (ReplayFast.packedGroup 4 0x3e00780098d5a00341a98b470d72006c592800900522b843d98016801300244dd80290115003635580010032156c22040098022002c49a400591a60d3c00240079302001c4d18092800f260404980090f7a247c1c28aff0d820a4400684ea80030004013805b14d1000604e89b5000e0d4c58f8b3900262bd42b88001146e009c534800313de008c4c6807b03121e8c0fa812d039a125456d808d012e2aea003c01315ea2c7c00a8001146e2ce400388c70c8e2b6c5c0836d00a5004e000800313de007403d83530042000c4f7801d000201ec1a9800b125e00940bf84c3146e2ce41b6869d0dae2c7c0138a69157612142bc872f0f5e15ac0094025898613a40a980010ab20e5c3f383130f261ccc091804108ca10fc4da8239059500760008a37167227bc1b6869d163e005417580071e260d4c56d8099174a1e7c0d2834d0c3e2cc200ac02d13650006000809d005a009c534889b136600744638353004e29a459c8b1f00522b6c08d838b03ca05fc00a401d803a003c01240018d720004052402596722c7c01586ad157600941a986f115b6263c36b402d8022021a015c58d0ad615c4034862115e900a629f86b8804f0dfc02e80110075001e0038798804b001c4d64021800e06e200fc0071d5500760038a2e8037001c7524019800e) (ReplayFast.packedGroup 2 0x618ac0004003800627e40028a7100160cc449a8011137500160048a45001a0d4c5a3805b164a00145a3800d00b6078c59286d706a626d400386f1003e265c5704009801a0d4c5a380091efe2c940f1800f15821b5c4c7878515c1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24551 : (runProg 6 (evenMask 217) (s24551,get4 s24551 0) p24551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h46 h54 h60 h64 h75 h79 h88 h94 h100 h114 h117 h124 h127 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s24551 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4680 u114 114) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z802,Z5513,Z802,Z802⟩,⟨Z1837,Z6268,Z1837,Z1837⟩,⟨Z2672,Z7366,Z2672,Z2672⟩⟩,⟨⟨Z181,(R (R Z4901 u60 60) u124 124),Z181,Z181⟩,⟨(R u28 Z979 28),(R Z5675 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2030,(R (R Z6516 u24 24) u88 88),Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z7811,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5129 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z5822 u127 127),Z1288,Z1288⟩,⟨Z2236,(R Z6731 u75 75),Z2236,Z2236⟩,Z3458⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R Z5321 u114 114),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u28 Z1612 28),Z6040,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2438,Z6941,Z2438,Z2438⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4764 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z5558 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1918 u117 117),(R (R Z6358 u24 24) u88 88),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u54 Z2729 54),(R (R Z7490 u24 24) u88 88),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z267,(R Z4975 u117 117),Z267,Z267⟩,⟨Z1038,(R (R Z5702 u100 100) u117 117),Z1038,Z1038⟩,⟨Z2072,Z6598,Z2072,Z2072⟩,(R u57 Z3033 57)⟩,⟨⟨Z469,(R Z5168 u117 117),Z469,Z469⟩,⟨Z1378,(R (R Z5845 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2260,Z6785,Z2260,Z2260⟩,Z3586⟩,⟨⟨(R Z646 u79 79),(R Z5391 u114 114),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1703 65),Z6092,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,(R Z7049 u75 75),Z2487,Z2487⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4814 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z902,(R Z5580 u127 127),Z902,Z902⟩,⟨Z1959,Z6418,Z1959,Z1959⟩,⟨Z2827,Z7624,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5040 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R (R (R Z5748 u60 60) u117 117) u124 124),Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6636,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3320⟩,⟨⟨Z490,Z5208,Z490,Z490⟩,⟨(R u28 Z1408 28),(R (R (R Z5868 u60 60) u124 124) u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6835 u24 24) u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3665⟩,⟨⟨Z682,(R (R (R Z5417 u60 60) u124 124) u127 127),Z682,Z682⟩,⟨Z1787,Z6154,Z1787,Z1787⟩,⟨(R u54 Z2572 54),(R Z7183 u75 75),(R u54 Z2572 54),(R u54 Z2572 54)⟩,(R (R Z4246 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4866 u60 60) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,(R Z5634 u117 117),Z945,Z945⟩,⟨(R u7 Z1992 7),Z6464,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z7725 u24 24) u88 88),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z334,Z5063,Z334,Z334⟩,⟨(R u71 Z1172 71),(R (R (R Z5784 u60 60) u117 117) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,Z6682,Z2185,Z2185⟩,Z3384⟩,⟨⟨(R u28 Z554 28),(R (R Z5266 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1497 u94 94),Z5998,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2388 126),Z6870,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3735⟩,⟨⟨(R u7 Z723 7),(R (R Z5462 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,(R Z6198 u75 75),Z1821,Z1821⟩,⟨Z2646,(R Z7263 u75 75),Z2646,Z2646⟩,(R (R Z4545 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4687 u60 60) u114 114) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u79 79),(R Z5524 u100 100),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1871,Z6292,Z1871,Z1871⟩,⟨Z2679,(R (R Z7437 u24 24) u88 88),Z2679,Z2679⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4935 u60 60) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z990 28),(R (R Z5683 u100 100) u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2044,(R (R Z6524 u24 24) u88 88),Z2044,Z2044⟩,⟨(R u121 Z2960 121),Z7825,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5134 u100 100) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5827 u114 114) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2240 u75 75),Z6744,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3498⟩,⟨⟨Z599,(R Z5346 u114 114),Z599,Z599⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z6050,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6974,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z5563,Z859,Z859⟩,⟨(R Z1922 u117 117),Z6380,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7562,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z271,(R (R Z4989 u60 60) u124 124),Z271,Z271⟩,⟨Z1049,(R (R Z5706 u100 100) u127 127),Z1049,Z1049⟩,⟨(R Z2079 u100 100),Z6606,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z477,(R (R Z5176 u60 60) u124 124),Z477,Z477⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z5850 u60 60) u124 124),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2281,(R (R Z6795 u24 24) u88 88),Z2281,Z2281⟩,Z3595⟩,⟨⟨(R Z651 u79 79),(R Z5399 u117 117),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1724,Z6108,Z1724,Z1724⟩,⟨Z2498,Z7078,Z2498,Z2498⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4834 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z912 u114 114),(R (R Z5584 u60 60) u124 124),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1968,Z6428,Z1968,Z1968⟩,⟨Z2843,Z7663,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z316 7),(R Z5047 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5757 u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z6646,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3324⟩,⟨⟨Z514,(R Z5221 u127 127),Z514,Z514⟩,⟨(R (R u28 Z1420 28) u60 60),(R (R (R Z5872 u60 60) u124 124) u127 127),(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨Z2336,Z6849,Z2336,Z2336⟩,Z3692⟩,⟨⟨Z693,(R Z5427 u117 117),Z693,Z693⟩,⟨Z1791,Z6164,Z1791,Z1791⟩,⟨Z2619,(R Z7198 u75 75),Z2619,Z2619⟩,Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4875 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,(R (R (R Z5641 u60 60) u114 114) u124 124),Z952,Z952⟩,⟨(R u7 Z1997 7),Z6480,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R Z7729 u24 24) u88 88),(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5067 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5791,Z1235,Z1235⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,Z3390⟩,⟨⟨(R u28 Z558 28),Z5287,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1557,Z6008,Z1557,Z1557⟩,⟨(R u126 Z2394 126),Z6880,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3741⟩,⟨⟨Z771,(R Z5480 u127 127),Z771,Z771⟩,⟨Z1825,(R Z6212 u75 75),Z1825,Z1825⟩,⟨Z2655,(R Z7268 u75 75),Z2655,Z2655⟩,(R Z4574 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4715 u60 60) u117 117) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z5531 u100 100) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R (R Z6306 u24 24) u88 88),Z1888,Z1888⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z7456,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4952,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1012,(R (R (R Z5691 u60 60) u100 100) u124 124),Z1012,Z1012⟩,⟨Z2053,(R (R Z6532 u24 24) u88 88),Z2053,Z2053⟩,⟨(R u121 Z2964 121),Z7832,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z436 u75 75),(R Z5142 u114 114),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1339 u94 94),(R Z5832 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2244,(R Z6755 u75 75),Z2244,Z2244⟩,Z3519⟩,⟨⟨Z620,(R (R (R Z5361 u60 60) u100 100) u124 124),Z620,Z620⟩,⟨(R u1 Z1672 1),(R (R Z6060 u24 24) u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,(R (R Z6985 u24 24) u88 88),Z2461,Z2461⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4797 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,(R Z5571 u127 127),Z877,Z877⟩,⟨(R u54 Z1927 54),Z6394,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R (R Z7586 u24 24) u88 88),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z291,(R (R Z5010 u60 60) u124 124),Z291,Z291⟩,⟨Z1070,(R (R Z5723 u60 60) u124 124),Z1070,Z1070⟩,⟨(R u57 Z2086 57),Z6616,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3205 126)⟩,⟨⟨Z481,(R (R Z5185 u60 60) u124 124),Z481,Z481⟩,⟨(R u28 Z1395 28),(R (R (R (R Z5858 u60 60) u114 114) u117 117) u124 124),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6813,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3642⟩,⟨⟨Z657,(R Z5405 u114 114),Z657,Z657⟩,⟨Z1756,Z6124,Z1756,Z1756⟩,⟨(R Z2505 u128 128),(R (R Z7124 u24 24) u88 88),(R Z2505 u128 128),(R Z2505 u128 128)⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4848 u100 100) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z916 u114 114),(R (R Z5606 u60 60) u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1975 u118 118),Z6436,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2858,(R (R Z7708 u24 24) u88 88),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),(R Z5051 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z5768 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6656,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3351⟩,⟨⟨Z519,(R (R Z5245 u60 60) u124 124),Z519,Z519⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5962 u75 75),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2345,Z6857,Z2345,Z2345⟩,Z3712⟩,⟨⟨(R Z704 u94 94),(R Z5437 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1808,(R Z6174 u75 75),Z1808,Z1808⟩,⟨Z2634,(R (R (R Z7240 u24 24) u75 75) u88 88),Z2634,Z2634⟩,(R (R Z4362 u60 60) u124 124)⟩⟩,⟨⟨⟨Z159,(R Z4885 u117 117),Z159,Z159⟩,⟨Z966,(R (R (R Z5648 u60 60) u117 117) u124 124),Z966,Z966⟩,⟨(R u71 Z2013 71),(R (R Z6500 u24 24) u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7777,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5086 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1268 121),(R (R Z5800 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6712,Z2207,Z2207⟩,Z3427⟩,⟨⟨(R u28 Z565 28),(R (R (R Z5301 u60 60) u114 114) u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1581,Z6016,Z1581,Z1581⟩,⟨Z2407,(R (R (R Z6906 u24 24) u75 75) u88 88),Z2407,Z2407⟩,Z3759⟩,⟨⟨Z780,(R (R Z5498 u114 114) u127 127),Z780,Z780⟩,⟨Z1829,(R Z6224 u75 75),Z1829,Z1829⟩,⟨Z2660,(R Z7284 u75 75),Z2660,Z2660⟩,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4748,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z5541 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,Z6332,Z1897,Z1897⟩,⟨(R (R Z2717 u100 100) u124 124),Z7464,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4966,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z5698 u100 100) u117 117),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2059,Z6584,Z2059,Z2059⟩,⟨(R u57 Z3029 57),Z7849,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z456,(R Z5153 u117 117),Z456,Z456⟩,⟨(R u28 Z1347 28),(R (R (R Z5837 u60 60) u124 124) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2251,(R Z6760 u75 75),Z2251,Z2251⟩,Z3569⟩,⟨⟨Z631,(R Z5378 u117 117),Z631,Z631⟩,⟨(R u65 Z1695 65),Z6076,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7005,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4809 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z891,(R (R Z5576 u114 114) u127 127),Z891,Z891⟩,⟨Z1937,(R (R Z6406 u24 24) u88 88),Z1937,Z1937⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7609,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z295,(R (R Z5027 u60 60) u124 124),Z295,Z295⟩,⟨(R Z1075 u117 117),(R Z5740 u114 114),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2095 57),Z6626,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z485,(R (R Z5190 u60 60) u124 124),Z485,Z485⟩,⟨(R u28 Z1400 28),(R (R (R (R Z5862 u60 60) u114 114) u124 124) u127 127),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2310,Z6825,Z2310,Z2310⟩,Z3649⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5412 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6138,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2547 121),Z7163,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4856,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z938,(R (R Z5623 u60 60) u124 124),Z938,Z938⟩,⟨(R u7 Z1984 7),Z6448,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7715 u24 24) u88 88),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5055 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5776 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,Z6674,Z2175,Z2175⟩,Z3372⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5256 u60 60) u100 100) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1487,Z5984,Z1487,Z1487⟩,⟨(R u126 Z2380 126),Z6864,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3718⟩,⟨⟨(R u7 Z716 7),Z5454,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u100 100),(R Z6184 u75 75),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2642,(R (R (R Z7247 u24 24) u75 75) u88 88),Z2642,Z2642⟩,(R (R Z4461 u60 60) u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z4890 u114 114) u117 117),Z164,Z164⟩,⟨Z970,(R (R (R Z5661 u60 60) u100 100) u124 124),Z970,Z970⟩,⟨(R u71 Z2021 71),(R (R Z6508 u24 24) u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z7801,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5113 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5812 u60 60) u117 117) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,Z6723,Z2220,Z2220⟩,Z3443⟩,⟨⟨Z587,(R (R (R Z5308 u60 60) u117 117) u124 124),Z587,Z587⟩,⟨(R (R Z1603 u79 79) u127 127),Z6024,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2427,Z6920,Z2427,Z2427⟩,Z3776⟩,⟨⟨Z798,(R (R (R Z5504 u60 60) u117 117) u124 124),Z798,Z798⟩,⟨Z1833,Z6240,Z1833,Z1833⟩,⟨Z2666,Z7298,Z2666,Z2666⟩,(R Z4646 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4682 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z803,(R Z5515 u114 114),Z803,Z803⟩,⟨Z1838,Z6272,Z1838,Z1838⟩,⟨Z2673,Z7373,Z2673,Z2673⟩⟩,⟨⟨Z184,Z4904,Z184,Z184⟩,⟨Z980,(R (R (R Z5678 u60 60) u100 100) u124 124),Z980,Z980⟩,⟨Z2035,(R (R Z6518 u24 24) u88 88),Z2035,Z2035⟩,⟨(R u121 Z2957 121),Z7812,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5130 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1290 28),(R (R Z5824 u114 114) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2237 u75 75),Z6735,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3469⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R Z5325 u60 60) u124 124),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z6042,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R Z2449 u79 79),Z6943,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z5559,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R (R Z6360 u24 24) u88 88),Z1919,Z1919⟩,⟨Z2735,Z7493,Z2735,Z2735⟩⟩,⟨⟨Z268,(R Z4978 u127 127),Z268,Z268⟩,⟨Z1044,(R (R (R (R Z5703 u60 60) u100 100) u117 117) u124 124),Z1044,Z1044⟩,⟨Z2076,Z6600,Z2076,Z2076⟩,(R u121 Z3058 121)⟩,⟨⟨Z470,(R (R Z5170 u60 60) u124 124),Z470,Z470⟩,⟨Z1385,(R Z5847 u117 117),Z1385,Z1385⟩,⟨Z2269,Z6786,Z2269,Z2269⟩,Z3589⟩,⟨⟨(R Z647 u79 79),(R Z5393 u117 117),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1706,Z6100,Z1706,Z1706⟩,⟨Z2489,Z7059,Z2489,Z2489⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4822 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,(R Z5581 u117 117),Z904,Z904⟩,⟨Z1961,Z6420,Z1961,Z1961⟩,⟨Z2830,(R (R Z7636 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5043 u114 114) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5750 u60 60) u124 124),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2121 121),Z6638,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3321⟩,⟨⟨Z491,Z5209,Z491,Z491⟩,⟨(R u28 Z1411 28),(R (R (R Z5869 u60 60) u117 117) u124 124),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R Z2321 u61 61),(R (R Z6837 u24 24) u88 88),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3670⟩,⟨⟨Z685,Z5420,Z685,Z685⟩,⟨Z1788,Z6158,Z1788,Z1788⟩,⟨(R u54 Z2579 54),(R (R (R Z7191 u24 24) u75 75) u88 88),(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R (R Z4247 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,(R (R Z5636 u60 60) u124 124),Z947,Z947⟩,⟨(R u7 Z1993 7),Z6468,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R Z7726 u24 24) u88 88),(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z5064,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z5785 u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,Z6688,Z2186,Z2186⟩,Z3385⟩,⟨⟨Z555,(R (R Z5275 u60 60) u124 124),Z555,Z555⟩,⟨(R Z1498 u94 94),Z6000,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2390 126),Z6874,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3737⟩,⟨⟨(R u7 Z725 7),(R Z5463 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z6200 u75 75),Z1822,Z1822⟩,⟨Z2647,(R Z7265 u75 75),Z2647,Z2647⟩,(R (R Z4547 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4688 u60 60) u114 114) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z807 u79 79),(R Z5525 u100 100),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1873,Z6296,Z1873,Z1873⟩,⟨Z2682,(R (R Z7440 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨(R Z191 u100 100),(R Z4946 u114 114),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z999,(R (R (R Z5685 u60 60) u100 100) u124 124),Z999,Z999⟩,⟨Z2047,(R (R Z6526 u24 24) u88 88),Z2047,Z2047⟩,⟨(R u121 Z2961 121),Z7826,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5136 u60 60) u100 100) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5828 u117 117),Z1322,Z1322⟩,⟨(R Z2241 u75 75),(R Z6749 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3501⟩,⟨⟨Z609,(R Z5348 u117 117),Z609,Z609⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z6052,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6976,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4780 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5564 u60 60) u124 124),Z864,Z864⟩,⟨(R Z1923 u117 117),Z6382,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z7567 u24 24) u88 88),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z288,(R Z4990 u127 127),Z288,Z288⟩,⟨Z1050,(R (R (R (R Z5707 u60 60) u100 100) u124 124) u127 127),Z1050,Z1050⟩,⟨Z2080,Z6610,Z2080,Z2080⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z478,(R (R Z5179 u114 114) u117 117),Z478,Z478⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R (R Z5852 u60 60) u124 124) u127 127),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z6807 u24 24) u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3596⟩,⟨⟨Z652,(R (R Z5401 u60 60) u124 124),Z652,Z652⟩,⟨Z1726,Z6112,Z1726,Z1726⟩,⟨(R Z2501 u128 128),Z7079,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4836 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u114 114),(R Z5585 u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1971 u118 118),Z6430,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2850,(R (R Z7701 u24 24) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z317 7),Z5048,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z5759 u60 60) u124 124),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z6648,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3325⟩,⟨⟨Z515,Z5222,Z515,Z515⟩,⟨Z1461,Z5956,Z1461,Z1461⟩,⟨Z2339,Z6851,Z2339,Z2339⟩,Z3707⟩,⟨⟨(R Z701 u94 94),(R (R Z5429 u60 60) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1802,Z6166,Z1802,Z1802⟩,⟨Z2620,(R Z7207 u75 75),Z2620,Z2620⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R (R Z5642 u114 114) u127 127),Z958,Z958⟩,⟨(R u71 Z2007 71),Z6484,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),(R (R Z7732 u24 24) u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5069 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z5792 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6700,Z2194,Z2194⟩,Z3422⟩,⟨⟨(R u28 Z560 28),(R (R Z5296 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1560,Z6010,Z1560,Z1560⟩,⟨Z2401,(R (R Z6890 u24 24) u88 88),Z2401,Z2401⟩,Z3754⟩,⟨⟨Z774,(R Z5487 u127 127),Z774,Z774⟩,⟨Z1826,(R Z6214 u75 75),Z1826,Z1826⟩,⟨Z2656,(R Z7270 u75 75),Z2656,Z2656⟩,(R (R Z4582 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4716 u60 60) u117 117) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z5538 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R (R Z6308 u24 24) u88 88),Z1893,Z1893⟩,⟨(R (R Z2714 u114 114) u124 124),Z7457,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4953,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5692 u100 100) u127 127),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2054,Z6570,Z2054,Z2054⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7843,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,(R Z5144 u117 117),Z440,Z440⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5833 u60 60) u117 117) u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2246,(R Z6756 u75 75),Z2246,Z2246⟩,Z3563⟩,⟨⟨Z621,(R (R Z5371 u60 60) u124 124),Z621,Z621⟩,⟨(R u65 Z1689 65),Z6066,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,(R (R Z6988 u24 24) u88 88),Z2463,Z2463⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z879,(R (R Z5573 u114 114) u117 117),Z879,Z879⟩,⟨Z1928,Z6398,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z7587 u24 24) u88 88),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z292,(R Z5015 u114 114),Z292,Z292⟩,⟨(R Z1072 u117 117),(R (R Z5730 u60 60) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),Z6618,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,⟨⟨Z482,(R Z5187 u117 117),Z482,Z482⟩,⟨(R u28 Z1396 28),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6814,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3644⟩,⟨⟨Z663,(R (R (R Z5406 u60 60) u114 114) u124 124),Z663,Z663⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z6126 u24 24) u88 88),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2506 u128 128),(R (R Z7127 u24 24) u88 88),(R Z2506 u128 128),(R Z2506 u128 128)⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4852,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5611 u114 114),Z917,Z917⟩,⟨(R Z1976 u118 118),Z6440,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7712 u24 24) u88 88),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5052 u60 60) u117 117) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5770 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6660,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3353⟩,⟨⟨Z546,(R Z5246 u127 127),Z546,Z546⟩,⟨(R (R Z1472 u30 30) u61 61),Z5968,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2346,Z6858,Z2346,Z2346⟩,Z3713⟩,⟨⟨(R u7 Z707 7),(R Z5439 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1813 u100 100),(R Z6176 u75 75),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2635,(R (R (R Z7241 u24 24) u75 75) u88 88),Z2635,Z2635⟩,Z4390⟩⟩,⟨⟨⟨Z160,Z4886,Z160,Z160⟩,⟨Z967,(R (R Z5649 u117 117) u127 127),Z967,Z967⟩,⟨(R u71 Z2016 71),(R (R Z6502 u24 24) u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z7791,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5098 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),(R Z5804 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,(R Z6714 u75 75),Z2210,Z2210⟩,Z3428⟩,⟨⟨(R u28 Z566 28),Z5304,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1584,Z6018,Z1584,Z1584⟩,⟨Z2413,(R Z6909 u75 75),Z2413,Z2413⟩,Z3760⟩,⟨⟨Z795,(R (R Z5501 u60 60) u124 124),Z795,Z795⟩,⟨Z1830,(R Z6226 u75 75),Z1830,Z1830⟩,⟨Z2661,(R Z7286 u75 75),Z2661,Z2661⟩,(R (R Z4614 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4749 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z5547 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,Z6334,Z1898,Z1898⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z7465,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4967 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5699 u100 100),Z1023,Z1023⟩,⟨Z2064,Z6586,Z2064,Z2064⟩,⟨(R u57 Z3030 57),Z7851,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z459,(R (R Z5155 u60 60) u124 124),Z459,Z459⟩,⟨(R u28 Z1349 28),(R (R Z5839 u114 114) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2253,Z6766,Z2253,Z2253⟩,Z3570⟩,⟨⟨Z632,(R (R Z5380 u60 60) u124 124),Z632,Z632⟩,⟨(R u65 Z1698 65),Z6080,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7028,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4811 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z892,(R Z5577 u117 117),Z892,Z892⟩,⟨Z1951,(R (R Z6408 u24 24) u88 88),Z1951,Z1951⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7610,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z296,(R (R Z5034 u60 60) u124 124),Z296,Z296⟩,⟨Z1076,(R (R (R Z5741 u60 60) u114 114) u124 124),Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6628,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z486,(R (R (R Z5192 u60 60) u124 124) u127 127),Z486,Z486⟩,⟨(R u28 Z1402 28),(R (R (R Z5864 u60 60) u117 117) u124 124),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6831 u24 24) u88 88),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3651⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5413 u60 60) u117 117) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6142,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2548 121),Z7164,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4857 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z940,Z5625,Z940,Z940⟩,⟨(R u7 Z1986 7),(R (R Z6450 u24 24) u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,(R (R Z7717 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z329 71),Z5058,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5777 u60 60) u114 114) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z6676,Z2177,Z2177⟩,Z3373⟩,⟨⟨Z551,(R Z5262 u114 114),Z551,Z551⟩,⟨Z1490,(R (R Z5986 u24 24) u88 88),Z1490,Z1490⟩,⟨(R u126 Z2382 126),Z6865,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3719⟩,⟨⟨(R u7 Z719 7),(R Z5458 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1817,(R Z6188 u75 75),Z1817,Z1817⟩,⟨Z2643,(R Z7257 u75 75),Z2643,Z2643⟩,(R (R Z4463 u60 60) u124 124)⟩⟩,⟨⟨⟨Z165,(R Z4891 u114 114),Z165,Z165⟩,⟨Z973,(R (R (R Z5670 u60 60) u100 100) u124 124),Z973,Z973⟩,⟨(R u71 Z2022 71),(R (R Z6510 u24 24) u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z7808,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R (R Z5125 u60 60) u124 124),Z387,Z387⟩,⟨(R u121 Z1277 121),(R (R Z5814 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,Z6725,Z2221,Z2221⟩,Z3451⟩,⟨⟨Z590,(R (R Z5310 u60 60) u124 124),Z590,Z590⟩,⟨(R (R Z1604 u79 79) u127 127),Z6030,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2428,Z6923,Z2428,Z2428⟩,Z3780⟩,⟨⟨Z799,(R (R Z5505 u117 117) u127 127),Z799,Z799⟩,⟨Z1834,Z6248,Z1834,Z1834⟩,⟨Z2667,Z7302,Z2667,Z2667⟩,(R Z4650 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4685 u60 60) u114 114) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,(R Z5517 u117 117),Z804,Z804⟩,⟨Z1839,Z6276,Z1839,Z1839⟩,⟨Z2676,(R (R Z7435 u24 24) u88 88),Z2676,Z2676⟩⟩,⟨⟨Z188,(R Z4917 u117 117),Z188,Z188⟩,⟨(R u28 Z984 28),(R (R Z5679 u100 100) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2041,(R (R Z6520 u24 24) u88 88),Z2041,Z2041⟩,⟨(R u121 Z2958 121),Z7813,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5131 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1291 28),(R Z5825 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2238 u75 75),Z6740,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3471⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z5334 u114 114),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z6044,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6963,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4766 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z5561,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),Z6370,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2738,(R (R Z7518 u24 24) u88 88),Z2738,Z2738⟩⟩,⟨⟨Z269,(R Z4985 u114 114),Z269,Z269⟩,⟨Z1046,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1046,Z1046⟩,⟨(R Z2077 u100 100),Z6602,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3059 121)⟩,⟨⟨Z472,(R Z5171 u127 127),Z472,Z472⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R (R Z5848 u60 60) u117 117) u124 124),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2272,Z6788,Z2272,Z2272⟩,Z3591⟩,⟨⟨(R Z649 u79 79),(R (R Z5395 u60 60) u124 124),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1712,(R Z6102 u75 75),Z1712,Z1712⟩,⟨Z2493,Z7073,Z2493,Z2493⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4825 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,(R (R (R Z5582 u60 60) u117 117) u124 124),Z907,Z907⟩,⟨Z1963,Z6422,Z1963,Z1963⟩,⟨Z2836,(R (R Z7639 u24 24) u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z309 7),(R Z5044 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5751 u127 127),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z6642,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3322⟩,⟨⟨Z492,Z5217,Z492,Z492⟩,⟨(R u28 Z1415 28),(R (R Z5870 u117 117) u127 127),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2325,(R (R Z6838 u24 24) u88 88),Z2325,Z2325⟩,Z3689⟩,⟨⟨Z689,Z5423,Z689,Z689⟩,⟨Z1789,Z6160,Z1789,Z1789⟩,⟨(R Z2584 u58 58),(R Z7193 u75 75),(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R (R Z4248 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4869,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z948,(R (R Z5639 u114 114) u117 117),Z948,Z948⟩,⟨(R u7 Z1995 7),Z6472,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R Z7727 u24 24) u88 88),(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z5065,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R Z5786 u60 60) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,Z6690,Z2187,Z2187⟩,Z3386⟩,⟨⟨(R u28 Z556 28),(R (R Z5283 u60 60) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1553,Z6002,Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6876,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3738⟩,⟨⟨Z758,(R (R Z5471 u60 60) u124 124),Z758,Z758⟩,⟨Z1823,(R Z6202 u75 75),Z1823,Z1823⟩,⟨Z2649,(R Z7266 u75 75),Z2649,Z2649⟩,(R (R Z4548 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4710 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z808 u79 79),(R (R Z5528 u100 100) u117 117),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1879,Z6300,Z1879,Z1879⟩,⟨Z2685,(R (R Z7443 u24 24) u88 88),Z2685,Z2685⟩⟩,⟨⟨(R Z193 u100 100),(R Z4948 u117 117),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1000,(R (R Z5686 u100 100) u127 127),Z1000,Z1000⟩,⟨Z2048,(R (R Z6528 u24 24) u88 88),Z2048,Z2048⟩,⟨(R u121 Z2962 121),Z7827,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5137 u100 100) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5829,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2242,(R Z6752 u75 75),Z2242,Z2242⟩,Z3503⟩,⟨⟨Z615,(R (R Z5350 u60 60) u124 124),Z615,Z615⟩,⟨Z1659,Z6056,Z1659,Z1659⟩,⟨Z2454,Z6977,Z2454,Z2454⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4782 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z5565 u127 127),Z873,Z873⟩,⟨Z1924,Z6386,Z1924,Z1924⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7582 u24 24) u88 88),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z289,(R (R Z4998 u100 100) u117 117),Z289,Z289⟩,⟨Z1051,(R (R Z5715 u60 60) u124 124),Z1051,Z1051⟩,⟨(R Z2081 u100 100),Z6612,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z479,(R Z5180 u114 114),Z479,Z479⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R (R Z5855 u60 60) u114 114) u124 124),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R Z2290 u100 100),Z6810,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3613⟩,⟨⟨Z653,(R Z5403 u114 114),Z653,Z653⟩,⟨Z1729,Z6118,Z1729,Z1729⟩,⟨(R Z2503 u128 128),(R (R Z7119 u24 24) u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4837 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z914 u114 114),(R (R (R Z5586 u60 60) u124 124) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1973 u118 118),Z6432,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2851,(R (R Z7705 u24 24) u88 88),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5049 u60 60) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R (R Z5766 u60 60) u124 124),Z1129,Z1129⟩,⟨Z2145,Z6650,Z2145,Z2145⟩,Z3326⟩,⟨⟨Z517,(R (R Z5233 u60 60) u124 124),Z517,Z517⟩,⟨(R (R Z1469 u30 30) u61 61),Z5958,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2342,Z6852,Z2342,Z2342⟩,Z3708⟩,⟨⟨(R Z702 u94 94),Z5432,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1803,Z6168,Z1803,Z1803⟩,⟨Z2623,(R Z7223 u75 75),Z2623,Z2623⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4882 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R (R Z5645 u60 60) u124 124),Z961,Z961⟩,⟨(R u71 Z2010 71),Z6492,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7769,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5071 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R Z5794 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6708,Z2196,Z2196⟩,Z3424⟩,⟨⟨(R u28 Z562 28),(R (R Z5299 u114 114) u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1566,Z6012,Z1566,Z1566⟩,⟨Z2402,Z6892,Z2402,Z2402⟩,Z3756⟩,⟨⟨Z777,(R (R Z5492 u60 60) u124 124),Z777,Z777⟩,⟨Z1827,(R Z6216 u75 75),Z1827,Z1827⟩,⟨Z2658,(R Z7273 u75 75),Z2658,Z2658⟩,(R (R Z4584 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4745 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5539,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z6318,Z1894,Z1894⟩,⟨(R (R Z2715 u100 100) u114 114),Z7459,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4964 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R (R Z5694 u100 100) u114 114) u117 117),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2055,Z6576,Z2055,Z2055⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7844,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z452,(R (R Z5146 u60 60) u124 124),Z452,Z452⟩,⟨Z1341,(R (R Z5834 u117 117) u127 127),Z1341,Z1341⟩,⟨Z2247,(R Z6757 u75 75),Z2247,Z2247⟩,Z3564⟩,⟨⟨Z623,Z5373,Z623,Z623⟩,⟨(R u65 Z1692 65),Z6068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R (R Z6990 u24 24) u88 88),Z2472,Z2472⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4800,Z35,Z35⟩,⟨Z882,(R Z5574 u114 114),Z882,Z882⟩,⟨Z1931,Z6400,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7601,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z293,(R Z5017 u117 117),Z293,Z293⟩,⟨(R Z1073 u117 117),(R (R Z5736 u60 60) u124 124),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2091 57),Z6622,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3231⟩,⟨⟨Z483,(R (R (R Z5188 u60 60) u117 117) u124 124),Z483,Z483⟩,⟨(R u28 Z1397 28),(R (R (R Z5860 u60 60) u114 114) u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6815,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3645⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5407 u114 114) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1760 u100 100),(R (R Z6128 u24 24) u88 88),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2509 57),Z7137,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4114 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4853 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,(R Z5613 u117 117),Z928,Z928⟩,⟨Z1977,Z6442,Z1977,Z1977⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7713 u24 24) u88 88),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5053 u117 117) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5772 u60 60) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6664,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3355⟩,⟨⟨Z547,(R (R Z5252 u100 100) u114 114),Z547,Z547⟩,⟨Z1484,Z5972,Z1484,Z1484⟩,⟨Z2347,Z6859,Z2347,Z2347⟩,Z3715⟩,⟨⟨(R u7 Z710 7),(R (R Z5441 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1814 u100 100),(R Z6178 u75 75),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2637,(R (R (R Z7243 u24 24) u75 75) u88 88),Z2637,Z2637⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨Z162,(R (R Z4887 u60 60) u124 124),Z162,Z162⟩,⟨Z968,(R (R Z5650 u60 60) u124 124),Z968,Z968⟩,⟨(R u71 Z2018 71),(R (R Z6504 u24 24) u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2950 121),Z7798,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5100 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5805 u60 60) u114 114) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,Z6718,Z2213,Z2213⟩,Z3430⟩,⟨⟨Z583,(R (R Z5305 u60 60) u124 124),Z583,Z583⟩,⟨Z1590,Z6020,Z1590,Z1590⟩,⟨Z2420,(R Z6911 u75 75),Z2420,Z2420⟩,Z3762⟩,⟨⟨Z796,(R Z5502 u127 127),Z796,Z796⟩,⟨Z1831,(R Z6232 u75 75),Z1831,Z1831⟩,⟨Z2663,(R Z7288 u75 75),Z2663,Z2663⟩,(R (R Z4616 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4751,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z5549 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z6348,Z1899,Z1899⟩,⟨(R u54 Z2722 54),Z7480,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4968,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1027,(R (R (R Z5700 u60 60) u100 100) u124 124),Z1027,Z1027⟩,⟨Z2070,Z6588,Z2070,Z2070⟩,(R u57 Z3031 57)⟩,⟨⟨Z460,(R (R Z5163 u60 60) u124 124),Z460,Z460⟩,⟨(R u28 Z1351 28),(R Z5840 u114 114),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2255,Z6767,Z2255,Z2255⟩,Z3581⟩,⟨⟨Z635,Z5383,Z635,Z635⟩,⟨(R u65 Z1700 65),Z6084,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,(R Z7040 u75 75),Z2482,Z2482⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4812 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,Z5578,Z895,Z895⟩,⟨Z1954,Z6414,Z1954,Z1954⟩,⟨Z2825,Z7614,Z2825,Z2825⟩⟩,⟨⟨Z297,(R Z5036 u114 114),Z297,Z297⟩,⟨Z1082,(R (R Z5745 u60 60) u124 124),Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z6632,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3318⟩,⟨⟨Z487,(R Z5204 u117 117),Z487,Z487⟩,⟨(R u28 Z1405 28),(R (R Z5865 u117 117) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6833 u24 24) u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3653⟩,⟨⟨Z679,(R (R Z5414 u117 117) u127 127),Z679,Z679⟩,⟨Z1765,Z6148,Z1765,Z1765⟩,⟨(R (R Z2556 u114 114) u117 117),Z7167,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z87,(R Z4862 u114 114),Z87,Z87⟩,⟨Z942,(R Z5631 u127 127),Z942,Z942⟩,⟨(R u7 Z1987 7),(R (R Z6452 u24 24) u88 88),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,(R (R Z7719 u24 24) u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z332 71),Z5059,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R Z5781 u60 60) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,Z6678,Z2180,Z2180⟩,Z3375⟩,⟨⟨(R u28 Z552 28),(R Z5264 u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1495 u94 94),(R (R Z5988 u24 24) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2384 126),Z6867,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3722⟩,⟨⟨(R u7 Z720 7),(R Z5460 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R (R (R Z6190 u24 24) u75 75) u88 88),Z1819,Z1819⟩,⟨Z2644,(R Z7260 u75 75),Z2644,Z2644⟩,(R (R (R Z4506 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨Z166,(R (R (R Z4892 u60 60) u114 114) u124 124),Z166,Z166⟩,⟨Z974,(R Z5672 u100 100),Z974,Z974⟩,⟨(R u71 Z2023 71),(R (R Z6512 u24 24) u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),Z7809,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5127 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5816 u60 60) u124 124) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6726,Z2223,Z2223⟩,Z3454⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R Z5311 u127 127),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6032,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2429,(R (R Z6935 u24 24) u88 88),Z2429,Z2429⟩,Z3782⟩,⟨⟨Z800,(R (R Z5506 u60 60) u124 124),Z800,Z800⟩,⟨Z1835,(R (R Z6252 u24 24) u88 88),Z1835,Z1835⟩,⟨Z2669,(R (R Z7346 u24 24) u88 88),Z2669,Z2669⟩,(R Z4658 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4686 u60 60) u114 114) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z805 u79 79),(R (R Z5519 u60 60) u124 124),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1842,Z6284,Z1842,Z1842⟩,⟨Z2678,(R (R Z7436 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4919 u60 60) u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z986,(R Z5680 u100 100),Z986,Z986⟩,⟨Z2042,(R (R Z6522 u24 24) u88 88),Z2042,Z2042⟩,⟨(R u121 Z2959 121),Z7823,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5132 u100 100) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1302 28),(R (R (R Z5826 u60 60) u114 114) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2239 u75 75),Z6743,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3472⟩,⟨⟨(R Z598 u92 92),(R Z5336 u117 117),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6048,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6966,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4767 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R Z5562 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),Z6374,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2745 u61 61),(R (R Z7520 u24 24) u88 88),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z270,(R Z4987 u117 117),Z270,Z270⟩,⟨Z1047,(R (R (R Z5705 u60 60) u100 100) u124 124),Z1047,Z1047⟩,⟨(R Z2078 u100 100),Z6604,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3060 121)⟩,⟨⟨Z476,(R Z5174 u117 117),Z476,Z476⟩,⟨(R Z1389 u92 92),(R (R Z5849 u117 117) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2275,Z6789,Z2275,Z2275⟩,Z3593⟩,⟨⟨Z650,(R Z5397 u114 114),Z650,Z650⟩,⟨Z1723,(R Z6104 u75 75),Z1723,Z1723⟩,⟨Z2495,Z7077,Z2495,Z2495⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4832 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z911,(R (R Z5583 u117 117) u127 127),Z911,Z911⟩,⟨Z1965,Z6424,Z1965,Z1965⟩,⟨Z2842,(R (R Z7641 u24 24) u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5045 u60 60) u114 114) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z5752 u60 60) u124 124) u127 127),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u121 Z2125 121),Z6644,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3323⟩,⟨⟨Z503,(R (R Z5220 u60 60) u124 124),Z503,Z503⟩,⟨(R (R u28 Z1419 28) u60 60),(R (R (R (R Z5871 u60 60) u117 117) u124 124) u127 127),(R (R u28 Z1419 28) u60 60),(R (R u28 Z1419 28) u60 60)⟩,⟨Z2334,Z6848,Z2334,Z2334⟩,Z3691⟩,⟨⟨Z691,(R Z5425 u114 114),Z691,Z691⟩,⟨Z1790,Z6162,Z1790,Z1790⟩,⟨Z2613,(R Z7197 u75 75),Z2613,Z2613⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4874 u60 60) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,(R Z5640 u114 114),Z950,Z950⟩,⟨(R u7 Z1996 7),Z6476,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2929 u88 88) u128 128),(R (R Z7728 u24 24) u88 88),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z5066,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1177 u88 88),(R (R (R Z5788 u60 60) u124 124) u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2188,Z6694,Z2188,Z2188⟩,Z3388⟩,⟨⟨Z557,(R Z5284 u127 127),Z557,Z557⟩,⟨Z1554,Z6004,Z1554,Z1554⟩,⟨(R u126 Z2393 126),Z6879,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3739⟩,⟨⟨Z770,(R (R Z5479 u60 60) u124 124),Z770,Z770⟩,⟨Z1824,(R Z6206 u75 75),Z1824,Z1824⟩,⟨Z2651,(R Z7267 u75 75),Z2651,Z2651⟩,(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4714 u60 60) u117 117) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R (R (R Z5530 u60 60) u100 100) u124 124),Z811,Z811⟩,⟨Z1885,Z6304,Z1885,Z1885⟩,⟨Z2699,Z7453,Z2699,Z2699⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4950 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1006,(R (R Z5689 u100 100) u117 117),Z1006,Z1006⟩,⟨Z2052,(R (R Z6530 u24 24) u88 88),Z2052,Z2052⟩,⟨(R u121 Z2963 121),Z7828,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z5138,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5831 u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2243,(R (R (R Z6753 u24 24) u75 75) u88 88),Z2243,Z2243⟩,Z3505⟩,⟨⟨Z618,(R (R Z5359 u100 100) u117 117),Z618,Z618⟩,⟨(R u1 Z1663 1),(R (R Z6058 u24 24) u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R (R Z6983 u24 24) u88 88),Z2459,Z2459⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4793 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,(R Z5568 u117 117),Z875,Z875⟩,⟨Z1925,Z6392,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7584 u24 24) u88 88),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z290,(R (R (R Z5000 u60 60) u100 100) u124 124),Z290,Z290⟩,⟨Z1054,Z5717,Z1054,Z1054⟩,⟨(R Z2082 u100 100),Z6614,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u126 Z3198 126)⟩,⟨⟨Z480,(R (R (R Z5181 u60 60) u114 114) u124 124),Z480,Z480⟩,⟨(R Z1393 u75 75),(R (R Z5857 u114 114) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2291 u124 124),Z6812,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3620⟩,⟨⟨Z654,(R (R Z5404 u114 114) u117 117),Z654,Z654⟩,⟨Z1743,Z6120,Z1743,Z1743⟩,⟨(R Z2504 u128 128),(R (R Z7121 u24 24) u88 88),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4847 u60 60) u100 100) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z915 u114 114),(R (R (R Z5596 u60 60) u100 100) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1974 u118 118),Z6434,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2857,(R (R Z7707 u24 24) u88 88),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z319 71),(R Z5050 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5767 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z6652,Z2151,Z2151⟩,Z3328⟩,⟨⟨Z518,(R Z5234 u127 127),Z518,Z518⟩,⟨(R (R Z1470 u30 30) u61 61),Z5960,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2344,Z6856,Z2344,Z2344⟩,Z3710⟩,⟨⟨(R Z703 u94 94),Z5435,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1805,(R Z6172 u75 75),Z1805,Z1805⟩,⟨Z2632,(R (R (R Z7239 u24 24) u75 75) u88 88),Z2632,Z2632⟩,(R (R Z4308 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4883 u114 114),Z141,Z141⟩,⟨Z964,(R Z5647 u117 117),Z964,Z964⟩,⟨(R u71 Z2012 71),(R (R Z6498 u24 24) u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z7771,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5072 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),(R Z5795 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z6710,Z2198,Z2198⟩,Z3425⟩,⟨⟨(R u28 Z563 28),(R Z5300 u114 114),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1580,Z6014,Z1580,Z1580⟩,⟨Z2404,(R Z6902 u75 75),Z2404,Z2404⟩,Z3758⟩,⟨⟨Z779,(R (R (R Z5497 u60 60) u114 114) u124 124),Z779,Z779⟩,⟨Z1828,(R Z6218 u75 75),Z1828,Z1828⟩,⟨Z2659,(R Z7278 u75 75),Z2659,Z2659⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4747 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z5540 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,Z6328,Z1895,Z1895⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z7463,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4965 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R (R (R Z5696 u60 60) u100 100) u114 114) u124 124),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2058,Z6580,Z2058,Z2058⟩,⟨Z3018,Z7847,Z3018,Z3018⟩⟩,⟨⟨Z453,(R Z5151 u114 114),Z453,Z453⟩,⟨(R u28 Z1346 28),(R Z5836 u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2249,(R Z6759 u75 75),Z2249,Z2249⟩,Z3566⟩,⟨⟨Z625,(R Z5376 u114 114),Z625,Z625⟩,⟨(R u65 Z1694 65),Z6070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6991 u24 24) u88 88),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4801 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R (R (R Z5575 u60 60) u114 114) u124 124),Z884,Z884⟩,⟨(R u54 Z1936 54),Z6404,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7608,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z294,(R (R Z5019 u60 60) u124 124),Z294,Z294⟩,⟨(R Z1074 u117 117),(R (R Z5739 u114 114) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2093 57),Z6624,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z484,(R (R Z5189 u117 117) u127 127),Z484,Z484⟩,⟨(R u28 Z1399 28),(R (R Z5861 u114 114) u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2295,(R (R Z6818 u24 24) u88 88),Z2295,Z2295⟩,Z3647⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5410 u60 60) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6134,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2518 57),Z7149,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4116 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4855 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,(R (R Z5615 u60 60) u124 124),Z935,Z935⟩,⟨(R u7 Z1981 7),Z6446,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7714 u24 24) u88 88),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5054 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z5775 u114 114) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z6672,Z2171,Z2171⟩,Z3357⟩,⟨⟨Z548,(R (R Z5254 u100 100) u117 117),Z548,Z548⟩,⟨Z1485,Z5978,Z1485,Z1485⟩,⟨(R u126 Z2377 126),Z6861,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3716⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5452 u60 60) u100 100) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1815 u100 100),(R Z6182 u75 75),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2640,(R (R (R Z7244 u24 24) u75 75) u88 88),Z2640,Z2640⟩,(R (R Z4416 u60 60) u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4888 u127 127),Z163,Z163⟩,⟨Z969,(R (R (R Z5652 u60 60) u124 124) u127 127),Z969,Z969⟩,⟨(R u71 Z2019 71),(R (R Z6506 u24 24) u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z7799,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5111 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R (R Z5809 u60 60) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,(R (R Z6720 u24 24) u88 88),Z2217,Z2217⟩,Z3441⟩,⟨⟨Z585,(R Z5307 u117 117),Z585,Z585⟩,⟨(R (R Z1602 u79 79) u127 127),Z6022,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2425,(R Z6912 u75 75),Z2425,Z2425⟩,Z3763⟩,⟨⟨Z797,(R Z5503 u117 117),Z797,Z797⟩,⟨Z1832,Z6236,Z1832,Z1832⟩,⟨Z2665,(R Z7292 u75 75),Z2665,Z2665⟩,(R (R Z4644 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4753,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z5551,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z6350,Z1902,Z1902⟩,⟨(R u54 Z2726 54),Z7482,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z247,Z4971,Z247,Z247⟩,⟨Z1032,(R (R Z5701 u100 100) u127 127),Z1032,Z1032⟩,⟨Z2071,Z6592,Z2071,Z2071⟩,(R u57 Z3032 57)⟩,⟨⟨Z467,Z5167,Z467,Z467⟩,⟨Z1358,(R (R (R Z5841 u60 60) u114 114) u124 124),Z1358,Z1358⟩,⟨Z2257,Z6784,Z2257,Z2257⟩,Z3585⟩,⟨⟨Z644,(R (R Z5388 u60 60) u124 124),Z644,Z644⟩,⟨(R u65 Z1701 65),Z6086,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2485,(R Z7048 u75 75),Z2485,Z2485⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z901,(R (R Z5579 u60 60) u124 124),Z901,Z901⟩,⟨Z1957,Z6416,Z1957,Z1957⟩,⟨Z2826,Z7623,Z2826,Z2826⟩⟩,⟨⟨Z298,(R Z5038 u117 117),Z298,Z298⟩,⟨(R u54 Z1083 54),(R Z5747 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2117 121),Z6634,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3319⟩,⟨⟨Z488,(R (R Z5206 u60 60) u124 124),Z488,Z488⟩,⟨(R u28 Z1406 28),(R (R Z5866 u60 60) u124 124),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6834 u24 24) u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3663⟩,⟨⟨Z680,(R (R Z5415 u60 60) u124 124),Z680,Z680⟩,⟨Z1773,Z6150,Z1773,Z1773⟩,⟨(R u54 Z2566 54),(R Z7176 u75 75),(R u54 Z2566 54),(R u54 Z2566 54)⟩,(R (R Z4245 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4864 u117 117),Z88,Z88⟩,⟨Z943,(R Z5632 u114 114),Z943,Z943⟩,⟨(R u7 Z1990 7),Z6460,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2910,(R (R Z7723 u24 24) u88 88),Z2910,Z2910⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5061 u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1171 71),(R Z5783 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,Z6680,Z2183,Z2183⟩,Z3382⟩,⟨⟨Z553,Z5265,Z553,Z553⟩,⟨(R Z1496 u94 94),Z5996,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2386 126),Z6869,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3733⟩,⟨⟨(R u7 Z722 7),Z5461,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,(R (R (R Z6192 u24 24) u75 75) u88 88),Z1820,Z1820⟩,⟨Z2645,(R Z7261 u75 75),Z2645,Z2645⟩,(R (R (R Z4508 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨Z179,(R (R (R Z4899 u60 60) u117 117) u124 124),Z179,Z179⟩,⟨(R u28 Z978 28),(R Z5673 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2024,(R (R Z6514 u24 24) u88 88),Z2024,Z2024⟩,⟨(R u121 Z2955 121),Z7810,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5128 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z5821 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z6727,Z2232,Z2232⟩,Z3456⟩,⟨⟨(R Z594 u75 75),(R (R (R Z5312 u60 60) u124 124) u127 127),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨Z1606,(R Z6034 u75 75),Z1606,Z1606⟩,⟨Z2432,Z6937,Z2432,Z2432⟩,Z3784⟩,⟨⟨Z801,(R (R (R Z5508 u60 60) u124 124) u127 127),Z801,Z801⟩,⟨Z1836,Z6260,Z1836,Z1836⟩,⟨Z2670,(R (R Z7349 u24 24) u88 88),Z2670,Z2670⟩,(R (R Z4678 u114 114) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24551 ok24551)
