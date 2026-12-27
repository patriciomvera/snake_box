import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s19747 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 119858847760436) (lf 548883) (lf 548883)) (node (lf 1482805) (lf 7674737338654227218470) (lf 1482805) (lf 1482805)) (lf 13208400242012121219110) (lf 8412670144302153367576)) (node (node (lf 46732801155093) (lf 8633995063081749282874) (lf 46732801155093) (lf 46732801155093)) (lf 1564833) (lf 206716307161204) (lf 10469572636)) (node (node (lf 1318945) (lf 1053954471044661324) (lf 1318945) (lf 1318945)) (lf 14027448523) (lf 3178833) (lf 8412670153098246389800)) (node (node (lf 1044928033423917192) (lf 1071971068376105040) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 50033349713947) (lf 3506559) (lf 981879283209945132))) (node (node (node (lf 11275534473) (lf 7527109351664846848054) (lf 11275534473) (lf 11275534473)) (node (lf 3691307031) (lf 1044943978355015748) (lf 3691307031) (lf 3691307031)) (lf 130857655943338) (lf 1053925883742339096)) (node (node (lf 2214797335) (lf 12483231802) (lf 2214797335) (lf 2214797335)) (lf 125358554316997) (lf 3244301) (lf 981870487519576092)) (node (node (lf 1400997) (lf 125358553464916) (lf 1400997) (lf 1400997)) (lf 14027440332) (lf 3539291) (lf 7822230229749414133804)) (node (node (lf 24741897609229) (lf 1044957168468213768) (lf 24741897609229) (lf 24741897609229)) (lf 6510321693) (lf 8053850119) (lf 1053936878858616876))) (node (node (node (lf 918828892453732493) (lf 7896161326730020814902) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1405152774043533336) (lf 127557846040656) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 958563) (lf 7822194192156302082076)) (node (node (lf 120409073901723) (lf 14630469704) (lf 120409073901723) (lf 120409073901723)) (lf 58829979623499) (lf 3309863) (lf 8043555127638289121320)) (node (node (lf 15369314469) (lf 1053959967663243350) (lf 15369314469) (lf 15369314469)) (lf 12544308438262509879364) (lf 3359083) (lf 819749697026965548)) (node (node (lf 7449485359) (lf 127557845549076) (lf 7449485359) (lf 7449485359)) (lf 122609909481630) (lf 756688308335345688) (lf 102266661453876))) (node (node (node (lf 5436088337) (lf 100063611977782) (lf 5436088337) (lf 5436088337)) (lf 4094074925) (lf 991349) (lf 810733701679185948)) (node (node (lf 87971467575436) (lf 116561923440716) (lf 87971467575436) (lf 87971467575436)) (lf 100344827939109294114947140) (lf 3359035) (lf 819747497601056808)) (node (node (lf 100067236446375) (lf 1053962167626055770) (lf 100067236446375) (lf 100067236446375)) (lf 135804653084887) (lf 3473785) (lf 918828888426643500)) (node (node (lf 11879702697) (lf 8191075029336124031002) (lf 11879702697) (lf 11879702697)) (lf 1876069) (lf 810731503863889944) (lf 954862083492184116)))) (node (node (node (node (lf 1409392645) (lf 12080382004) (lf 1409392645) (lf 1409392645)) (node (lf 4094074901) (lf 1044957170481479718) (lf 4094074901) (lf 4094074901)) (lf 15638233256) (lf 8043744270026546003992)) (node (node (lf 117108525703317) (lf 954865382027067450) (lf 117108525703317) (lf 117108525703317)) (lf 1613893) (lf 1711431637323710524) (lf 918820093944234012)) (node (node (lf 10625473221738958618640) (lf 8634040113371674230868) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 13893198023) (lf 3473749) (lf 981877084186689576)) (node (node (lf 58827831877675) (lf 1044923083607244808) (lf 58827831877675) (lf 58827831877675)) (lf 12765561280206010400794) (lf 11543085067) (lf 981879284820557868))) (node (node (node (lf 614411) (lf 102266795671606) (lf 614411) (lf 614411)) (node (lf 135252212596902) (lf 1044957172494745668) (lf 135252212596902) (lf 135252212596902)) (lf 7315742765) (lf 6862945485923151052828)) (node (node (lf 88520954912905) (lf 112158239719496) (lf 88520954912905) (lf 88520954912905)) (lf 14362984647) (lf 3195157) (lf 10469769244)) (node (node (lf 1466535) (lf 116556286443604) (lf 1466535) (lf 1466535)) (lf 1728595) (lf 3440993) (lf 8412526040109193527340)) (node (node (lf 90673421184014633310388236) (lf 792710503452557324) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1826911) (lf 6346382606463792283672) (lf 7822239241346715402292))) (node (node (node (lf 1302673) (lf 8634031089679745056822) (lf 1302673) (lf 1302673)) (node (lf 11584834534455804051498) (lf 1071984268622544976) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 974899) (lf 8633850931400998748188)) (node (node (lf 119859250970779) (lf 8053850184) (lf 119859250970779) (lf 119859250970779)) (lf 120410416455883) (lf 3211569) (lf 774711502937882664)) (node (node (lf 99517413531813) (lf 1053959968602800214) (lf 99517413531813) (lf 99517413531813)) (lf 12544308438262509764628) (lf 3506539) (lf 837764093523214380)) (node (node (lf 11879702699) (lf 127554086502422) (lf 11879702699) (lf 11879702699)) (lf 1585320401457348640) (lf 7527046284777389129752) (lf 981883680853655604))) (node (node (node (lf 10805715081) (lf 128655075131446) (lf 10805715081) (lf 10805715081)) (lf 4228341815) (lf 2023543) (lf 7527091322972686172188)) (node (node (lf 4228128799) (lf 8634058123372137234508) (lf 4228128799) (lf 4228128799)) (lf 114912724082885) (lf 3162431) (lf 954855485617012776)) (node (node (lf 2751782921) (lf 835680) (lf 2751782921) (lf 2751782921)) (lf 1108004270019068102) (lf 3375485) (lf 8043735273822407524396)) (node (node (lf 11879653521) (lf 1071984264998666266) (lf 11879653521) (lf 11879653521)) (lf 13134604257418382426180) (lf 819738701508034584) (lf 116560312827956)))) (node (node (node (node (lf 319495) (lf 125356405981236) (lf 319495) (lf 319495)) (node (lf 12148162724) (lf 1044949474571059248) (lf 12148162724) (lf 12148162724)) (lf 61030211084331) (lf 119856968712216)) (node (node (lf 116558702772373) (lf 117660227125306) (lf 116558702772373) (lf 116558702772373)) (lf 55531042054213) (lf 210014103650366) (lf 8412670146501176623132)) (node (node (lf 10805829789) (lf 8634058127770183745620) (lf 10805829789) (lf 10805829789)) (lf 16040714439) (lf 3408215) (lf 125355600674856)) (node (node (lf 129205167038635) (lf 1044931879700398088) (lf 129205167038635) (lf 129205167038635)) (lf 122060489179290) (lf 12080021515) (lf 94566053838892))) (node (node (node (lf 81000833945388945089052676) (lf 12214403126) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120623157) (lf 127557845958726) (lf 8120623157) (lf 8120623157)) (lf 1957999) (lf 8412471988117571960860)) (node (node (lf 87971199090824) (lf 1026937269984591944) (lf 87971199090824) (lf 87971199090824)) (lf 14362984647) (lf 3375389) (lf 128653330300956)) (node (node (lf 1017911383730471076) (lf 8412697199984778100822) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 6107619411) (lf 3391845) (lf 810742498980167724)) (node (node (lf 97318390292645) (lf 127557845483532) (lf 97318390292645) (lf 97318390292645)) (lf 6510338127) (lf 8043483061248158040088) (lf 100067638165556))) (node (node (node (lf 1695903) (lf 963870383869182006) (lf 1695903) (lf 1695903)) (lf 105015911211163) (lf 13651122103079349665842) (lf 6862999529118679597084)) (node (node (lf 15944730714125) (lf 835656) (lf 15944730714125) (lf 15944730714125)) (lf 119860593524939) (lf 3424565) (lf 7822230227550390878248)) (node (node (lf 1026919682631073957) (lf 14630518874) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 972894631594852500) (lf 3391859) (lf 102266124582956)) (node (node (lf 16040452267) (lf 792726996127137814) (lf 16040452267) (lf 16040452267)) (lf 6913040483) (lf 94568200896536) (lf 98964100153396))) (node (node (node (lf 14027202705) (lf 954865381221662778) (lf 14027202705) (lf 14027202705)) (lf 11732412989545260630046) (lf 8121147447) (lf 8633895967397272535068)) (node (node (lf 6375596059) (lf 13690994764) (lf 6375596059) (lf 6375596059)) (lf 114362968260748) (lf 3162439) (lf 92367030386728)) (node (node (lf 97318121824393) (lf 983136) (lf 97318121824393) (lf 97318121824393)) (lf 14564376788) (lf 3473789) (lf 116559775957036)) (node (node (lf 3959857203) (lf 8191147092427720228900) (lf 3959857203) (lf 3959857203)) (lf 13134604257418382180388) (lf 819738703118647320) (lf 8412679166894570913844)))) (node (node (node (node (lf 79791760533807327459983364) (lf 128654940913716) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1499191) (lf 1044942878440718398) (lf 1499191) (lf 1499191)) (lf 13355938164705535475754) (lf 8634103130781108699160)) (node (node (lf 84023517438318590189256710) (lf 102262635233338) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 125908377247941) (lf 3178761) (lf 954848890963263516)) (node (node (lf 10805813393) (lf 1053958868151566420) (lf 10805813393) (lf 10805813393)) (lf 53331750395977) (lf 3391835) (lf 6715425585324827770924)) (node (node (lf 1053944579064430763) (lf 1044943974328483848) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6241869901) (lf 589835) (lf 1053936877919060012))) (node (node (node (lf 112711552966797) (lf 918834385984782390) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557105689) (lf 8191291228506517274698) (lf 3557105689) (lf 3557105689)) (lf 7449927727) (lf 6641602571436743295004)) (node (node (lf 50031738724379) (lf 117654187327560) (lf 50031738724379) (lf 50031738724379)) (lf 44535120437257) (lf 3244321) (lf 6862963506918730334248)) (node (node (lf 55528894341157) (lf 117655798022230) (lf 55528894341157) (lf 55528894341157)) (lf 14698602707) (lf 3539301) (lf 7896026213243641315372)) (node (node (lf 95119165653132) (lf 8781388850795878055956) (lf 95119165653132) (lf 95119165653132)) (lf 122610177982670) (lf 6641584554839210524696) (lf 7822257255745224917044))) (node (node (node (lf 3288473613) (lf 119858981978166) (lf 3288473613) (lf 3288473613)) (lf 102816283967642) (lf 1859795) (lf 7896017197248293535772)) (node (node (lf 88521223397525) (lf 983112) (lf 88521223397525) (lf 88521223397525)) (lf 128657491869899) (lf 3178809) (lf 810740299956912168)) (node (node (lf 88859811120685952419553286) (lf 1053962166686498906) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 52232641372183) (lf 3375481) (lf 1053936877918814252)) (node (node (lf 8781505959783715651750) (lf 127556636950550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7181459523) (lf 8043591147639215128600) (lf 112162266251316))) (node (node (node (lf 1220629) (lf 12482838586) (lf 1220629) (lf 1220629)) (lf 12819292335) (lf 7986798679) (lf 837755299040804892)) (node (node (lf 14966595743) (lf 1053954470105104460) (lf 14966595743) (lf 14966595743)) (lf 5302214727) (lf 3244363) (lf 112161460944936)) (node (node (lf 128104447385737) (lf 15301804132) (lf 128104447385737) (lf 128104447385737)) (lf 1794139) (lf 3383707) (lf 8412679162496524402732)) (node (node (lf 1482931) (lf 1044957170347261988) (lf 1482931) (lf 1482931)) (lf 125909249589412) (lf 10201137176) (lf 963869284357554228))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 981883682867068980) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 4094074931) (lf 1044949473899970598) (lf 4094074931) (lf 4094074931)) (lf 13208400238163494748198) (lf 954846690732048408)) (node (node (lf 46732801187861) (lf 112162668904506) (lf 46732801187861) (lf 46732801187861)) (lf 1450145) (lf 893021) (lf 7822338307344378200092)) (node (node (lf 53328528777241) (lf 13691191372) (lf 53328528777241) (lf 53328528777241)) (lf 14027448519) (lf 3375445) (lf 116559507521576)) (node (node (lf 1044931881915957384) (lf 118756382785544) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 12765570287955625001034) (lf 774704900767711239) (lf 981879283612598316))) (node (node (node (lf 106507) (lf 7822257256844736544822) (lf 106507) (lf 106507)) (node (lf 104465887019174) (lf 972891881875308612) (lf 104465887019174) (lf 104465887019174)) (lf 129207784521898) (lf 10201530392)) (node (node (lf 1677910025) (lf 963882476215304264) (lf 1677910025) (lf 1677910025)) (lf 56629748359235) (lf 3162383) (lf 981870488727535644)) (node (node (lf 1466533) (lf 1026937271326900308) (lf 1466533) (lf 1466533)) (lf 114912791199888) (lf 3318163) (lf 7896017206044386557996)) (node (node (lf 26941055082509) (lf 1071984263790706696) (lf 26941055082509) (lf 26941055082509)) (lf 6241820749) (lf 8053850123) (lf 11543707692))) (node (node (node (lf 112161730035853) (lf 8043735279319965663286) (lf 112161730035853) (lf 112161730035853)) (node (lf 1405189058061467672) (lf 1071975472529522768) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 958547) (lf 7895981168451274506268)) (node (node (lf 102265185861787) (lf 119854821228616) (lf 102265185861787) (lf 102265185861787)) (lf 58829979639883) (lf 3391789) (lf 774711501327269928)) (node (node (lf 12148121765) (lf 14362132566) (lf 12148121765) (lf 12148121765)) (lf 12544308438262509879316) (lf 3391851) (lf 8633895976193365557292)) (node (node (lf 3154468903) (lf 1044957169273520148) (lf 3154468903) (lf 3154468903)) (lf 53332690051105) (lf 6641602569237720039448) (lf 837768494790950964))) (node (node (node (lf 9731940489) (lf 8634103147273783115830) (lf 9731940489) (lf 9731940489)) (lf 4094074909) (lf 958565) (lf 98966515908636)) (node (node (lf 86321998758028) (lf 954875279242330188) (lf 86321998758028) (lf 86321998758028)) (lf 100344827939109294114947084) (lf 3391803) (lf 8633895973994342301736)) (node (node (lf 1384489) (lf 14630715482) (lf 1384489) (lf 1384489)) (lf 135804250415303) (lf 3506553) (lf 112161729380396)) (node (node (lf 11879686313) (lf 8781587012478017601562) (lf 11879686313) (lf 11879686313)) (lf 59930162520133) (lf 6863008534118911098904) (lf 8412670159695316156468)))) (node (node (node (node (lf 2483134469) (lf 98964100350004) (lf 2483134469) (lf 2483134469)) (node (lf 3557072917) (lf 1071984265803972646) (lf 3557072917) (lf 3557072917)) (lf 1908904) (lf 963853889584152600)) (node (node (lf 117110136316053) (lf 116560715481146) (lf 117110136316053) (lf 117110136316053)) (lf 55530236715075) (lf 210014640652382) (lf 7896161312436369653788)) (node (node (lf 10625756950164884652056) (lf 117661971955796) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 14966972619) (lf 3490133) (lf 92365822623784)) (node (node (lf 129204361732267) (lf 8191093033839028895752) (lf 129204361732267) (lf 129204361732267)) (lf 122610245001371) (lf 837768490630152199) (lf 94564845879340))) (node (node (node (lf 1155085) (lf 954863182198407222) (lf 1155085) (lf 1155085)) (node (lf 135252682399910) (lf 972891882009526342) (lf 135252682399910) (lf 135252682399910)) (lf 7315693645) (lf 7527028272577902870556)) (node (node (lf 119307817394325) (lf 963886874261880904) (lf 119307817394325) (lf 119307817394325)) (lf 1687751) (lf 3162391) (lf 85769960816668)) (node (node (lf 1859751) (lf 128657088397396) (lf 1859751) (lf 1859751)) (lf 5839167571) (lf 3490145) (lf 810742497772208172)) (node (node (lf 90673421238059478307651596) (lf 7674737324360576057356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 53332690034775) (lf 6641530511643681980440) (lf 8043600170231632674868))) (node (node (node (lf 1433745) (lf 116560447045686) (lf 1433745) (lf 1433745)) (node (lf 11584834534455804051482) (lf 127558248759390) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 811091) (lf 94568469331996)) (node (node (lf 1286173) (lf 15301640264) (lf 1286173) (lf 1286173)) (lf 129206509478091) (lf 3244337) (lf 6715425583125804515368)) (node (node (lf 125905692598437) (lf 14362280022) (lf 125905692598437) (lf 125905692598437)) (lf 119311307415701) (lf 3285391) (lf 7822257251347178405932)) (node (node (lf 12819243183) (lf 765702099425329174) (lf 12819243183) (lf 12819243183)) (lf 12986944728738600452128) (lf 7822194189957278826520) (lf 98962489540660))) (node (node (node (lf 11879456905) (lf 1053942376416755766) (lf 11879456905) (lf 11879456905)) (lf 4228341807) (lf 991351) (lf 7822239228152575868956)) (node (node (lf 6375612447) (lf 119860458373196) (lf 6375612447) (lf 6375612447)) (lf 112713566560397) (lf 3244351) (lf 92365419773992)) (node (node (lf 3288670245) (lf 8053899360) (lf 3288670245) (lf 3288670245)) (lf 1108007568621101254) (lf 3391869) (lf 954857685445673004)) (node (node (lf 797232803100295312) (lf 972885282389524512) (lf 797232803100295312) (lf 797232803100295312)) (lf 13134604257418382426148) (lf 8412535036313332006936) (lf 954862085102796852)))) (node (node (node (node (lf 581639) (lf 1026919679140855860) (lf 581639) (lf 581639)) (node (lf 12148162708) (lf 127557845778480) (lf 12148162708) (lf 12148162708)) (lf 61030076801099) (lf 981868289704280088)) (node (node (lf 116560313385109) (lf 963872582892437562) (lf 116560313385109) (lf 116560313385109)) (lf 46734143692805) (lf 3227907) (lf 954848889755303964)) (node (node (lf 10805829785) (lf 119860995244116) (lf 10805829785) (lf 10805829785)) (lf 16040845519) (lf 3424599) (lf 11275124776)) (node (node (lf 12550791339) (lf 972885280778911752) (lf 12550791339) (lf 12550791339)) (lf 120410617757850) (lf 12214255623) (lf 8634103141776224976940))) (node (node (node (lf 95118293082253) (lf 100063611781174) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691323417) (lf 1071975471858434118) (lf 3691323417) (lf 3691323417)) (lf 7449960551) (lf 756690506150641692)) (node (node (lf 118757994471572) (lf 14227767368) (lf 118757994471572) (lf 118757994471572)) (lf 44535120453701) (lf 3490077) (lf 1053928082765594652)) (node (node (lf 1351717) (lf 119861129461846) (lf 1351717) (lf 1351717)) (lf 5839151123) (lf 3424613) (lf 6863008545114027376684)) (node (node (lf 97318390243469) (lf 1044957168736649228) (lf 97318390243469) (lf 97318390243469)) (lf 6376087639) (lf 702645111196188696) (lf 819754096281436212))) (node (node (node (lf 1695919) (lf 981884780768084022) (lf 1695919) (lf 1695919)) (lf 104466155454634) (lf 2023651) (lf 810733699665920028)) (node (node (lf 51129237069845) (lf 8053899336) (lf 51129237069845) (lf 51129237069845)) (lf 128656686547147) (lf 3473717) (lf 810740298346299432)) (node (node (lf 1368103) (lf 119854821277786) (lf 1368103) (lf 1368103)) (lf 117112082825364) (lf 3424627) (lf 837764096744439852)) (node (node (lf 12819226791) (lf 118760006991894) (lf 12819226791) (lf 12819226791)) (lf 7181475939) (lf 6715425574329711493144) (lf 8043699249423435006004))) (node (node (node (lf 1543675923) (lf 981886979388538938) (lf 1543675923) (lf 1543675923)) (lf 12819325111) (lf 974951) (lf 100066027552796)) (node (node (lf 4228112407) (lf 112158239883340) (lf 4228112407) (lf 4228112407)) (lf 112713499443340) (lf 3211591) (lf 7822338313941447966760)) (node (node (lf 128104984289447) (lf 15301656676) (lf 128104984289447) (lf 128104984289447)) (lf 119311374647448) (lf 3506557) (lf 954857687056285740)) (node (node (lf 3959873587) (lf 8191291207615796346916) (lf 3959873587) (lf 3959873587)) (lf 128108474179749) (lf 954846689523990552) (lf 963869283149594676)))) (node (node (node (node (lf 92919001391241) (lf 1053941276905127988) (lf 92919001391241) (lf 92919001391241)) (node (lf 3691405335) (lf 1044943977952362558) (lf 3691405335) (lf 3691405335)) (lf 13355929156955920744490) (lf 125354526933016)) (node (node (lf 84023517546408279848181766) (lf 125356808634426) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 14228750533) (lf 3227913) (lf 117658213859356)) (node (node (lf 10805780625) (lf 14227865684) (lf 10805780625) (lf 10805780625)) (lf 53331750395921) (lf 3440987) (lf 6862999537914772619308)) (node (node (lf 1417261) (lf 972891877848776712) (lf 1417261) (lf 1417261)) (lf 6241869853) (lf 13690830855) (lf 11543560236))) (node (node (node (lf 94568470151309) (lf 8633995060882726027318) (lf 94568470151309) (lf 94568470151309)) (node (lf 8120606761) (lf 8781587038866296668234) (lf 8120606761) (lf 8120606761)) (lf 16040935630) (lf 6715389547731715719196)) (node (node (lf 85231410240267290920763402) (lf 14362001480) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1477224663142154308) (lf 3162407) (lf 774711499716657192)) (node (node (lf 55528357404677) (lf 8634103164865969160278) (lf 55528357404677) (lf 55528357404677)) (lf 119861130461395) (lf 3359079) (lf 8043600165833586163756)) (node (node (lf 96768634421388) (lf 8781397857995132813332) (lf 96768634421388) (lf 96768634421388)) (lf 1004422578034032798) (lf 6715371531134182948888) (lf 8043618184630142189620))) (node (node (node (lf 5435957261) (lf 981884782378696758) (lf 5435957261) (lf 5435957261)) (lf 4094124085) (lf 1859763) (lf 8043591149838238384156)) (node (node (lf 88521223397517) (lf 8043735291414593568844) (lf 88521223397517) (lf 88521223397517)) (lf 1679437) (lf 3211577) (lf 819747495990444072)) (node (node (lf 11745435815) (lf 14630568026) (lf 11745435815) (lf 11745435815)) (lf 12618104422856248672326) (lf 3408249) (lf 11543314476)) (node (node (lf 1450033) (lf 127557308121110) (lf 1450033) (lf 1450033)) (lf 15772459235) (lf 810731502253277208) (lf 918833288083767348))) (node (node (node (lf 46732801122323) (lf 102262635036730) (lf 46732801122323) (lf 46732801122323)) (lf 12819292319) (lf 7986667575) (lf 102265050841116)) (node (node (lf 12819095707) (lf 13691043916) (lf 12819095707) (lf 12819095707)) (lf 7449731147) (lf 3391821) (lf 918826691014000680)) (node (node (lf 128104984289417) (lf 983142) (lf 128104984289417) (lf 128104984289417)) (lf 51133398212635) (lf 3408255) (lf 8634040091381441675308)) (node (node (lf 12550856883) (lf 1071984265669754916) (lf 12550856883) (lf 12550856883)) (lf 127558718357668) (lf 83570937364504) (lf 981883681256456244))))) (node (node (node (node (node (lf 872488965) (lf 1026919677798645812) (lf 872488965) (lf 872488965)) (node (lf 3557187605) (lf 127557845696550) (lf 3557187605) (lf 3557187605)) (lf 1908964) (lf 116558433779736)) (node (node (lf 83417800140907063963435012) (lf 918836586618650682) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12752126112) (lf 892989) (lf 918820092333621276)) (node (node (lf 53328528777233) (lf 8043744303011894837332) (lf 53328528777233) (lf 53328528777233)) (lf 14966989007) (lf 3391829) (lf 954855488033030184)) (node (node (lf 1044931881915941000) (lf 127552475807752) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 12765570287955625000986) (lf 774704900767711243) (lf 8634058105779951190060))) (node (node (node (lf 221195) (lf 837769592691966006) (lf 221195) (lf 221195)) (node (lf 1107989974220161190) (lf 1044949475913236548) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7315742821) (lf 6346436651858344083484)) (node (node (lf 2214797333) (lf 981896874993221704) (lf 2214797333) (lf 2214797333)) (lf 56630687899719) (lf 3244303) (lf 85768752857116)) (node (node (lf 1859749) (lf 1053958868151615572) (lf 1859749) (lf 1859749)) (lf 14027440272) (lf 3375457) (lf 8043591158634331406380)) (node (node (lf 59926403915789) (lf 738667307118805004) (lf 59926403915789) (lf 59926403915789)) (lf 6241820701) (lf 983047) (lf 6863008549512073887796))) (node (node (node (lf 253969) (lf 954863183003811894) (lf 253969) (lf 253969)) (node (lf 1531963) (lf 1044957173300052048) (lf 1531963) (lf 1531963)) (lf 974947) (lf 8043555121041219354652)) (node (node (lf 119857371906203) (lf 125351037239368) (lf 119857371906203) (lf 119857371906203)) (lf 99739700883462732043010058) (lf 3457325) (lf 8633850937998068514856)) (node (node (lf 15369347237) (lf 117655798071382) (lf 15369347237) (lf 15369347237)) (lf 12544308434414017740820) (lf 3441003) (lf 100067101294636)) (node (node (lf 4228243495) (lf 1071984264596013076) (lf 4228243495) (lf 4228243495)) (lf 53332689952801) (lf 6715389545532692463640) (lf 918833285130944564))) (node (node (node (lf 11879456909) (lf 125356540198966) (lf 11879456909) (lf 11879456909)) (lf 4094009373) (lf 958549) (lf 810733702887145500)) (node (node (lf 87971467526284) (lf 117661435084876) (lf 87971467526284) (lf 87971467526284)) (lf 100344827939107644646129676) (lf 3473723) (lf 100066832859176)) (node (node (lf 2751782949) (lf 15301640288) (lf 2751782949) (lf 2751782949)) (lf 999917878962176198) (lf 3187075) (lf 918828890037256236)) (node (node (lf 97318390276241) (lf 127557845598234) (lf 97318390276241) (lf 97318390276241)) (lf 55531981545509) (lf 819738699897421848) (lf 954862083894837300)))) (node (node (node (node (lf 73735) (lf 1026919677932896308) (lf 73735) (lf 73735)) (node (lf 93091568025196665124454420) (lf 127557845729322) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15638233256) (lf 981868288093667352)) (node (node (lf 117110136348821) (lf 954865383637680186) (lf 117110136348821) (lf 117110136348821)) (lf 46734412161093) (lf 210014640652350) (lf 8043735265026314502172)) (node (node (lf 10625756950164750401552) (lf 963886876543598676) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 16040714443) (lf 3539285) (lf 11275075624)) (node (node (lf 12550774955) (lf 1044926382142177288) (lf 12550774955) (lf 12550774955)) (lf 122060489244874) (lf 837768490630152203) (lf 1053936877919010860))) (node (node (node (lf 42334217805837) (lf 100062001168438) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421737) (lf 1044949476047454278) (lf 3691421737) (lf 3691421737)) (lf 7315693613) (lf 7822176177757792567324)) (node (node (lf 119307280490633) (lf 981901273039798344) (lf 119307280490633) (lf 119307280490633)) (lf 1753287) (lf 3277079) (lf 125354795368476)) (node (node (lf 1466539) (lf 1053958869091172436) (lf 1466539) (lf 1466539)) (lf 6107603027) (lf 3514795) (lf 8633886968994110799916)) (node (node (lf 90673421238057828838834188) (lf 8191291194421656813580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 6510338139) (lf 6715317487938654404632) (lf 819754094670823476))) (node (node (node (lf 1695889) (lf 8412679167994082541622) (lf 1695889) (lf 1695889)) (node (lf 11584834534455803985946) (lf 130857454731374) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 811059) (lf 774704905868115996)) (node (node (lf 18143888236565) (lf 125352379449416) (lf 18143888236565) (lf 18143888236565)) (lf 129207314784459) (lf 3375413) (lf 6862999535715749363752)) (node (node (lf 125906229469349) (lf 119853613318234) (lf 125906229469349) (lf 125906229469349)) (lf 118761551708356) (lf 3482023) (lf 7896044227642150830124)) (node (node (lf 16040468655) (lf 792723697592205334) (lf 16040468655) (lf 16040468655)) (lf 1585320401323032608) (lf 8043555118842196099096) (lf 1026919677798449204))) (node (node (node (lf 14026940553) (lf 12214796342) (lf 14026940553) (lf 14026940553)) (lf 4228309039) (lf 8121147495) (lf 8043600157037493141532)) (node (node (lf 2080595991) (lf 981896877006602316) (lf 2080595991) (lf 2080595991)) (lf 114362968260804) (lf 3309887) (lf 1026913080728682536)) (node (node (lf 2751766537) (lf 15704342624) (lf 2751766537) (lf 2751766537)) (lf 1108007568553951430) (lf 3416479) (lf 8412670155297269645356)) (node (node (lf 1466419) (lf 1044949473497317408) (lf 1466419) (lf 1466419)) (lf 13134604253569890156580) (lf 8633895965198249279512) (lf 8043744285419708792884)))) (node (node (node (node (lf 1122313) (lf 12080431156) (lf 1122313) (lf 1122313)) (node (lf 99517749035156) (lf 1044957171152568368) (lf 99517749035156) (lf 99517749035156)) (lf 61030076604459) (lf 10201333784)) (node (node (lf 954862087519273109) (lf 981886979791339578) (lf 954862087519273109) (lf 954862087519273109)) (lf 55531042086981) (lf 3260675) (lf 8634031075386093895708)) (node (node (lf 88521223381137) (lf 981901275053113428) (lf 88521223381137) (lf 88521223381137)) (lf 1712209) (lf 3490135) (lf 128654135607336)) (node (node (lf 129205167055019) (lf 1044942874816839688) (lf 129205167055019) (lf 129205167055019)) (lf 6510321755) (lf 12214255627) (lf 125355869110316))) (node (node (node (lf 112710479126669) (lf 7822338321638029361206) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120623145) (lf 1044957172628963398) (lf 8120623145) (lf 8120623145)) (lf 7449960527) (lf 92369446043676)) (node (node (lf 118757994471560) (lf 116556286296136) (lf 118757994471560) (lf 118757994471560)) (lf 40136939708425) (lf 3178785) (lf 10469965852)) (node (node (lf 55528357437477) (lf 981902374564741206) (lf 55528357437477) (lf 55528357437477)) (lf 14430150867) (lf 3457381) (lf 7527091331768779194412)) (node (node (lf 96768634470564) (lf 1071984264059142156) (lf 96768634470564) (lf 96768634470564)) (lf 122610245099727) (lf 8412417942723020161048) (lf 837768491569725492))) (node (node (node (lf 113261375897744) (lf 8412697182392592056374) (lf 113261375897744) (lf 113261375897744)) (lf 104466155454618) (lf 2023635) (lf 7527082315773431414812)) (node (node (lf 33537319477269) (lf 15704342600) (lf 33537319477269) (lf 33537319477269)) (lf 1053962173398221003) (lf 3506485) (lf 8412526037910170271784)) (node (node (lf 56628540203047) (lf 8634103167064992415834) (lf 56628540203047) (lf 56628540203047)) (lf 118761551593620) (lf 3506547) (lf 981879282807144492)) (node (node (lf 16040452263) (lf 127556502716438) (lf 16040452263) (lf 16040452263)) (lf 6778806339) (lf 6862999526919656341528) (lf 918833286473154612))) (node (node (node (lf 1812127763) (lf 102261024423994) (lf 1812127763) (lf 1812127763)) (lf 12819325103) (lf 974935) (lf 819740902141902876)) (node (node (lf 6375596055) (lf 125358016593996) (lf 6375596055) (lf 6375596055)) (lf 114362968211596) (lf 3457353) (lf 918826689403387944)) (node (node (lf 128104447402121) (lf 128658162139236) (lf 128104447402121) (lf 128104447402121)) (lf 14564376728) (lf 3539325) (lf 8043744281021662281772)) (node (node (lf 12282405043) (lf 1044949473765752868) (lf 12282405043) (lf 12282405043)) (lf 127558718603460) (lf 981868287690866712) (lf 8634040095779488186420)))) (node (node (node (node (lf 10201727113) (lf 12080578612) (lf 10201727113) (lf 10201727113)) (node (lf 4228309031) (lf 1044949475510583358) (lf 4228309031) (lf 4228309031)) (lf 130857656139978) (lf 1026904285978066968)) (node (node (lf 1253401) (lf 12483084346) (lf 1253401) (lf 1253401)) (lf 15302492357) (lf 3260681) (lf 963856090218020892)) (node (node (lf 725166411895472272) (lf 116556286394452) (lf 725166411895472272) (lf 725166411895472272)) (lf 53331750363153) (lf 3473755) (lf 810742495758942252)) (node (node (lf 26941055131685) (lf 1044949471886704648) (lf 26941055131685) (lf 26941055131685)) (lf 6510321749) (lf 14630469639) (lf 94566053888044))) (node (node (node (lf 112160656195725) (lf 112162400469046) (lf 112160656195725) (lf 112160656195725)) (node (lf 8120606745) (lf 1071984268219891786) (lf 8120606745) (lf 8120606745)) (lf 16040935598) (lf 6862963500321660567580)) (node (node (lf 120407194837147) (lf 119853210615880) (lf 120407194837147) (lf 120407194837147)) (lf 1477224663142137864) (lf 3227943) (lf 7822194198753371848744)) (node (node (lf 11611218085) (lf 125358687682646) (lf 11611218085) (lf 11611218085)) (lf 46734814781461) (lf 3424615) (lf 819749696624312364)) (node (node (lf 3288719403) (lf 972891878654083092) (lf 3288719403) (lf 3288719403)) (lf 122610177982622) (lf 756688305114120216) (lf 837768493180338228))) (node (node (node (lf 3288473609) (lf 1026920777310273590) (lf 3288473609) (lf 3288473609)) (lf 4094124077) (lf 1728691) (lf 810733701276532764)) (node (node (lf 86322065875085) (lf 954875277631717452) (lf 86322065875085) (lf 86322065875085)) (lf 51132458688581) (lf 3227961) (lf 7527091329569755938856)) (node (node (lf 12282306727) (lf 119854821326938) (lf 12282306727) (lf 12282306727)) (lf 12618104422856248672278) (lf 3424633) (lf 94566053642284)) (node (node (lf 11215841098488869093392) (lf 15571025942) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1876195) (lf 8412526029114077249560) (lf 7896161325630509187124))) (node (node (node (lf 29139004497941) (lf 7896125300132025040954) (lf 29139004497941) (lf 29139004497941)) (lf 860289795624386718) (lf 16577650871) (lf 837755300651417628)) (node (node (lf 14966579355) (lf 112158239932492) (lf 14966579355) (lf 14966579355)) (lf 6375989319) (lf 3457357) (lf 8043735271623384268840)) (node (node (lf 792726454291169416) (lf 15704457322) (lf 792726454291169416) (lf 792726454291169416)) (lf 52232909905947) (lf 3441023) (lf 117659287601196)) (node (node (lf 1499315) (lf 1044931881713664038) (lf 1499315) (lf 1499315)) (lf 61029808136231) (lf 8043735262827291246616) (lf 8412697181293080428596))))) (node (node (node (node (node (lf 1409359877) (lf 98962892390452) (lf 1409359877) (lf 1409359877)) (node (lf 4094074917) (lf 1071975469710950438) (lf 4094074917) (lf 4094074917)) (lf 15638233256) (lf 954846691940007960)) (node (node (lf 99516339658901) (lf 8043735281518988918842) (lf 99516339658901) (lf 99516339658901)) (lf 5033746499) (lf 761917) (lf 112160655638556)) (node (node (lf 53328528744465) (lf 963886874932985940) (lf 53328528744465) (lf 53328528744465)) (lf 16040730831) (lf 3424597) (lf 117659019165736)) (node (node (lf 1400875) (lf 972865489569316872) (lf 1400875) (lf 1400875)) (lf 12765570287955624935450) (lf 11543085063) (lf 119858310889516))) (node (node (node (lf 352267) (lf 8412553067204515938358) (lf 352267) (lf 352267)) (node (lf 135252682399922) (lf 127557845942340) (lf 135252682399922) (lf 135252682399922)) (lf 7315742797) (lf 6641584557038233780252)) (node (node (lf 2214797321) (lf 13690830920) (lf 2214797321) (lf 2214797321)) (lf 98531217821735768159698950) (lf 3293455) (lf 1053928081825988636)) (node (node (lf 1400999) (lf 14227914836) (lf 1400999) (lf 1400999)) (lf 14027423888) (lf 3408225) (lf 810742497369554988)) (node (node (lf 90673421238059478307651620) (lf 765688905285681164) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6241755165) (lf 983051) (lf 7527091336166825705524))) (node (node (node (lf 81605370723245044590002182) (lf 8412670160794827784246) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576050203) (lf 8781650092559614853200) (lf 34638576050203) (lf 34638576050203)) (lf 974931) (lf 774704904257503260)) (node (node (lf 119859250954395) (lf 786504) (lf 119859250954395) (lf 119859250954395)) (lf 99740291233317385788735498) (lf 3522861) (lf 94569274638376)) (node (node (lf 15369412773) (lf 128657222615126) (lf 15369412773) (lf 15369412773)) (lf 102762974726246480931749908) (lf 3457387) (lf 819749698234925100)) (node (node (lf 7449600047) (lf 118757993480214) (lf 7449600047) (lf 7449600047)) (lf 1585320401457348688) (lf 6862963498122637312024) (lf 954862082686779444))) (node (node (node (lf 14026940557) (lf 12214648886) (lf 14026940557) (lf 14026940557)) (lf 1564735) (lf 958517) (lf 6863008536317934354460)) (node (node (lf 1302559) (lf 981896875395989580) (lf 1302559) (lf 1302559)) (lf 100344827939109294114897932) (lf 3522875) (lf 918826688061177896)) (node (node (lf 3288670247) (lf 125352379449440) (lf 3288670247) (lf 3288670247)) (lf 1108007568621101266) (lf 3219847) (lf 7896161321232462676012)) (node (node (lf 11879686289) (lf 1044957169676173338) (lf 11879686289) (lf 11879686289)) (lf 59930162274341) (lf 7527091320773662916632) (lf 8634031088580233429044)))) (node (node (node (node (lf 188423) (lf 8634103146174271488052) (lf 188423) (lf 188423)) (node (lf 99517816152213) (lf 1071984266072408106) (lf 99517816152213) (lf 99517816152213)) (lf 1925227) (lf 8412697165899917639704)) (node (node (lf 98966516727957) (lf 963872581281824826) (lf 98966516727957) (lf 98966516727957)) (lf 55530505183301) (lf 210014640521278) (lf 954848889352650780)) (node (node (lf 88521357631641) (lf 981901273442500692) (lf 88521357631641) (lf 88521357631641)) (lf 14966972615) (lf 3359063) (lf 92367030583336)) (node (node (lf 15772000427) (lf 8191147077034557440008) (lf 15772000427) (lf 15772000427)) (lf 122060489244826) (lf 12080021511) (lf 11543511084))) (node (node (node (lf 80999653353768227677749252) (lf 1026920777310076982) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421721) (lf 999917877820375110) (lf 3691421721) (lf 3691421721)) (lf 7315497005) (lf 756690505747988508)) (node (node (lf 119307817394313) (lf 116554675683400) (lf 119307817394313) (lf 119307817394313)) (lf 14362984647) (lf 3277083) (lf 1026906485001322524)) (node (node (lf 1859755) (lf 14228062292) (lf 1859755) (lf 1859755)) (lf 5704933395) (lf 3375461) (lf 98967589650476)) (node (node (lf 90673421238059478307602444) (lf 1044949472155140108) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6510338135) (lf 7822122132363240767512) (lf 8412535051706494795828))) (node (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (node (lf 11584825526706189451290) (lf 1071984269562069086) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 679987) (lf 6715425576528734748700)) (node (node (lf 33537319477275) (lf 128649974825032) (lf 33537319477275) (lf 33537319477275)) (lf 129207314800843) (lf 3391797) (lf 7527082322370501181480)) (node (node (lf 125906229502117) (lf 1053962166686449754) (lf 125906229502117) (lf 125906229502117)) (lf 118761551708308) (lf 3359091) (lf 837764095133827116)) (node (node (lf 12819226795) (lf 118758396182550) (lf 12819226795) (lf 12819226795)) (lf 1859683) (lf 774702705234247704) (lf 12080185396))) (node (node (node (lf 14027071633) (lf 918836583665827898) (lf 14027071633) (lf 14027071633)) (lf 4228309023) (lf 8121147479) (lf 819740900531290140)) (node (node (lf 4228112411) (lf 1053954470105055308) (lf 4228112411) (lf 4228112411)) (lf 936861435992506508) (lf 3547567) (lf 11274879016)) (node (node (lf 3288670217) (lf 128650914381920) (lf 3288670217) (lf 3288670217)) (lf 119311441764505) (lf 3441021) (lf 8634031084182186917932)) (node (node (lf 3691421747) (lf 127557845647392) (lf 3691421747) (lf 3691421747)) (lf 107598678076771388835266596) (lf 100065759117336) (lf 963869282746941492)))) (node (node (node (node (lf 79790579942186610048679940) (lf 98964100399156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12148048020) (lf 1071984266475061296) (lf 12148048020) (lf 12148048020)) (lf 13355938164705535475786) (lf 83570937561112)) (node (node (lf 84022336846697872777953286) (lf 12483035194) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 55531042021381) (lf 3293443) (lf 116558702215196)) (node (node (lf 10805813401) (lf 116555078434900) (lf 10805813401) (lf 10805813401)) (lf 53331750412361) (lf 3359067) (lf 11275272232)) (node (node (lf 15772115115) (lf 972886380290555912) (lf 15772115115) (lf 15772115115)) (lf 6241869909) (lf 589831) (lf 1026915281094344748))) (node (node (node (lf 112711552868493) (lf 8043699250522946633782) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120623129) (lf 1071984267951456326) (lf 8120623129) (lf 8120623129)) (lf 7449960495) (lf 756690507358601244)) (node (node (lf 1269787) (lf 981902372551442504) (lf 1269787) (lf 1269787)) (lf 44535120453641) (lf 3211553) (lf 6641602578033813061672)) (node (node (lf 55528894308389) (lf 14362083414) (lf 55528894308389) (lf 55528894308389)) (lf 14698586323) (lf 3506533) (lf 7822239236948668891180)) (node (node (lf 96768634470540) (lf 1071938082556788756) (lf 96768634470540) (lf 96768634470540)) (lf 122610245099679) (lf 702645112806801432) (lf 7527109350565335220276))) (node (node (node (lf 1140957193) (lf 8634058111277509328950) (lf 1140957193) (lf 1140957193)) (lf 104466155389082) (lf 2023603) (lf 7822230220953321111580)) (node (node (lf 85837127663780156267462668) (lf 128650914381896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 128657491853515) (lf 3522869) (lf 98967321215016)) (node (node (lf 10846928735012546469894) (lf 125358956118106) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1761367) (lf 3252619) (lf 94564443029548)) (node (node (lf 16040583343) (lf 936857579513495574) (lf 16040583343) (lf 16040583343)) (lf 7181492323) (lf 7822230218754297856024) (lf 8633995059783214399540))) (node (node (node (lf 3422740499) (lf 1026922976333332538) (lf 3422740499) (lf 3422740499)) (lf 12819325087) (lf 974903) (lf 7822257242551085383708)) (node (node (lf 12819112095) (lf 1026932873280389196) (lf 12819112095) (lf 12819112095)) (lf 7449747535) (lf 3195211) (lf 8412634124301227360296)) (node (node (lf 97318121808009) (lf 1053967665184194660) (lf 97318121808009) (lf 97318121808009)) (lf 14564360344) (lf 3359103) (lf 963864884700430380)) (node (node (lf 12550840499) (lf 127557845680164) (lf 12550840499) (lf 12550840499)) (lf 127558718603428) (lf 1026904284635660312) (lf 117659824472116)))) (node (node (node (node (lf 11275468937) (lf 837769591081353270) (lf 11275468937) (lf 11275468937)) (node (lf 4228309015) (lf 972886384317087812) (lf 4228309015) (lf 4228309015)) (lf 130857656139946) (lf 128653061865496)) (node (node (lf 1677910037) (lf 1053944575440011322) (lf 1677910037) (lf 1677910037)) (lf 15302557893) (lf 3195149) (lf 981870487116922908)) (node (node (lf 1368229) (lf 8634103163766457532500) (lf 1368229) (lf 1368229)) (lf 12396576851988690042896) (lf 3490139) (lf 7527082324569524437036)) (node (node (lf 26941055131661) (lf 127557845450760) (lf 26941055131661) (lf 26941055131661)) (lf 6510321741) (lf 14630469643) (lf 128654404042796))) (node (node (node (lf 112161729937549) (lf 918834387595395126) (lf 112161729937549) (lf 112161729937549)) (node (lf 8120508441) (lf 999917878491463760) (lf 8120508441) (lf 8120508441)) (lf 16040706222) (lf 774704902646890524)) (node (node (lf 120409073885339) (lf 1026940568519524424) (lf 120409073885339) (lf 120409073885339)) (lf 1663051) (lf 3260711) (lf 7895981175048344272936)) (node (node (lf 12148088997) (lf 1026938370838528086) (lf 12148088997) (lf 12148088997)) (lf 51132995510293) (lf 3457383) (lf 8412535047308448284716)) (node (node (lf 3288719399) (lf 1044949472692011028) (lf 3288719399) (lf 3288719399)) (lf 122610177917086) (lf 92369177608216) (lf 837768493582991412))) (node (node (node (lf 3288604689) (lf 12214599734) (lf 3288604689) (lf 3288604689)) (lf 4094124061) (lf 135255098540210) (lf 8412526031313100505116)) (node (node (lf 87971467575444) (lf 8634031101774372962380) (lf 87971467575444) (lf 87971467575444)) (lf 44535388872717) (lf 3277113) (lf 7822239234749645635624)) (node (node (lf 100617059377319) (lf 128657491050586) (lf 100617059377319) (lf 100617059377319)) (lf 119311441748167) (lf 3449251) (lf 7822338316140471222316)) (node (node (lf 11879702701) (lf 130856380121110) (lf 11879702701) (lf 11879702701)) (lf 1925347) (lf 98966247473176) (lf 8043735278220454035508))) (node (node (node (lf 46731190542357) (lf 918836585410691130) (lf 46731190542357) (lf 46731190542357)) (lf 1564849) (lf 16577642678) (lf 1026906483658915868)) (node (node (lf 14966841503) (lf 128656551526476) (lf 14966841503) (lf 14966841503)) (lf 7449862223) (lf 3490125) (lf 954855486422417448)) (node (node (lf 1044931881915957412) (lf 936825696159399948) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 52232909840411) (lf 3473791) (lf 963864886311043116)) (node (node (lf 1532083) (lf 972881984257245222) (lf 1532083) (lf 1532083)) (lf 13208400242012121219142) (lf 954846690329395224) (lf 8634058110177997701172))))))
set_option maxRecDepth 524288 in
private def p19747 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b5c1c24b378a5615aa59ac1cf00a92cce0f38037036d2cc6026801e86130c241554b2f8832099c0c38252965b11142454b2b80ca00fa594c27303f6094a593c03901c9072e0e5827c964b0c4c1b549cf843e273a591c3d107d52c8619583428a7714ec2974b1b86562c6a264c3d109912c7e24383af15aa0f2458ec52b0b012c6e56a83430a0e15f258cc08704252c5e19c838e962b099c56a4b13866e0d32588c52d0a892c3e01c81ba961b2c241a44b0b85d60a6a584c50b0ad52c1e1d68b05872a0f22581c337069d009e21280269603141429883e908960d0257fc33706a52bee23583db059a0e3457d841c95fb10c42454351866a0d4257dc4310752122a57cc54f0a8e106a57bc335069d2bd6166839295e70a641fc4af188fa089a577c14f15012bb61ed841c95d70b341c64ae98a4e0f1a573c0bf071d0e1e1d6838695cb146c283834295c715042aa4ae1862a0f1a56cc343068201e414480e505ea040418a83cc95a70cdc1c6456f872e15ba440c191083d1dd61ed83f68af32b64240457583e2093a013c029004e15c22b9c55d0a8915c61e9841a8adf0cb41c444c1839e094456944a7894e1304138456d876a0ce41c64097843e025a2b4c1510acb07e4109455f866a0d3224dc53d0a360e0a16fc1f5042100c6056801c8033001415c82df0032126c018455787b60fd22a9c27700a91536035801c8a970e8c24443ed862612fa076c3ed01d90c7e0f88248808f011c18f44bf83ae10fa24fc3df08450fbe18882aa87db12fc26f824080eb088407684ad00e90a9e031801e80b315ac29583c68017016400581a3054d08ae17084ff0ad5088e111845704550a9e011849e805f008c0174017801a005a00cc00d0031056623183ec8177118c1f74025804a02ea0abc01102ad004e00982a6813300440ac400f801e026204dc00f0135025e0078096858b00a41624031804600c2106c46704190d162328344869311941a4434788ca0d1a1a1c46506850b1e01482c6868311941a043f188c60fc21f4c46307d10fae23183ea8a7b157c2a945338abe14f2289c55f0a2514b62af853289f715b42b444ef8ada13ea261c56d0985070e2ab81c289bb155c26e40478aca011a273c4ef09cd135e27784d6898f13bc263452b8a5a14aa28fc52d0a3d145629685148a1714b428544ff8a5a13fa259c52d0965151e2a685468a7f153429f44fd8a9a13f227ac54d09e914d62a68534892715e424945418af2150229dc5790a75137e2a584de891315d4244456b8ae612222b4c56b091115562b484888a9f15c424444958ade1222228c55508a1124e2a784508007125400141c38926000a076c011038501d603a800f01d9159e0378a728a47018c00e44c58a9a13120eec3db0845017e02f81dc89db0efc1e084eb86720e4a260c52309d912f60e2801101de2b840ab84bd0aae13aa24bc3af0ee90e06001849709810dee1c0837b14c1070e0e1815689e713cc27bc56709ed21fe38984330e291406440843310fd128e2098a60863f140418f40478946011a2a8c56d0aa21142570c24704e1128609081b6805f003402b802f0032126e24d84a095bf0e5419883ab0709138e2b684e295bb01ac00f4adb80ca06cc01d44978a46125a56cc4890ab615b42b54ad78af614662b685188abb157c2ae44a7894e011a282c56d0a092b5623a83af091d2b4e07d827c95a307cc134824a8aef15e42bb8aac959f0c1c02a4acd86260efa24dc557093513862bc84e09597014413e4a6188a21224530854e95932b0c2474ac788c22ab4561c48914c215da264c3eb08a22b0c29744a5894a011a24fc02f03ba127c2b384c8895715942554abf802e011c55f8498895f152c25740ed81da025a25dc565097513c62b284f0958b04240238abf096912b6256854b097d12de0848085096e12a62b384a8958715e42a741d383a608a2560c57b0a8715b42a14abf8aca128a55ec0491577012c13e4ab988d6123452bca5709012ade18a82ec829b05341084ab588fa07f4113412b825204ac22f401b803602d2559c3a102060f22558c03505e92abe2368480955b11ac24744cf8ada133a551c479054a0d6a1e5c48907962a8c2b54aab88ee123a554c087154f07dc1094aa5878e1414551c56d0a4d2a8608a8a9f8112037a54ec33506de2a6e044834e8117022c1094a33854a28ca2a9c55308a1141e2af85069533140c28bc5790a2d2a5e28b85790ab12a56228851b0abe154a549c35b0a06143e2bc850e952307fc12a44d18abe1342547c119006a0382546c29905d92a2e16682ec95131204543c3c7064f15742af852886430c840268326950b119419583408247048c541c12104b113a62b284e8823b0134028811c80d301a4054801c950307dc1084a7f88c60fc453ec4890a66157c2b74a7b8246049422f42a986120aa253cc30b05b129de229845906cd29d6055837694e70c141924a7180d605dc00f4a6f82f2007a1b5c1cd087d0d961b5845506c929b6182832500920efa535c365077b0c0c15543b9877a01441dc4a6980da0072533c45d028e0842532c3990582109c1c18a638912145c530c5790ad1297e2ad85318ada14c252ec45d08aa03ec1134a5b87320b041c44a59872a0e1252bc55914ab15e42bb4a53872a0eac198838294a30c64528448188c21202528c2a50575) (ReplayFast.packedGroup 6 0x1a3648783a10d19323e2138c8c950f2a1c5b04573884a15cc6274c8d989e2b0463f4c8b885a13ea5b4c1390e8514de5b485368d3f0e9434f4c3d987a12022eec2370bb9322608b80e4990f0f745fb4a97857e2a5a4a7c78512aa10b43c287ff12c2253c130846b176932161cb839d129d1a7e1cb839d0d3d320e2c08c7e990315ac530850b040a0d0a63fc43308e6122a63ec32d0e0131ee118873a98f30a545804c6b84c231aa63bc39708ca302c6118a6298eb018404f4c73872e0e743fd48e7872e0e8c1ce88e698e31254268852d18df083422683ea98db02dc12b4c6b82723102634c3af0915319e1ce866e98cb158429f83fe98a7314c3d04729884a10a43944bfd87ae10cc5fe4c6387ba0fda28ac23110890d6e29585150a1611d419583af06b52e0616480bf17ae0e3c22c845d150609541fc82eb01c22b645c0470188ca1c02630cb2904e6316a56cc03501c22b640714c1f983e083262fc23110c53176118873e98b7049c5e54c598462211a62bc23110693156118873698a708c43a14c5184621cd2627c3d70866105a626c429084e1c7a5e9cbd3017e038407181170125312e26b820c989307bc1064c4783f609cc12a468585360fe2341c685188e1a0c1cf868e988f0e841d388dc8d0b0e8c1ce83a50d0931160a581b4988706145dd81ba98830f4c2128c3f94fa0faa32fc3d3084a197a61ec55b0a32294a61dc301064930e60f1817e8cff02e433f4c3797c62ae261ac23104761b92619c47507662b22618c2d906020bd230cc23d0c310c9e1e48327090124c61d78930985f08c44324c2d88c2118c4094c2b83c606ea614c3490682082c5bd4571884a15c25edc079164d2be61fa83f90296102a56cc1150125147622284808887156c2b185050a562b62220caf90882110c20d851d07112be62aa8af90a2e2f6a613c12f184b04841fb4c23865a302c60d851a984308c44254105820a011a60fc44f0685307603783249837141c10483429833099c60bc0b704a930560f1814b0375304e3588083125530461d7835c91a310cc4684c0f886625a2606c433124d24161d683af1209302e1968b70952f0cb45b88a9716c10d6e1a0835b05660f1a604c2350f59301e5b88a990681301645a892914662432601c43314ad30064b783ad12c115d612d857497ff079c0dd4bfd854a0ffa5fdc54508352fe61d783c897ef04841fc4bf58a16158c5b04bf395aa1fd25f8c6b5010624ba5f7c46108ca1faa5f6c66304be1f022b9c573155d174e11a85d297d7156c2404be9846208f411d85ba97cf04041424be5803e02c2519c43314652f862128be097c710cc40a4be187a62be25d4c811084a20625b9c3a716e52d1e1b78b4694430c545104b87975228c21c3c425170d03e607c83c080b70e541c3401980b60062017c005005d017607e805c9673109459c4bdf873a2c825e9cbd3007d2f7614e834c97b7112c1c44bd9817e0e425ebc0bf17ab0e3c22e825885ab00fc021804d179a0b525e9c04d05a52f4618981d100a92f3e09c81ac979b02fc5dc4bcb83f608925e4c135085a2c8a5e3c1f704a92f165e28975085623fa5e2c427084a23d25e1c26304ca1cc25e0c47d0559288615b8a20974f267c5d38a30977f11f41144bbd852a0a4437348cf91f20a3c46741c5838a055a5ddc06300792ee619b838e976f03f40614a5788d6295c2454bb5873a15e221ec25904f90176185838b077d001e003805d002d10ee21d805308792ece0c881b4976310ac1f44baf872e2cde1968340879b2cdc1e643bb86f20eea007c0f506b2003a510ca21057228b25d6c37706ea2eae19a835297530ad45134ba7856e29025a3c47d168d2e961cb8b5697470f4c21283ea974311642298368973f0f441f44b9d871a03125cdc46b09152e66166841c972f00e417a4287850e0b125cac139085a0fc25c9c20b02b12db62168b6c97230e545644b8f946a0ff452742e385820b8a292c32b15460f1c2878524958b116422e813081e70bac168409f81d22b1204bc0f300e6027c04b4b8d859215b2348c2bf0721197e2a78547082d14762a3851c8b6b197c5c685b501021a425c6c07d0106180232fc5dd0cbe01fc3f14b8b866a2e2623e845e970710ac5c14b8785222e161e983e886db0ce41c6830906d92e0e14783e8970303dc59a4b7f87d6112c1a14b7d85222c025bdc44b067a02ea58dc39d16352dce1328b7296f300fc0704b77859a0bca5bac29b07e92dce217802d05cf153c27e82e696e30e541d6838296df00e40db4b67873a11945b34b6d826a0fc25b5cb3707912da6285834088a30d0c285845096cf07cc1348b3e96cb13ec5b1c55b16c311ac2404b5f88b608425aec53509a52d6e03c80e296b30f4c1f54b57865a0d0a286c4d70a192d56002801689cb151c2724b538a9e14d41f44b518a8e10625a7c18915c72b8c20c4b4d9586123259fc25d167d2d2e1d68384961314f42be470196120d022bcc4610af11bce38086f3051e1ba25a4c44508960d6a5a3c335168b0d9c1b48b43861e0aaa5a0c429086613ec2bd8990967f10a40c4855509c20922096c12d025e117a279c45f025e0962163c2f9050e004c27982c693fb03ec12880c2932311cc246431186220aba4c6c98d132205a44fe498d82ce05bc4c64b3d8aee156259dc33915cd2ce61e980ba95af)) (q (ReplayFast.packedGroup 6 0xdd41a64a6f88b211745798a8301ba10d2536c089022e0d4c0728459006a2bcc1fa8a6f01611f5e21787d68fa70e7c1ca87d294731e2456f877e91d3018c058483787ba04c2324c08901c62a8401f45e9873e0e5441b459b975a0d5221acc3105e500a60148337017e0e4c5e6830b0212304c1e0834d06370d8425a42c3847a17ba0e7c231047a17b2084c29905a5017611885e880530174161831b0752119c0e78109086e00a46588903086a166c3248788886b119c1608c4f083500a601484348213119c12288e9086e042448087a1152e19261308058896b07fc1ee845e80531924014431b94da2a32161c31b05320b0c21bcccf084e10a43b142c38636073c02e82c3086e12d44b146138c262a7449a459b8632230225ac29908ce12d41308c9a896b106c1608299120510de161831b0532073c474896108ce0eb4661856b0a5610dc54b83c6886f0a6448042c386360a640e7805d048a0c8408482c3086b23ac21a839f08ce15ac2958437194a230221bc3af047a184454e893285870eb401482610ec60b0451c83190eb500a61d6839508d6119c065841b0aaa15ac564802905820b0c52a852b17360f1c1e4823d086e01842cd809e8213032c474895f08d6119c1d6879f04c215542b58ac916d629542958231047a03a45cd83c7038e0184138810909d212d2597c3d708662cbc4c8459d863a027a18dc31b1912167265bc95f08521e1a644c97d08521e8a636cc6d084e10a43b24c6d8f4210bc480459d8b3a0c6c4b1459d8636073c02e859d189f09843d1459d875a0e54233856b0a5616744be841b0582240a2cfc18718d916765708a8c86370c6c1188cc719920f2e21487448637073c1e58c4f063610d613087868637257c23380cb11d616742cf839f0aaa15ac52a852b191224cc1d78ad517360f241e381c7086a08f418d809e99132a7411e8610989f313c644864984c21d8c160864899370eb43b182c10eb60c84647c3191471313e6278c89875a0e54233855514aa332c20d8c7f058223ea62dc08919110f2e02e81cf151a0bcc18a83cb198e2f2e118885887972f2c1e582610462331c3a243cb875a0e5401584670a9e15541e58ac7083608c42628a550202099c6638b9b050a10540ed81ab0e892f2e5e58c4f84c21e7a5e5c3ad072a119c02c41cf839e2542220c2731795073e4b68971039e0a6422082610f1d1106627823111e2217c1608399188e2ca405b81870881313e214878e839f08c4663885e80bb073c185805d077e304e07f8a90839f08040e74bd78462210a324c3ad0ec6323c3cd41cf839e2f343d186490ef708c43a2441b872a106a0e7c1cf0ef62f5c5e6842904c2119c15f8c4f1826106e2aa85170a9e151c1d6805b16e202dc225844708362b24629c1871935313e1ca8c1298470ebc52b4c1390b208c44b14bd7979a19223bdcbcd0c921dec5e9c73d04621e423bdcbcd039e192413084290ef6119c2a7854710be0afc1188c4e95b3214c1cc88388ef72f343bd45e9847a17a2324c64905ad1dee4a8839911e225c432486b18462217a324c299198d0b5605b8388839f073c65b86b1197e0b54233892b12da0e7456c8649010612542838bdf0ef6314c5adc273165211f462d4ad985aa1ac40e7892b12da0e7465b8cbf08ce25d46098139092a13442838c1e935b119c24a854f09a2131410681ad00562d6a4a7c07911ff040406f41cf85aa2f4c16a896d039e23fc05f8bd705920e3c547845d135a095247fc2bf11fd073e16a894f017e2f5c164838f08ba09540e78ad90aa5253e16a896d12561ac465f82bf073a119c2aa85171816253a4d6c27716691ac635889ad05120b544b6892b073a304c1a4850b0ac62d844be4bd397a60b5a54bc31911a926b6665897c8d630b54358891197022f4a358c97d05aa1ac44b648ff8dc609843b78c230f091b8e1ce839512211ac64958a9712bd187e09c8a7e85ab25f43718bcd05aa187c4b6467188ce2d9230fccbf196e119c30f83a116c9187e1188cb90ce10b563718bcd08ce33344b682d5051223fc3cf86b111aa0c645b942d58dc62f3419b8ccd12da0d3416a823d064223fc3cf86b10c3e235401683af063226b2667c8ff085e1e7a666c299199708c4664c869198f321c59446e38dc625f2662c10316d5330e13087a08dc725b43718cbf12be0e543cf8261198311ac2bc461f928e0dbc30f4cbf92ea10b43cf46e38dc60b5a65dc23110d11b8e14c8231047608f4371835319760b6265ec273044532ee14c804d0602321c17a8b29007602242f646e3853211641fc8c87165205043714cb9965209cc093822291d30e7c1ca88e8996f098c65ac2610c9124c61d689309967007c05a4cb199620e641ca88f29963254c1cf88ec995f09843264cad81120dd2655c3b3075a24e2351c6a312a60e6c35546a3872a0e8435148058ffa0e544024ca9995219741cd87fa99530e541d0865a8bd708f42f54ca7846221741ca8854994b0c641e34ca387d6328652f8480993f113c05d4c9d83f62e2a64dc26704ad326622d8252992f125405dc4d10a5a083405d8c95851201e41a94c9390160e84332468999261a241cf86aa99270e9c1d088f2989f313c4b546558caa1f541d3865c8cab0e7c1d0865499230eb428d857d00b6306660c8aac8d1f1da41ca876a8d1b1a341ca839b0d1d) (q (ReplayFast.packedGroup 6 0x19c40018cb703ee2d842ad85590a862954597895a8ce3258c10ac00303ee0534014876f0ce2085439686ff047e2c642ff472d872e0cb40fb85a396c2156c28285a2842b07dc1ca83ad0ebe1d843968b61057e15642b18a550a562ab41e38267062a2f1c17682f107e6037410a4671800600a4338891b118e23c41468bf5175d19c60fb80290ebe238416086708edf25c4014892f0eb3000c0fb814d08161d623b0c3dd028e0fda3afc3ad065a0e740fb875f0a3615f43c68aad016e099c5e3475f8a0e168a3acc39d03ee23bc05b878d0a36141c5d782890e870f741fa472d925e19c65b0855d1921168e28483428b4307dc2bbca831501145628b83848a1301e410944fd851a0c645528bae895f146c2838bae87b3147c64142e7874623c2084c3d9103a12bc014800302120f645f782e7075213f424387d90a12160429583c706321f3a284c81918fe205227ec4370fd20e745b244af90120f66084802900060b9c1d483d912e2313c2338437125e0e7427d857b12fa31fc4bd441389f615ec24543d98052000c05f82e70752311c08483d9082609843bd4413817e311c2338437005230841ce849516d6141c08080df00f20d0c223857887b3000c05f8c470d610f3618582d286f701e406f42e7817e24441c8424587522f62078c31507520f1a03dc0811749009647388da8007000c084880900f620043e9872d0fb21f3c196828d063200945d782c10a0a32b4574407b966e000e65c810900050096146831906820b8427e8508800700a428a88e700060094130807b0f121e843b2875d065a0b041468c0680f7098463d807b065a09842428c77075a306c1608529194a1d6203dc26118a10096233802518da15ac285807b118623b4146831906920f341738079020200ac072407b88ce155452a856b0a3e1e3403d80f1051a31f2078c7d711ad01ee2338901107e106c23b83ad03de0dec209848a804b19c41188009801210bc2138742801320ec2148734800700a428a80cb0ec2000c1308bd28007239c23382450ad613fc285851f0ebe218447988c90b461684519895312de23740f7828d08ee299453082c105ca15dc07883d9001201ec01284af00051d7e47384670ad6142c1188839105a214c1468bae8a2b14543af8843046224523afc75f0ede098462a87728edf119c3b7892d1542238a3b7c46718ae08c455088488ebf1d7c21784270edd1d7e46f84290ebd145628a891c8faf0b04605472d989a1f5c3964b3780521fa252dc32d14b123764798a3312a6296c4b748db91ba0e7c1ca88da91bb23741cc890e91df0f7454183f68f1b0cb45a547618f1a109c21487608f1b23bc217878c952324ac2148770868b0f740a083f882130d145478109166e2cec5c683b7152209d402a4b37868a311c0148b3716820a2454882670502037c03c8bd7198e20725ebc46b0902156c28283c5175e25425a0c3dd02460fe259bc92f17ae1fa21a2c3dd068a0fdc0a080bf068a0f741fa82890052333405f83dd068a0fd41fb8b3704ce0a2405b8029180a32244978b8119922d02602c345184e2ca461a4345817e02dc084802907ba0d14602828916b6332c666c7e9103a2d842ad8505175e2002665cccb191224bc4b18cc9865a3322665cbd708d612042ad8505175e25441ce8cb708ce13ec1308c7a97af14544958c0d14ae0eb45eb4cc997020d04380850304c2145c3c88b4b0f111bae11d86ea980b0fe459bc12104a50d16014826719860a24602827304ce02fc1a28b37198f2e045a0832d198d2d0623389610f1225741308b40966f11ac240855b0a0a08c442f8859073a2cda1a2c467017e30843b982610689331e6448c4f0e01330e1ee83f9186f050420546e184621b82602c819186e20725c0c39d072e254a585c3950dfd0d1648e8915125a1dcc1a289289467254c196891c8aef254c48e8397068d0d161ca8b408213042405f80291702304c1d483c105920c3c1898c3115220e4c14482670652311c5858079068a15dc2cd434586e2301451983450a062954658cad5155621422bbc23110960d142bb8502946723244b78939146625aa602c371180a24b2618c30505920bb25c0cb8117b12c2e0148109017e037c0718c3116160e4c22e8c878502095259ecb3d16c130c608480bf01be0a04643825695630c2c1e043c5873a0d2219dca4113de0f14525410999720422129c1ff04a50426014833b021129be098819300a924ce1ca891492270cac49944b5872a244a037c06f15610c6e11885c485af0ebc1d68932821311fc25a402999360c6c0148337179a02fc1c9830b021100a6014831b05320b5c40e8c31153a2d6c5374c3186420ee440487ed186132b61d687fe993b118427d4355869a32b41a9431b86aa0cdc5e680bf069a0e4c609830b06360f0264dc1f7191f02341094c318fb2200440c87cf0582323a3f6c3af075a1fb21aac02906aa0cd454e8353011a20746188a6f94de177a618c3dd19392a5e13382848b3730dc40c435586aa022454b859a94df08dc3d8459b80520d54046859b016e09541338a6e952f117454b4aa18582106a537c81d10122d842ac8a5514db2b543fb459b86aa00a40468809103a2d842ad851914d90d561aa859b06e903de07b80de8b37166c4744a6d8fee2b7c40048e9822e0394474803e8b3729b42cd8a6f152f) (ReplayFast.packedGroup 6 0x211c3af88548883215411b860e86af00a40018978839f07ec22e80bf15ce0e4c18581a70112073a014c1ff0051069e1a980e305d60b4a014c1a712da11045ad802908822a7422681a700ba0d5a220c44d07a6069c01484a3000621241ab86b11652061c093844108d211443bb87810f160ecc2198a63091511460018849089a0d5c0d386b11652061c09c83d3181e10642a2852d16b111360d3897084070cc42b58c330a3e099c60b83848053069c4b684f300520d5c0d3846b07a61094231844d040625441cb832d1901080e100848704060824477832d08a11136212846b089a1daa279c029034e02fc62386b106ad128e2cf88ec86af0d5c0d38808883702fc12a435786ae069c65c8b1910be08dc30a44158766168a1abc1a71016323c014421b889e0e120d3c4a304360d5c0d3879f072a0c6e231842d04c22d920d3c4a304360d5c18d81a704622d6c3a241a7875a10941ca846304c2069c0808b6a86370eb41ca831b022e069c3be83310b462abc3cd41a7875a11ac212839508c604e413084fb0912106c563857b098e099c2458285082a069a18dc4f3197208f418d44f3884a0f4c23585088947128c27988188c230cb42d1c55b0ab2146452a8c19070913ce10d835709460eb45f18a56892f08dc2ef421b84362d6c24b821b0b3e2f2c1ab449784362d6c251821b0b3e125c54e85d906ae08dc3d5449789460d5c10d84970b3e13cc1188b5b10ad13ce10d8b5b06ae11ac251821b092e167c2798c7a8a1304e465144978b3e1f7c2cf87ff16c2156c29883870f91086e1ab84a30006086c47688491002125c3c2895902720f445578a5f07d5125e235895b0272125a10dc3570946118c10d88010a121b8c46d8785085a2d92284c46b09e6125e24b8c030f0513ce212844d8272256a10dc357094602fc12a82590436113405f8c470ef511360c3844d073a02fc6238c20843702fc62380030eb221240c3832904360f661ce87e88437099c235846307b21f9c1e984f3022e037c53680790af615f428285510a260d0c3d487dd04363042279c2810b4511361308139085a02fc231882d092a113429683ea87b3118c27d854f158e15ec2a383a917e61a442b84357894600a41ab83d9066a0e5453e8463075a207427980b70f4604e413084950ad6147c2848a5889e729f4231825504b213cc133818708d2123c564857b04c2150c3d0879d08661dba1ecc357072a0de40148a7d0946118c3088b29188e049c05b844108aa0eb41ec86130a3e28e452c813904c2112c2278c968c2716042b582610f4231fc3ce43d9875a206c3fc881707b22b7a308c357072a00a453e84a308c6184c05b881d0c222524428877f07a607bc23b813904c212544738a608c270eb41ca8a7d08c609541338cb10af615f427d881d04c21e843a3877f07a60cc447f4611872a0de453e833112bd14262258c9e86af00a425185090b3e200c1ab8b5b10b50d5e1ab822f0c25167e05f8a8304b2049c4354509805223b44b144a3991e00a428484a28a8310944ad45098aee1d7c65c8b1910b208dc30844a3805232e458c8508848b128c2cf4029800625e40ff82450f2200a4405826112de29f4497846310c22e0427d85550af61504597896a90c31e4409c826112de29f423180bf188e095412c8a8310c2099c09381ef08ee26b443589111271091612287a291ff07bc23b853c90d702fc12c812f04aa09dc59d8339076a0e4c5378a8f05a5112603c88ff163d09164978029048a07ec0f6839d14fa118c40e8261027212242aa84d70a2e083403c808110d611244b086210f1a045c46e486b82720984231848909ae083403c80bf105a037c0c3811704ae17c413389ac848b24bc1ce802914fa118c1228aa11036258413083ad09f615542bd85170f1a02dc623825510d6099c5554aa1903a1126231839d18d5069e0ed81a6848b0e7453e8463017e311c12a8267048a206c43581391359091605f8259030e0954133839d14fa118c40e826109f620b45f0857b08920afc122848e805325c449781f7073a2a845408a83016e1e3428d850700512a862d0896294fb10b421287a094cb15f456a49ad817e11dc0f78261135a2b240c383a917a9298e5608418946708c43f8495f88c6257c1e987a112c2098441d495f9466098451c895f0e8d28ce24a856b11be147c56f885a92bf237c28d437b816e0dea4adc48114be2d624a7c2950522229a488c3d308c60cac249852f099a2ce419f820c91df1fec130878091db0cdc3ac48e7865202ea46fc1ef08f614f246ec0b701bd236e3ff82610f091fd624b82610fd91f9e3fa87e7163e253c58d48d7888e29622cfc3ad08ca13ec2cf857b1659167e1d6839509f615542bd85170a8212443c6841904ce167a424ccbf085210943ca483b94c62b7a416c13913591f5e1ce868e892f0eb424b4609875a0ebc30447d38092014419282d905d91dbe1e984188eb302fc573839318262ac2396ca7d170912d61ce84b48ce30e741ca87de8c0b153c1e98b508aef02fc2bb436985820b821b3c46318810c3e1b38369061e0efa2d1c09301bd042602683c08007042400185a1817e1682284c84b046e181210ac2bf156d00a62848ba4800708544af8671042a000c0fb80290e5a24641cb832d0b451cb63af892a8ce30854014892d12c21d644b74215842a)))) (q (q (ReplayFast.packedGroup 6 0x197e231865e8c33052430c4677966e19e41ce8676966f0e841d288888d57328447746998d320e743554b2d822e02245934b1f831a094a032c191176606e4032803c963b0f740a28af2963709941d084fa96130c3425f4b05846e17e2574c2cb08392b5e3d482350da12b1e11d8c088dbf08ec36f4ac183222ca255bc3d116a51cb6212872c95631a640408664954b02043114aa183e2062412741e583ca06ea549c33715130e4c5db838c95072c045f54a7d831a0962537c299069929b61668bd88f5703f43d54a65875a2e6a531c46f07562a2252fc40714290e1e650838694732a141958a92946709a40f982488c2b115430a42af86060aba46bc3ad14aa145c46b848a930702840538982935b099c5f3499183e6092a4bbc30105e525ae0b8801e85ff0bfc17b83c692c3148c0be41d583aa05824afc3ab160925761958bf5068507d60fa87e692b72c2424749598226255613d82848aff14fc2bf495383c62eca487c117050918161e985350a8e243c1f5435d88c61812097c199025e1072199c3db083d01ce039833306b9251620f81870ae924ee15f841c926b02e456f4931856a2892490c4e30491247e1d6861092270e941a4491188622ae2487c69f0266241e0c381b4920b141454248ff9102064464c4381870207123b7c03905e5105e21284168d3f10943b7468d8d3e1a32477c425170923b62338c2c91cf118c64548db878e2c7424748a988c613ea435c1e703be0152431c149042121860a48a8090b725f4213890290af0eb4555485580662ffa426cb87133d211e1b880b28f5f018c01f4115809204543d743fb85360fea41dc39718f920b622d8453044d206e0ae81308aef11ac2bb480f871a0e4c2b680fd00a9203619b80c8900b0f740a283f69007024c072473f99561cfc4a947ff925210cc49647fd8fc22ebc3fd47f1875e0162257c4af18151f9e08f8bbe8fc70ea424747dd8fba24741cf88e28fbb0e741d188f284570c641ce822a8f5f032407047ab81fe09520e4c1c903311e8619c8b888f3f07240e6841e8f2708cc11c87b28f1703ec064474f84c2096c3a7431f84b60c7a1bec4e30aa20df4125478588ce2fba2bbc4750aed1e0e55883928ef709745684779879a0e4a3bbc0550edb0edc05e838e8ebf2d7c1fb475987b63094211473f875e24d2305c9050c150af618c82bc821f02f408780de8d630cc41d98aa28d2312444c8895d075a25aa30fc03905e1186604382168c2b11741124613803a05f2305c9070766243a304c6090c1a0ecc305420388d6080a017c99f005e26c2307c03301c118061ed8191083e183c300819107b6108c20f830d06d62dba307c0bf17aa0fb412b460183220f6c211841f061a0b422a9c2750aa517ae01981e7036d1776130861e8b830cb41cb82448b4308b411785c08b3f0f4c5c1457788e625122a2c79d0272205a296c139026e1b2220bc3d3082d1456118871e89e70a443e744a3865a244a0d3c295034d11261308139122111063d1835782722072122c5150aa9080e23a847710a1073e23a83b306622b5c24541a7852222a2014c29505222292001c029034e000c4b241a78052000c12281cf072a0e744aa81a7123d073e0018029048a25dc0e7880f040607ec62f4203800600a412281cf101e0d5c4bb820312762a7430c4203800600a41228793039e203c1308357034e25544bb84610756080a0e7cc9b06ad069e0018029048a25dc19b80bf179a0e4c18581a7011a203c0e784a286af000c014824508820d5c5ad886286af000c014824512ee247c2248003005209144bb85a106ad11060018029048a25dc48f84610f2624ec1d7844103f613cc4aa875f101e0984101c849040513ce220844d817e311a220c003005209144bb891f10c61104224c9550ebe0d5a220c2450052000c43189770eb211742bb83578462203a122c449088207ec0fb83570052000c2ee8245073a11040fd81f706ae00a4001844c8893091422081fb03ee11741ab802900061d646538804848b11241228a9d000611040fd81f706ae00a422842458006110442481fb03ee07b41ab802909e611ac230852d089a0cb412244f3800600a41ab844103f621242248b3b0752117405f8393057e323443281f704622032224c003088221240fd81f708ba0d5c014875908921184296854508a2022408b84f301be167c05b883a889300a4001844108ba1d641ab81fb03ee11ac29681ed08c211342a2832b048b13cc3d7859f048a31da220c0290882128c0018449072a255a284c3d70831112665c8449000611041ab80290a12177654e84508a13112400184411092128c1ab80290a11167e39f82610f5d1516519884c8893323c220c029000611041ce8920888311245ad83570052000c220886509e708c4408445188a217ac3d7445184621772226cc590fc51106224859f06ae00a4001844d08822c6422844419632000c224859f005211041ab44499972000c014835709e611242148c5d0e511126014800308920d5c2798509926211842968509102114b642a82310ff91426118873f109a098410144f38892000c0148357163211342208451846e1d7c3004449800600a41ab80bf0eb20954623832904ce21242d0844908a209843b6877918362992228cac704620ebc426444988d611843f187f1075e2c6c2248ac8889b) (ReplayFast.packedGroup 6 0x1e44fa88570ead21de03c82d4905f21dc41788bf04d2215c462467f8cfe22fa3dacc05119515362a68c030f69076604488e882bf057c0ec474985122eca36dc187167517960f481e100a916f62f28237046a16f22f2c5e5047e1b6a119c2331065028e4cf80a313b9153612d82610e9106061ca8a6281f706042a6817e81ef03ec07b4c0784c6099438e4c05885a1d6a5f5c921065223541e98bd48dd71bac3e54bb1879e2e62221c0390ab6110c2988b010652112c144838d07d62e5c1648133064606ea29bc08701bd0bf61d1829505fa11142238537176126260118bea822b00d408a481f9312207a16ac0390ede038c15f82d49807097412d871c907715542b5883b0a2e14ac14482148f8f08c43e34bff832232645a543ed87da094457a4bf5862613b21f6c2cd07da10824fecaeb14da11641668b3b13fa0e420d3c8b5034e23325b2c2310f9127260c38b64931308c43da4985930a029c4e440a1814602844c44bf3829e1d7a086c27d0509042e20583f481370e741d6809a808b0434022810a97db02341a94bcf86f20b4217ec42b05f924c61cb809a8c1f2e6422c8aea8a730464307452f88ba09660cb8258898f14bc29c84e1098e135c068447b8c96098c39741c588f6071233cc679133a24c45164bc7875e0c9a21fc04d087d2886096842293330a3c5d94679944219e44cc408b83f2022a5cec26317392c461ee811f07ed105e4778b11082d26963e7899b846220c24b5c7cd046220ba3f7c7ed0fde1fea3a5c72104b61d2a094c9a5023e2f3c4b5899b024e0ab45a182ab0612014c0288129178e0d6c21e8b7301520a124cdc99b00392f3e4cd815d003d2e865138a31056629025cec00f01061432440c3db03450c365a5830d11012d761ed8af896af202c5f3889896ab097c12d866495cb049c0be4ac992ca0ebc49e4abf847a204253bc3df031e107a4fac149042d26fe607896c91bf237c34383a111e11fbe1d987ee81e32a2c0788aea8b6f16dc53b4097937e276c50189f5012e2872558c25b0c792a0e027804903d500ee01d82f08ec710b4215876294df0f445c1481b831e0f7c40d4a5994de11645794a1f87be04c24d3c40b0ee9265e23983ad091d1cb6231872c8497138c28c824b089e296203fc07f0ab5257e0fe83df1715086e1d6821a8b6f2d0c5d0421b81720e6c10d41d383fa11f40e98ab480af015c5aa407f8a0a2e9203ec5b7156201fc03e87ea8b6f181c2db80830bc1244e44c83a10cf9237e1cf83a70d5122f61ce865c90d3219421288688a1b143410648b786120d92407c811185e25e23c6c45708ba04b22d0cbed04b6098c33d451d84d22b5227ec2691555008e215802289e311cc40744ad88ea31a224cc39715c9067e236819e85f3098424c428785f20a1a115c465045512ae23388de893310b45e7438b873a13f21c2c2310b410e0e1cb878c86f722dc1d788bc86b70cd454e8b9c86b30bac14e42b7871629e200bc2b7002e287a17ec39f052a2a0a122cbbd0a4e14a4298855d0a3a2e0a10ac3c7042a0e0a0e2c3af04d22b22067cadf019e257a0aac39d06b503d61cd80b90489026e1968b5706f60e12011c3a318f1005e4cb8a2a8027078c622400f8106244a006c3eb16ba2f9a002c97b086625f2000c057000a005c24c84ab09e2008c00680f505fa003c1ac8abf0002026c0aa8012812f05941108097095a0712407c3d708661002075c0eb01d22cf23bbc80f059e1dda0e8c46308ca22c20d1c42303a210720cec1a3033a269a5f7c19702612f9e0f8825b04192f861d08cc497b304ac1144bd781aa0f225eac1f30aa12f4e19c8aea979b10b409c8531099e31ba490cb3b08b22bd2284c4330a1110462088920929f253c459828f11c12ef61cf8ca496930cdc586c2cd15110ec618b83b1150d27461ed8b3b024227324e5c4791692100a10dcaad0af6138c28c821b04951bde2328b0c8de72ef437986f6834700ac0ce89cb034627425e3cc63053d1bce3798bbd051a1bb25decbbd0de526a64d482228037046c00d44e5854a319455742498832139412440f3884606e418680f2976732841f8435d884a0d725cdc2d712a12e260fd80c8970f08ec2ef422788aa11741134997856e0ae44cb4b8587b610124c3c07114e5260e4c1898695430cdc235835305121aaa068c1f1084a098c09c8aa103122f3c068820c97030cd45374b7386de2bda5b2c43106651056198841496bf06240f9826904ba09225acc25d0f792d4e195829507460d025a8c0ff07812d2e0c8842296830f7c0cb8b3b859a108a34cc699074a0e8448e4933970224cc48e406785da0bcc033803a8b8311942e04b398e7e122a59bc45b08a60892598c43b087e0c34211430182a6088a174c30105d12b3e2608284939b0f6c1fc432380e20c92174c2e90645073603881cc894b0bdc0e384a4839b073456749c780a2012419249a582ea26924b5c06b12d526a60b8828483a3074421f49a596620aaa4cdc04d055500ce01980e493270224061485d9536030a15bc85d13260adc511485d85660ad44cd4691891a11ac348435f86c60d7c22f416190ba05824c3c9870146271a0cfc3d1080506760cf81a1033a26a20cfc9a5033e273242ec11f03091cf63d6873d02722172572c32d15ca0e0a316c39d074218b24cac46716e519e615b82b31329)) (q (ReplayFast.packedGroup 6 0x245c05a46ff84be1bfa157ca27133e213415c82af1481248646489c715760c92076c09d040229c408f8371140a284c0b38a0502422484076491786e2267c04e82010506284c0b789dd023e048448b49218442277248fc9dd122f281411080ec91d323644b889030632290210bc2df021b2a0410b8069003e012c024806b0219239e0b48a0a919b0d2c2b242d785ae233246ec3191205233649b83b3173523260298aca90a7047460e482788ca153c29a829107d2112c38046f587ba07f45c5462f8c5e196c1cb86568c5f0e941cd87de874f1bd41d3862e8d4b1a941cd894c89cb11bc2724825961e04845b7482388de15e2410c43310cd19be337839b10a517a62f48ad88f5b208c412882705fa2082353c7a90f5a0bf43d346958d2a0e741d286a68ef71224273877a85ab2e945d7807905a90e1e1c385f2918b053c43b455f86de157a447c721073a1c9a43ec87d073e223a272c3d709c91de619b87791771230e1d083a50bfd22fe18c87d8917b050c43b485d8296217239bc737174a1cea431c429163521760da81bb024e2582419c3dd15e51e361308bcc8703097441940f381e6107a008c011070108ae146822a8eef0ce43bb43d5901a2172145c14710ed079614583d507d10526431814903c61e340da4037806e079215aca29146a0ad44d048898a4606ea443c85f074219ca421c85f073a212a34ac91907421a52335c66b074a0e5c336466b90860e6c33546e3990a1b8a076ca0d01da281230cc68f110e32140c48618910f1b8c0c48887072a2222371c6e3123121fe11a887e9173097413087c08b8f096c11e85c6903f000c40f42d585120b52458c487123d207e40f88af8f820974397467b915e19ec12e864a915f097c1328750915b045c05846e980921ba244ac807073a1f9243fcc350f61128e25183408dff0cc41d980f48ca31bfc31c825d0ca121ee43d839d074a1a9243dc91707421a4a439c08316412116131867290730e843d5c6730462198a34bc8730d2e0e8448d46b783de20a2060c0c10d6e0e4422e87aa8d6f03041c94183824e060a0b0c161030519a633482310ca9189e313826304c21892313c62704ca1ada399c73304ba096c38c47338e6609843d24835906a20e41d18844827f04fc43b4835873e0e7441a441b83fe106a43bc1f9042103fe07f83648cd319a41d083a7107121864308845074219aa437c3a1073e18aa37fc26504be1c6a334c669073e19ba316c86f0c5a1bfa43acb0f07f51b2e2188a64892f02dc06b42c3858608c424b42c385861ec22ddc8190e5e2d7c3e045b98b7608c411b85b88b771b2c11e85ba876f0edc0614873874a0e74354483191aa10a43ad465384621f6231fcc070c7e0984329447b88f620c4438c2650cc521be1d2839d0c5d1436131850c90c30e94633483384ca098432847d78a4606123e6c23b0f991a3e3eb868f072e1e022fbc5f70cae0e843f048318402098423d47a187ba1e82417c39f158612b2415c03918290b9e173891b073e2382173c39d05cd207e130825b08f6000c3a8448d90fe12323e3c45b08b22f623e2c23b10291ed6386839d0e051db613d82228eaf116c2298b1104511d0e14c87428eab0dbc5c0472996222efa374c111017a2de2366c3390ed904be09784208d731b34130825b0d711826304823d0fdd1b36366825d0d6d042602481088dcf0cdc22f46bb920a15ea33fc29f05d918661cb839d1129181639488188bf30cdc53d45f7874a22f22facabf0c35143619580830a1a0d0a078c28901e117ce4d285f30f6a11ac01188310eb608dc2fc808b155222cc34083a504ca15e22f9c023106208c411a87cf10c21bba29bc55304a5092e12f826910ae0eb405c824b0af5086e12f821a88871094302437d84ba239a1bdc37b075a0ecc45c421580720382011c02311b1021e1348a5509c22aac1d48087132107461d68b90810f02dc5dc4023934a20c4011808b160900a60f189611855008e46c802300521f1c41540298052021c011837d106208540e8826908d62d844c48b3d0ab60ea42718ad1146602dc0c3838f06522f541e982310f8a248440c42158046021c014883106fa09a40f9846b03a208545b2437d804625aa043c0230052096c3e74029903e008e46c8879004600a40e888cb116620c42358b61131209a42ad88a7167a138c1d48ad1146602dc0c38beb071d00a601488d9004621e446588b316c211ac12e8487090a26244188269167a0ea43ad88a70886231a011c8d9010e008c0e8883108e221e40f98b6104d2156c27189910cfe22cc10a88c0810f008c014c87904be1a02011c8d9004607444188235046e00a45b0855b09c60df443885f315a2045c04388dc86fb2d842ad84e308e221e40f9826915a202dc10a85f5022e14da10acb3d16c2156c2828397175e0df41f18cc0805322c445f86ed0bee0e5c30c87b51981008e011883310f6230c134825d0eba21bc3ab857a804720c423882350902156c2ac856314aa14ac417821504ba008c3aa802880471aec37485bd0046045c0438b270dcd21be42b88c88eaf22d419688cd090e1214282851916022e941448877034d1d564188269042b1464243848510e221cc5808023065a0a244378875075a0852014c25d090e12143ab88ad0eaa2c040f18149161e00a23abc75710ae22ba3abc505174a) (q (ReplayFast.packedGroup 6 0x194c3728891800208c411a86d68dc32b1c37086d28f4f08d43d347518dca08c436b46538ca630ac00981e3052919763f48ba5100107de3f4880903ee1ec232bc7510cb916ae2d5826304c219022d5c72104ca195a2d4c5ab04c609842d445ab8b8609942d548798ea2191c130865c8ea309943a847af9032098c3d746538ca610dc00088df10df11ec66047af996a20623a8c2630e4d194e00089cd0ea21a0c144846116c2156c282847b09f61ebc3c1886f085e194a3a8c75111160f6c0008b610ab2237c23d8cc108f621e40ff8bee91170f6c093815b12d51d461ed899100a625ac00088df16c2156c271818708d611ec2bc81970f0611ec51987509107030c0a340f3832203ca0eac1ff03a921e63a880870f0521de1668b9903460c0c183803a90df1cbc007864a90a3249c48582a511651e5e44188971122227452888788327064c29b41d583aa2fba39ac42b085a1cd23a8c7970ea11a7634e889304962142429c18f01e521063c7839d0ee1209e361839d0d791c5648f871486a30dbc1a844a58c6e1bec01686c881d303a425246bf8d7e2c8435e479b8efa1e6c528875a8f5f238421787708f2f10bc44146f98df21c42384c8971106226c17e888a8dfb1bf45da87088f2b0afc0ee47838e8a10bc41e444788c212542bc8507088e11bc238834310810e9e43783a68ef710ac41e46f988561be23b1c6c7085e1be23b0c61b0f451d7e47888eb14a62392380c6b3074225ba379c97d084a25e2378c6b5074225c233dc64d07421e421b5c773104e1e5a109c2a506d5069e10981a68457240c49788d9045625c209fc13f1205186e21789028c3312042ad853107e2150459188ce833f0a940cf460f8902156c28285310a822c8c4a088f916a6249207dc40501f517ee18981a28b7b10b43a245af913610b43a8456d8b9e0e842d4456988c62ada184c30916862b4a2b3c3db026115965c6853b859a068a246c3a90862183a22fc30907de107222ec0a30f450b465dc82d0887f10b43c742f398760bca204ca6905e90dae1e883ff0a760faa1b0c361073a26fa1b0cc0d1255083e50d820f14390d7e14589788647153c37b87010a6a2dea181c04b087d0b663d780af01c90b3e00b817917410a2e21589028427084c1458922852b2eec572428b851a0a4447b4213851e0a444714211873a16ba107c2b314310586202816083f30a444f5416988c630fa0a7c96f075e25220a6c7a304ca1ad20a4c5771671051e3c1838e82870b3c2b6413f852a24ba086c28301c103b63b18795085e23d2010c0210ba102b64b58848814710b44bc408b8e7e293a033c7a312fa22844b8886d16ce24ba010c42d0c35000605180670042022c0a3810d0001022e0fc814c80430004010814902860a9c56e81ba8043000443b813f0042007c2068569011602b4026806d053e03b41558ba0823b275415989d88003047445e828b029e00040fc8b19042602340b48377041e0364643420f800210141088b19050a09d44c1811f02c2083a0b4c00103f2084c0468b19029e028c2028377004605a44a68c1d0ace0c0c4fa4169853e0ae20a7c14f0002028c0fc8b19027e0a7c16c840d13a605a2177c3ef174d07d612e877a829f16f400041238c3206ac34740a1875a1262000c0a30002019e0fa82de8003019c0508001077a21dc18482ed053e0aac0a7804d0075019e2b2813f08161d8443b80a1027e047c2058001024611a414f814301da19e44268a7505b22634142806704ce2c244c2871716c2156452a848c85b3273c1914123814221dc09f840b023e0004051829f14f6050c19c82d9131a1bc4426867914ea271c14280c50246248216ccadb139e0c8c17782d906d626120fbc4711769028600080a110ee0c2415583bd009a050c01d40a18116000409f8877023e05a420580a3066a07dc42980a1119a29ac4c18987041d0286429840b0142083c56d89770645083e4c685be83ef2e9c46686788003000408ec2df03ea028a048c46b11be19ec2bc4001827e0a2c0fc8001042210240a189cf0555000609f8565023a024422e820f0816047c4c681f707ba028c5338bf300860c8437789a506be117c205898d013a0c8405189a511aa0d84501899d135e276c5168001148907de19082a10de607dc378445d88162a04108845d08ae04ac4c6875f06420a8401186f303ef2354512411d827e022c0518a1300a6014408e8285119217ec0fb833514f627fc229835f028e2f72509c1f904220aac4ffc14708130a7420449f594ea0d924e9c9d306ee0ae24e9c33517d9273e029804d03d5269614d82b8933f0c241f78aec93230b440d1440988120c8433c80ec923f109438848d58e1a0c6437c46f18be61bc22fdc2df150209f22dec08d0ac90c4601a83248573289c52082b9133d03b62f988d8814703b404580a3027e0082119c2a906222bb20eac12703aa0cca0b4c5bd0de216f42fd85bd0465028e43b813f132208042058121023e267c50281690146247a468c8d111a92646076808b06e9245e2028ba081db04fc48b8021122e102c07649858242258248bc91710ed25ae598841e86f70dec52549178816245c1b8899f014616fc0b4811f140925861ef841e843b2584110821d13a525864e789fe842f078c62140ed81da085a050c0a1130925364908284922f102c3b08371081a) (ReplayFast.packedGroup 6 0xcfc3c645738ae61cac2318b610ae6156c43f86608d9f09a4246cab9091a2cf22b7c8590ade212a35bc42d07da1cba356c19704a500f638e8721052200f2343c73b0e821ac439c46858266254a337c42d0e5d0b4e169847b09f5199e24384850f922df43ef465b94ca02445b843ed859a2d2c5ff845907d9191632d82630cb6098432246498cce1922336c8450f61194e33783a10ca5192e32583950736191a325c78107421912169c78f0742192a125c663100220241258a6510ae0b4c3e04653872a19b2066c68d0cc620043f48809174a0eb41c180cd0791194640086510fd1021e3e08087195110ae1f0842a8ca30a445d7442b8ca210ac118883c898f131c5d1465188561942318c1f10d6d10ae2f98245026611ac215899885c305745df42df810601fe03f8b60848b002417082450ca60b7c342862b0daa098c318462b84762042122c2e10d0a194c16f82450c5608ec3ec462b8d9e098c31542458ca60b7c343823b0d5a1b4413981fb15e21fdc1d782450f9d1b46329868505be1682356c23b05be2022343c6530d0a0b8434382630c691a1e16f86d68d0b0b84004865305be1a0618f83a719811966386823b10110c7e18f823b0df1179e2f3823b04621b72329c2e10ea119263d2825f0c9d184e09c81688c2311b440a42e185c2000400486490c262042170c64905c2098c354868704c62d842b1852b0ac213d42ad84ef0a620aec34042e180021f645b0855b0c92000430882e08ca300043ec464991be002466080ed178a078c0c781b48c530004408461384c61ab2308c0010c210c7e18f88108c2311ec4a985a08bcf1e9c36745d38e46099432c45b980020b0a2cfcbe90b7208fc2e94515885a10ac28a873482e7121c0b945678e9e2242297ca9d06a914361cb861081eb097c07a4501903e11ea1fdc3a50a190fb61f689fc87ab014c4404381811e2c0a163c2c70fb10c7e21587d885cb098c12d862885c314c440c859f0f9d0b4e133843111fd0b1e40482fd0fd10aee2158a6f073e2ef418c828f0b3e0eb41d782e1058e0aea126c52f028d05ce2d58b7d0c7d0246218893a807b1c845428722802b0cdc01e400982e6002400a81e30bcd005616982e502e600540048003039202440fe8652812309345958a8300060242126c9cf0dd207f43d0824c85cb05cc17281e307a90b961fd82d382e6159c0f18100849b0f041698ad2833319441c08263156105ce00a800900020c7c0b98199036a222c0dd8187024e00ac42a8289100a102c0be8523153a2564044890f022e11ac06f8267090202dc406855b019213bc55c8b3d07520e3415f824d090a121c172850104b6166a126c46b0902158427a855b09c609343cb4199802a05cc004831f0c26076400181fd0c92007402581990ca7057441b464982ba05f2309c0090bcf102c01f41738ace06ec5dd81b5024e05ca2b3c009002a32e4000843711be01221d3c65504760e9a187c33506de11f4187431f863e159c43a88930815159e18f83fb802a000421b846116c2156c40f82e709f50c7e18f81b503762eec57283d588160fea18fc683002a00240008437197201220b9c17d0203102c40240498b42330201fc75707ed00f61ea8146802b005400483db0fc627340fe8b8b05121dd44d38991007a013402881e302e600fc65e804901230324086404988d612042b084f50ab6146404880490ebe10bc3cd878e807b00244d3801507b61f8c4e6803d10a60f6c4c8805312d601440268197019205743248612807b00241ed87e303fa2e2c4d3801513220134000803d1856012423584810ab2295418f8101050a099c16b848e80930afc576843100910c7e46f847b08d612042ad85190af20b5c3af8327085e1e3a024c2d714ad005600489a70092057400a82bd84fe088a024c18f0025005600080090eea27341ed87e303fa179c19b89a700921b9c23484810ab229542b084f50ab6138c5c5828908c21ba40ae814702fa02dc00a8567030e088c13382bd063e1e5a15ec4e30f520af427d824d10fa2b543de42bd8a9a1ff415e889080930cdc5c5804902e61db4441404982ba05f4441804912b200722f4c1270c29179e0cb8b288b7f1ea411d87628b772e1c2df40098012194c00086850dca075600981e310ba045c5678a9e8013194c00081d50b7617a400187330012179a2f4c65303aa000c00085bb0e6620d40048cc08b77194c0ea800108e212042ad84e30462000c2dd441b8da61b4435c8bb483ab1fb400086530836075439987830bcf1ec411e8cc10bd20cdc44b805d073e179a20dc0010fda1e0c41a846b08361ccc660441b8002194c3f68783106a1ec4240855b0ab2141452a8cc10836082413087368fdb194c3f1800103aa08c411b84710902156452a87c10e5e20242ef825d04d22a7404387ed1555225e0448a9b05b30b6445641d583fe0752449c29b0689222e0c681b504fe094a342c3dd0d091e6e217879a8fc70a6c4e6441b817e106c29782670fc62b9a0eac3db03aa222c5f7485587ba0fe20a1c6cd10aa050c3bb886b031606d23fec71f04ba1eda0fbc8af03ed1f563f087d50f960a343fe489196b21c9a3d4c72f085e1f6236fc6df0f5121fe43188068ea30004372c87f0ea1196e39282650cb5199e131825b0ccd18ee13182610c75194e000865311221b9411d87b08dcb))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6153801f00da0bd211fc11f131a18cc1d0870a835711ac1f0831f074e1a0430c81ab158208ec17241c9841e078c11a41978a0a118c43d8495032e07220ebc96903ae250a11ac15d027a05fa114c3b905ae27e210fc1fd0fcd08762dd823f047a1b5a10dc62d047617da108c71504762ea2107c3e10809033e2358481019e156a102c5f7047a230c10885b2832f081c0cb41f78a0a133c298846302b2307c102833d0aa10786485891b03af0ebc56a89ad0791072640387f30fca19841d78bd717bd06ae240855b0a622c8c45485410cc2097c40c8ac10f7d065e282853116460fac454844b04c608241a1869282e307f40ae8228823b048424f40f78bf6107204bcc730fc101d663986710fc101260008024806700e42be8802804b0b0c0128049022e01d40448a9f006602c400f81e3050a130409e81b480eb01d41638075046211ac4258989107901d60128049022e1b94028c03901c2078c29b8552804b0b0c024805103b203dc024805100ea045c28a8171012e0a140f081e90eee00945b08cc10ab60474163409780a2025c07b804904ce09d413b81ab017e07fc0cb843c8357014428a802516c233042ad855914aa047435385050faa215c333417180a2025c07b86ad00a2025c07b804904ce09dc0b880bf049905c623584810ab229542ad8515004a123c66087ef023b082431d40f780920144001809796c60b1c118821a80eb1b8435b82fd0bcd014616180750092022408b80df03ae014435683df08b6094413a8b3080a3075c03a8049153a11ac044811709021564287855b09c6130c2988c5b01620a9c01583e10be607240fb805101ee043c4e382b1050a0f7c0ed8a7102f605c404b83590345025e0448097153a14bc107811d158a087c0c3873303561a1a0fbc0df07c217ac406828906b20fa423f8a2083af01d40248089022e11ac0e4800303ae0a242f58aff0fa5075e240855b0a621aac1f8881904622da20e5c0530596072c0974075809201d408b82c2839b19c419340c187be030203ac07502470f8414f4075824601d41ef845b08621ab41338ab883970b2c18382ec8247012403a83e10246037c0e5828503ae0f7c0e641d787c2012409180df016e2d842ad85f30a0a146406489c705da0afc2b782310ca1072e07b84c104fa075c4b04123809201d41f0807907be072c1428123039b0fb40e641cb80ea0f7c464853b00f2048a0e4c66f046216f2091cb610ab6141431d865c80eb0b0c024807501ca00ac00183e1109208d44238123050a099c2808ab907c221241b08cc082472d842ad84c30006076c40f8cc1017a048a03ac2c300f20124001807503920a1413388c9157a0c9417a80dd16c22cf42ad83a9162e18ec2cd41c98092000c1f08849046a07dc05ec6cd171a179203ac3e10be60124001837100ea0a144648abd064a0bb4154891680eb0dc41f0809d00f201240018849046a058c0e4881f03ee111c0e580bd016a05ec0b889dd141a281403a89e4839702d40e585e514e205ec0b8821d186227bc52589f707861cf211ac6e10d6e11ac11a8bb483ef11ac240855b07c2212402480030c7607da11ac6b9046a1cca31dc50504621e3439b43e9816e0f841e783e9090a16bc56885bc8bd7037c40683528afb046408881e316de062c02a82cb053e1dba2a9c1e3050914de2608b6e88b7065c20f442b8596154a1dfc3bf159a2ba2060c2cd173229b405f80c117e90fb65928b98839b0b345cc83ed039a19fa1c3c3870f790fb616680bd07210e1e3dc809b0f75092e2f5855284371dec10d40cf88c60f8417380cf0e11086e23183e1106a1eb4067c25b09f5021e3de82bb0f6d01260008087049608c440c80491952086c1c3846b16c23304355855b0ac60a2428c852b0586202433188010abe033c3fb424b8092194c327821b810e0f842128819046221a2043c0010092021c10d823119522d84660855914aa092c23d421b810e08c4024842d0e5e092c2be855d16c1021e215804908c6086c3298086843710ac10d85370b79086e5b085630a56012442f85bd0dca21643398829160e078c4d6821a810f330404385370c910e1e1c380490d1a0fb4215800116c2156c2ac851914aa14dc31d82310cde330432288790b560cb432d845b116114de0c88b330a6e094c16582671222108231dc4630c750fb6024800116c20fb42ac8a550da608c4125462f81720e0a1f6cb610ab60124235819907da08c4317866f0af10fb60cc85bd0cd622a2024c0010dca0fb400083e1085601245a0866d046220645508ba908d6118c5b086ab0ab6156414482c30cc620244318a551626157c16980ab0fee078c54b8ad48cdb10ac0248b410cda121c36e46b78dbe08c456b43ed87da0e1e35b82310002206423583e1070e1fa235bc8610cdb0f8443480010c9f11ac336857887db10ac02480010c9e08c42fb86b702e70fb42358b610af205cc2ad464f885601241f6846310c218ee2de8087800211ac5b085790ab618ec43c864f16361c62024c3e100021b5411886cf17521ba40248487010d1ba600085f700911b3e21586d50462000436787c08dab000432486d50dbb0f84434846b110e15e236ac42b059a2a4c369c0010c921b4c3d886730c62212c0418b610ab6133c282820d07ce003a369c8611981021e2358b610af2021c2ac46d1972a) (ReplayFast.packedGroup 6 0x1af436082df0c4901ce017803d16b62d842b1852b0ab610b4212821b07c20544122833900e6181457583b715e901ce11d86bd0d8a1b0c0788158807b2d842ad8505085a086c01e823b0d7e1af4041862480e3013c00c8045043600bc0388b5b012d01c60278019008a086c017807108d6330431385ab04761c8c31c872712ba03545e34071809e0064022821b013a00bc2358b6119820c6c2ad85590c4e16ac13285d30cae14c42878b6d12ba0ebc5438327052e01cc03080eb096d0116017804f00e20112056c13900d5025e0cc8cc0810b18e41d08726809f013c0428b610ab600bc21684830cde1dc4602829102b1013e0178b47010a10b42418019013a013c5b0809703f61df420a8786812f2d842ad8519085a120c04b842d07c210fc2d7877d126a1e1a027c085005e0f8402780ed16822122027c02f010a0f845a380190166013c3b6827b024e20b405640b3866e220a04bc6470c7a16143218583021d02160228019005e2d84042868d198206642d588790c8a07ec5ad87f50a1902160678b610ac614ac2ac8a550ab6150c298855d005e02140fd819716462cbc09982450d2e33040b987ae810b2d842ad84e3099e130c2988199198217dc3418677010a1aa41d2876b02721e3406883eb01a61a541e786db0ae902163418b610ab229542ad853108d60e741d0868b0c8212b409c84310a820fac5d88694808b00bc5a38019008a0214654886e810b2d842ad8519010a09cc62380b7044e067c3258cc104c621e43228adf0c8502165b0855b0a620664454864b02722c8c35283a1072a1a82022cb610ab6150c0178019008a02145948187024209145a0881917c61a7a042c199198219545a4881915260afc2b94045866e2d842ad802f08c6067c1694019808a00bc00c8071885a19bc11d86c680d7118c6384019808a045c017808508d62d842ad85310a0a146404b80ef1982048c00c87250e42026c3934019805e2d842ad85310a0a11ac0778cc10246146426183e102a2045c065809d04ba0e1c1398b2916b6000c1428187032a1fbc1dc80b303b607ac035813516da06a4038898b003227ca091c23b04c2048c35e40ef8d1e01d4243853104762e543c686fd067e2c2a04bcb610ab60214022802f089a03bc66086b90476025c390812f96fa1532087cb610ac614ac2ac8a5508d62b541d784ad04d60c9c1e382ff18e903be2268b610ab614c42358085008a00bc077841b111e2f2444a40ef96c2156c298802f0476209c5ca878d067e1c0a042c0b1008b043c017846b008a1214241842d0cde1dc45b0855b02b20f9c1f181f6808b033c5b0855b0a3214142988117021e058c04e802f008a330404280b301de048c3f789310e49048e103820916fd03be3b3860b0e961da419880e783f6168a059c3b916c2156c28c850508d6045c04e821906360df412087ef09b2295c59e84e9038e09c407380eb01de07344f083870ff61f845c4850c810b33045b085590a1e156c23580cb005e08642268567012e1d2c58082970166090439184db12ba0ebc2548073010902ce12d820912ba1d3204bc8b91981011608b810f005e01143478371096a025c5b0855b0f1a01e40594045821e00bc420810f022e058c065809d04320dc4173812f0482048c26e84b90fd20e743e5804503f104be2438b610ab229542ad84c30a6211ac08b81390f1a2e542a083eb00f20cfc1e780e5005606b40d7818703b62cec4878909162a2462087c0cb013a00bc54e846b16c2156452a810f090610b421f8c050efa16242c383b115aa0ebc2568327150e071c2ce410f805e03245b0855b0a6211ac0448c5b153a0f842268aff1542043c1448359173e2b4c1e08053062604bc03687988193022408b80df02ba1db465e80c8835710b42ee419f8a621e3464a8b9482cb14c43c68b9500f20a245d68af682b314c428283410692112c5c940cf83fa0b82060c0c1000501b6240855b0a621aac5ca8818805f0004017806d03c60872036c02f043a01b40dd802f041e1f5a036c02f027a0872017c02f00da033c13f8ab4819f06d409381fd177d01b610f802f80da07241b8802f02b2045c06781e719650566036820f06e200bc4fb81c9043611ac240855b0ac2141429f815903ae08ec0b287cf033e1fda017c06d06e2072404e820f03360f84156829f1462289c0ef80cb035629c40d982af005d077e23584810ab6141410d81d710a208ec27940cf839201b41f0890f161e09cc18f80cf058d075e31a86d70e0e21cc38141ab87c211ac099890f04f20494090896b16de0844307406d968e072403680b1822e316c04482a7016101b603681c9048a11ac24085610ab214fc52a850f02b20f440d5823b0f9e1fdc5fe86b1103220045608b4883571c1c377870d054a2b542018267060105663e2871280db07241f0813308d601b40ef811f036206cc3b68b2918b6030c0d5827f0c2a2cdc0a3896b04221d2421a406d87c225640368b2d022e243c54f8273053a2034297406d839211ac09981ab0902156c2ac85630a6229542958159051201b4107813308d612042ad85310ab229542b1852b0356056414483e1047e09345918ac1042105660ac83f107a2120c0eb424d88d612042b1852b0ab229542ad853107c20ab4099823f164608445a483b905ae0ad44d08a5f02de1bba11fc23f03ad)) (q (ReplayFast.packedGroup 6 0x400c83e10016032c017847d0032324c3808c61016619ea065c3750701002e0ab80bd08fa032c19b8163025a17e421d8005080a285c0c289fb141e06f4291800b1369055e1ba843b000a05362028a4c825f00640844103800e00640978102828f10144e0410387c2000449987dd0d32035601980d48177040c05d40d5889a0a7c06a412f8032001c097813b88fa0cd40fe815d14f604b450f4135859a2d04549412f87c2043c083412392e20e544b1410f880a0dd40b883df08aa025c1dc873f149504264b8839f1205041e2028375064223a2081c3df0ac903f609c84c681f710b430940f184c61ad2077cb550f86098c33e40ed9142096c40e409981321cc412e87c28133098412d8752800f033c00c80070131039e09e8b0e81330f84202809880db0c84150837100d9037e35d84ac81ab2ddc0e58311151502664bd88d906e2252c15282ad1461022e19583af154502161d7841280db069c0698a22800f0f84017800680af06345944045880a2912003c007003202740b182190486136425d84db09ee01b40428057087600145a382db00f2058c1f08219080a01141bc8309146e0a1c51e82c902ba1db450585e502ae06fc50b4085800e01b400c805700f22d1c042804580020534022405780da001c0218019013a058c10c824309be127434483e108ba027400081630642034c20289af004e015c0cc899d04e602a44d4400787c2001c017c1e3080a08d2003c01907c2001c379809d02c6086412184db09ee01b400080df05b62dcc202843b000a0ab451b808b06f22bfc1438289082e1ebc380802e810f00641f080d4800f034400c83e101be2dcc04e81630432090c26f849d09b212ec0368001080a0ab401d83b90e7e270c04389f9000e26840bb811f0446047450a8a09161206fc5c78098800f001c02b8a1515b626ca01dc33715d60b340848a730075037e190801907c2034c06f80cf080a1cfc1dc8a4481bf0f8414e8afe81ab10ec1908405000a2924069c97111ba2362068c13d03fa206a045c3b90115032619b80bb87be025a059c3d30272120c19b8a8912260afc0f8818901762fea04bcaeb17322cec57a810901fa2f42022c3e10d46117403b8133008a1e8a043c13304160114398408587be21da03bc4630a9e14d4591806b102d009e017802708c6153c29a802f164601dc3b2828f0eb901fe144802f88c600bc55b879c80ef04e41f287db17061f4203ac337028d01b61f0808900da045c0f18b2d01be25544878273101a01ce14e835280db022404e816300320f8410c8c5b0486136c27b81d905b607f40368125024203243738b3b06f22bfc5e08005087610141ac8a37050e28f2036c3e102ba101415e817e808b0ee41f0873f080a0d5c4fc403d95d60b3407b402f88c606ac55b8816804f234c14788fc8043118c2644019800200bc013866f005e006401383e1047a0082013c027003200bc01e820510dd00f601e8809004e00f4022802f003201d40368b610ab614142b1852b198201cc12e8077188e02dc28c87e907062002039c72100e61c9203bc7b90f7601ce5d28071814a2c1a036c5d70bb201b45b0832d075a039a022c03d089a01145b0855b004e00bc038872116fa1c72038cb610ab6330412e812f0f7101b62e185d504ba3302022c03d101200f401383d8807b009c00c802f047a00f4022831b0b961734660820900fd0116347813908d62d842a0855b0ab21b8c29885190f1a29545ca83eb067e0f3c22585fd0cb617fa01ec027003200bc226803d0636171c660403d847a00bc01e85cb073a173a01ec23d027200f42ff8b610ab614c4368403d873a2d842ad85311646180a013c03d004e00640178045195201b403980710e4a18e423583ad02060c9a039c657198101c6013803d005e00640228ca910e23302036c5a91981011611e85a900da01143258cc080db1aa4306839b1981011618d8395074216c201ec027003200bc01e872f047a17342e78395075a330459e85c704ce011201ec02f007a013e13980458d5a000a01ec019004e00f45b085630a56156452a855b005e08640228cc106fa159c2ea87bb0b1616345328b0705fe0eb408380eb167a071c25340458032009c01e8809072a200201ecb610ab605940cf8609167a099c11340278032087400c802f007a009c65c819919822d24022856d047a0212022cb610ab6150c19b819f10322a2415f857103121f02013c03d066e0064017844d008a11f44af80bd0bf204b401385d1047a1cba013cb610ab60b6c19b819f1032150c0138337033e22e43e0858f0f9e06241e983790a62138c2a183eb11de079420c857102760a2415f82fb15fe13ac16280b701ba13e40ce824f00ee070a022c01916c2156c298833707c20d54144815d07e204cc07d403d803200f412281330bf211a4047874915fd00f600c802f089a2d842ad85610ac614c427784f50a5600f46608567008a171c38f871b0576300a022cb610ac614ac2b084f50ab613bc298826104ba021c2a6403d96c2156c2a1846b005e113419b8019009e067c01e804512be01b440c81890ae20b743ec404f809e08f4393839f0e3d013e2e7839f0b9101163de839f0f6d00f619b83e1053a0d5200cc0010032013c0228071085a00bc5b0855b0a3200f45ad8073012e1c9439086390e4e18bc38d40978476) (q (ReplayFast.packedGroup 6 0x2bb204dc7a304c2119c4b183ad092a13ec4bd85130af611cc63f86b1132e104c4be894b04ce10c4199847d03fa049c1124097800e25e2045c833001100660b1840b053220cc2ab811f003101ce24680971676099c2f4407185320d12035c14114b100ee218803387b62e62017c3af02aa022c29285810a22144c18e8317095a2b54282852908722f7c1e48083013d009e038816d02d6263a00cc43b000a282c4738167134629c421d8005142d001e0008006801b2a0c4ac400b83e211d41d080b90662073c49a84310a36148429e84e7079e2512003c019103a009c019810f000e00641f0800b16b62ca4139844d0772243c39f81b1005e101c4fc400b821e009c019803b022e001c00c83e10016121414586f30e2e25c449788a100722c9c09b81f101c201e410680b707be133428b84e10706093c36d89628017043c01380330076045c003801900d61f7449980e500722c9c09b807900160e7444c8b57001a134c1e9853500e625ba005c88d0016003426983d30a6a24b4039c3f105122dda035c10f004e00cc01d8019022e001c38b88a1026e096c53f806b17b604fa01dc117153e2cb40398057007501ce04483e100e500ee52e880c8067009c003801907c200cc01d828b0de61c5c4b886b5125e2fc4560813711422f9c26684d50a2e142c5ef894b0c5e258c19c8b0c807732e400c80330d32001c077871717e204dc03540338032009c087800700761bc4019403b87c2121414586f30e2e2b0409b8b49114207c435a897112c602e41d6803b099a083403c8b73081a0ee406389e68077235c2188a768067006401980f108c601ac0b48a7f00f2112c1448cb906a22bfc39f80c88067001c00c802f826e1c5a013c019103a009c087803b0066006408b80070a5a0f8422e802f013603d64b8839d125d0396387839d0e09026e1b3846300d6153c0b48a7f092a15ac03c84c5079e141c28f897112fa24bc09f80e5013600ac4b186db05f100be00c83e108ba1e443b9839d005d00ee013801901ea1a64003803a81eb2f0c657403b8a5a0f8422e8bf100d500be1b5875c804f006440e8cb9000e043c058802700320264003810f005e14b407a809907c211740a8840d007503d6489870101fa1ad2013c007021e02c400c8007004e043a064c8a1015b1ad407a8962807702b40d5807905122bfc1a883b90e7e27e2013c3e1080e0264017852d02a202641f0845d019201e401386a30d122dcc01d402781320f8422e81ab004e0a242af8b490451032603586a30d122d1c064402f8a5a0f8422e84630cf601ac53f807905120d4457f802e821f043c00c80a6821f001c00c871682072e5c30f8289057e12ba06ac26317c1029e40e82390c45024e1ec8808811f118c191407785e60c82038c9f102de262a003c00100322074003807100ee006412d808f04e62282047c20904b6081c0f18019050a22846238005087603c406c8223023e26e203bc00100322074003825b00e22b0400c88a080e3001c0008019103a00ce00c8c4e805f1e2432687530dfe1dfa005c7eb17ce2232003c02f0016001c00c83e1000a10ec1bb814c805f002c003801907c201dc017803300020352017c00b000e00641f0802f00670ddc0d382a101a60c84511402f80ee00bc0058019000e000423183e1006611742b5852b011e024c303891500e22472049caa51039023e00583e1000e017c000809280ef002c003801900ed021e0698321137901de000807d012a0f8402fc377028d002e017801900be002c5948187000a0d744be400b80be00bc00380190016021c00083e10de6118c2b5852b014e023c396828900ed023e4b786211802023a053c3e1000a101421d84630de613ec2bd833508fa2a24096836d057e0adc50783a90cbe27a42488247113d021e003801907c21bcc23180050ad613ec295857b010e0cdc54482bf0cbe25bc310814f011f2acc3594077811e2eaa005c01907c2017c379802f000e118c10c849509f614cc2bd80770016021c23e8335014e1e2c55a40a787c2101421d8005151e27a400e80a703c6060c5b740a7800a10ec0008163025a29ec3488a0f13f6091c25e854509e2227a043c005029101de043805f805e001c00c805f00ee029a052c73f07720292059cb6b12e10296202807f86ea292a03bc135014a099c13f80d10002118c1f0845d00fe13ec2bd80b31756101403c807702660614291840881671cfc059407f87c2117403f40bb857e2882059c577091d029e02f802f0032029c1f08405027a085a053c28b0002009a052c15d0445017e003801907c2017c09d810e80bf0064003802f017602cc2318019051613ec2bd8267000e00040b183e104320c8406984050d22009c0cd81e3050228444f681c100be132c26e8243014a029c03b899d02662222073c3b90e7e0c840698375147d02ee09d80bb07c2043a05dc28b00020f84202802703c60a1408c801d027a0612059c33701760a2c00083e1020e009c09e8142805f001c00c8103005e1f7434c80b3017b078c07340b38d3224cc3ee8001016611f419c8b8d017a1b340ab8279025e01520abc28508760464096815f00a904be08c8035100502ce34c8933089a120c00080b30ffe1dcc3f58929121a15dc09c8213116902ce1ce880b12de22643c8893903e215dc224402f8032048c081812f000e) (ReplayFast.packedGroup 6 0xebc6118bf902aa09b41378a8705fe0412060c057163e051413f84c1036902ee04880c08163206405980ad0fd21f0400387b1016202443978b67101102c63e080070f6207cc40c80ad0bee16845b08cc104d2156c2088ab8802b0cb400a40ad816602c405682450176052c05ec0070dc902ee05680b10fb211ec3d48809073e18442bc40ad804a20440588007015a1b940ea81d8816302c4059c025102102c614c8809017a02cc4e88801016202ea05ec05f015902ce40c8663016602ee3fb8755015902ce404846108de12042ad8863163a1cba058c46f030230f418a82bf151902b600382c2814f0cb416a40a5940e08844ef403f885206240f9803e8137280c52483fd1459024e003884301ea00041188092812f001c4364025800e009204acbf110390246402882b0815021e2cf871680fb11dc13481d080f70eb46058091082501d60c38795071101ce003880e80d721b4012886480cb0de41dc4061802630540f1814b03aa0a52028c11700a1017e41981170112316c01a814117c9016602c80010f9d016646c80071335013e19883b30935011e1ed8601032227340798b3b00c900fe13482488033078c0a5801880530ae41de884c804f04840ee40158ab6156428c8a550cb5001e000800680170f7457c4007802a002c0808015000e016404b4015819e005200ccb0f0011005600580270296006400a894b1216250c3fb8009155e02f42ad869b0a0a013c007401580320dc4005802702960054004832101a625ec46c82a5055a28aa00ac0190016011c00c8015013a002c01380290aee12042b1852b0ab229542ad8505007e013e1448344805324bc40e85a50b4e25c44bd802911b1011e05e8696807f2a140f181e08033002c013814b106600244a5814b10660024068897112f623644be83af003100a61ce802e804f002c0688007159224f44658973003225d200ac00b002a052c0ae8028802b001c00a85f5020d005600581e3104a002c00a802706e6025401f814b001201f4043403f800e23b401f835f12ce24fc35788130c3a0ebc06a403f800e17d2013c0150016009c09e8244804f032c0734015802a002c013803d8296004c0938028804f025400385b500bd005603580070bea032c052400d82f20fe2005c00b007e00f40068007004e011a006c00b007e00f4375800d073e0e54005803f007a08740038047081601d43a180151149003601f800b007a08740068007008e102c030837100e633042a6804f0c7d01ce41885bf0eb20b2c16683c106f5018601f840b001600f400380470e8616fc0048cc10a9a048459440478f9a1bb201fc03f0016231a01fc0cf007e00f4005846b0eb6018402382610f9d01861ca839d073e01844558071114501861d78a5711a2230403988a6808f22ec1d78823167a295c1938a87085e071c075806105ee165c2cc8046807f001c00588ca807b2364005c00b007a196401e800b000e2594067896908da24dc55785610ab214fc2878bfd0d6225b44a88073013500f6003800b00f6016401e8027881611f43e3803f004e0fd2050c3db12d50206219881880f7033c01e406b86ea01aa03ac39d0f6a08ec3f440598c561c4201ec00b00f60874205803d00b201d400ac00d002901d604083db0eb20b345ba40158e8601d4004812116520054061899305b1016623584810ac614ac2ac850f07720b5c5de8a4b00b21d0c1b8407b801600f423584810ac601ec0508371014e0204119807300120c8416783f3148228c418c82a511c9020623584810ac6029c2808080814f250c0aa8926810311ac2408563010233045da836112161394495408181022a440aa877c80e70f6c03940a180e2026e0a0800880f7002c01e846b0902158c29585590a1e156c28283b905ae2ef402c8071096a0dc41e3807b055a28ba040c429125605544a3407b90a20acc251405991f6239435888ea807b11ac24085630a5615642878a550ac214fc0038973127a2b245fe8aad0d620a945de89cb12ea099c4ab88f502a62cdc039400b801625c201dc3d715c5002e005881c803311d463f857f17f9002e233800b00b2001c4bc80a70f46098400c803b168e00f200cc00712f20e740848019125d00ee4a587a304c2001c4bc846700760064040402783fa0fcc394400b800e048c02c816312f2207405387a312c6119c1d68261001a002c497838b1206026c5ad88a1014201ec64483db077e04540fe81d303d6007c5df811f004d028649786b517e218bc54c8ba4813701640b18123014e2074005892f0472169c2d2894b005e25ea005c00d103a258c1d68467061e252c19880b10d6a031462388a100163224056405980b21c5c003839d12f20424038892e80b3207438b80590142025c04d84670f46098401ec7a308fa25ec01e8c8912fa3184059403d867211f41ed803d0ec202ec115409b812e00ee23387a31296026c497826102aa16042b584ad00763222050c0970dea0282059c00507ae2d3c45040a1812e01c404dc4670f46252c130808181a61d843f8405980b2207203dc32d1075016638b807b04320274121809709ba119c3d182610b4a169c4b1897b08e6016430d8071125e00bc067894a80b30eb402c80b30826074418e80e880f7025c3d1809b12c60eb4311861b191225ec2398071125e01ec04080a1013f140c15f8a5515fa)))) (q (q (ReplayFast.packedGroup 6 0x129204cc009013101b6004806c82a700245f840d38012034a0a8c0090ec1053e004835e829b002422e40678012019a051c00901450016004800482930024655414780121bca0a1c009129504fe00489388277002441f41378012240a09ac00911e504be0048636825b002435a412b80121f0a091c0090f65047e004897082330024450411580121d1a088c0090df5043e004873082130024364410780121b62082c0090ce9040e004892e8203002442d40fd8012322207dc00912f903ae004886c818f00243d140ad866e0312045c2a714e21282014c02900b101ce1d48bd301890026003800880bf2bfc062405d871a031202bcbb90189012e1468058809323fc0c88421166610aa017c04b0325006605b8187021a2dba00bc01700b1005640486650f8624d43fc401187ba03aa004c0f30002012402c8015005e00240498057006602f41188cc1079611ac42580190902208443387ab0ab6158455c83d70106141429f840107fe0d241a182a305260cbc008400980020054004805799762062004c001001208c40194009802a002402480f308d6022c000802f079615e4063885f00be20e2017c501003200cc13187aa801300540798001009200240a5802f000611ec000804901e60054004802f0296000c3348437198100be00080f3002a012401780090296015c21b80c300e6330433481d900ba02b42f64073818611c411885790bbe0764334405781861ccc0cc823103b2177a017c015009203cc004814b086e0004049850119810056000804907b603cc0618059018e00cc118846b0902156c0398b5d0e8a098400a807103b21e0c3348c9c802b1574118885f08c2024c425802f00ae0054427883d01eb1594062407388d612042ac8a550ab61414019823110be0a2407a8093109601cc1e2800f0682031410486730652330400c8afb0f0503d60198231018e022c14c81d90e8a20f4334847b01e901ce2578baf057e140c5768a550d9501ae000807280930124000823100d501260248628818b258c0628001100103d62178cc0804b009422040f3817a0332078c29100b1029e1d680a681a30c8423380d1130103be19584aa81a3034440440eb8e8630dc57940e983fe0962071c14102b605f2070c17b05090036006855680df030c04b401180de004206ec31316a1036e48087650312221206cc30308760c1c17481a280eb0e6c2708517017201d42ba40d1917e0162065c0010065032613481f308c611dc19583af15aa032c0e240bd800202f2017c0071096219c2c9802e817b058c05e8163018100be037802e818b001c5e5408b8296022a04bc09701a2188a060c03301920332058c4650a95029e05381030a4e2b82043c7db0cca00b4398407788521422023c14b008d01be00385a700021644118859480c70c340c8824a80470aac1b2401d818a00740718039153a001c0118001153a00f605880c10c45008e0308086803b01bc0038a9d018a007401e806307be117c03b8023080a2e9c04380e9064203bc5b74077800e00f40378b81028a01844d3406f866a0314003803d069a01dc088821500dd01de06280770ef22e3401c886b01cd01de19a8007007a0d3406c8a6b116e01da06cc335018a001c01e8539069a29e453980778c3e01be14e880503aa102a031c0c501c900f603b834b018a023401e821500de018a046c3df03220c341258256807b00f40698321069610ec0758005149100f60468a9d000e012401e407786962a7419a80eb00ee114c06c4077800e0d2c03b80230696031429c806306422a7419a801d01d619e41b180d994f604ac61c808680ef03ac1fa4063807201dc5cb401d80d2007403180e0818b036c06c80dd153a001c07480c5050903ae661840481b70cd41a98a9d000e03ac078829d01b6052c04340db837606d406d8ace81e32a7407440ef800e062c0b040eb80722c9c14180e681d3078c04340e7894206ea072c1ff14f90356379885b01223222059c2630e5902761e880fa80af098404e403d80ae00f42fa40ad816600040688b63015a001c02b803d0b8902b627180d516be02b206ac00708c2218c0cd840f01a216b400185e281a308c400085de819b000406640cf8732033a019c0331039033e2138368819b02f438b40cb92b615ec1f18904814f141428c80a68193001c116886c818f001c2dc40878002015e0438056813b10bc24a4087813a000404340c5898206da061c09d0183025c11782370002207202ec0070c2e017400085da8177069410640b3800202c6003804908a1025e0008007012e0b0c3d94097815a08f404b40ad800e17ba043c0070b3e1e4c003808680af001c2cf85e1070a17c2019c0570e5e02c43e080ad0fd200cc40083970166118400387b104d207cc59f881910120f6c23580ba8163001c3d88471015a202405980b110320f6c01988010fd202ee00a8480816311842078809000e1ec423884810ab6015c397800310c6198a02bc0ad000e1ec423884810ac614ac2ad85190a0a1b9401980b300320332019c0b30066002400381410dc900ce05680931012015c059803308620f6c3f489d10512037c2b287f680af206405982db015a1fa4230858f0b2202c405d86630bee20245b0855b0ab2218c52a872f00ae1ec406187f701822c5c1d48aab04ce2c7a061cb610ac614ac2ac8a5515aa) (ReplayFast.packedGroup 6 0x253c2b5850b185200ca009c0fb020604dc1d18465001602f400080cd002e01ec00940178066040c232800b026e0e8c2a78547092a055c06383d700ee061c0c4811900362ca40a180ef01d500560b1816702ca116407b400f816e0ea4062400b80160544080814f05362d72006c083025d002e005806b084a03ec081814d01e20004019800d023200ac003812d01d607bc5ce868501810036005806b084a03ec0a6811f000200cc08180f109061214007812d014e00e40b182f1062a00d408f826908ee003403988da801f07c40078b9d0a06001c060813309c203ac0f18907146500360b18143023e032408c804916962ffc22c80dd00b9002e00a812d020600342418485000200cc04a800b0036031c07e811903e200bc19680b900ea12c426680bb01ad002e005800701d60054000809508760014060814b0026078c01b812702fa005c4dd8221136d005e21d80310149005600b800d0206035408f8015075a013460582bf004e27341448baf0a06295401e404d8a3e160401ec4fd006b001c075401780220462006c00d0286005c08c80d5025a040c07d8429018e001c0758aef006607bc1fd81331115005e00680fb0852031c0a188c501aa047c081809517be140c0038a550a3a03aa006c1430206047c006816315da10c400b828901bd005e0b183db17ee108a006c00d02060f6c24180350512042a006c11f02860eac081848306e200d4144800d0466055c00b8059138e05bc5174035823e050c1d5804e805f057c0b6400b87b6002c0a2818f005d00a619080d300b226aa011c12d01d604dc081809504c607bc62580b08037004400d401d865a00d4530401b8196001c07581ef025a031c001810302a6080423d846702b6006c24a84d1041a016c00e80fb0ad612cc0ab803b017e068424b401d88ce1254268820d0266057200dc00701d611dc08f80c70006040c065815302b6028c07e801b065a0eb424c809f0685006e0a68151002b0f6c07a400380de008c001813d0046006c0008003081a00cc1b7801d00d60494090808b00520a2401e80fb083e036400a403d82b602cc09640238036008c000803d0abe0a2454e815b00d6000c02680fb0e5a222c2d0404d831e0f7c017c1b905d6108a001c01b000200f454e815b0abe0a240358003029a009453f402380de157c0008a9d009a00bc011404d8036053a017c03304c604b2011ca9d02b60a2400d806b0ad2055a00fc1090209006e00d836f00dd006e57b806f0036051400d855f07e62a743aa814100860dbc08a89b0803720cc061809706de0cd400d84571689006e061809706de034c19085b700da006c05a81130236007c0118055005e2edc27683cd134e1e7c071402386260c2c57680051485007e1b7833506ca22dc1f7899f00ba0d6c0028a3b13c60dfc523401b8186025c1b785b701a60c842af8289000201b40ad800700d22eec00d804d003e018423d8151010e008c1b28129133e04c403dc1870075008e189816106162bb42b580fb09fe033c09b401b97760dbc069855f0512000401180bd00362b740dd810680370dbc2db801b16860fdc070817501fe2cd4098406d953a01ba01fc0fb0246043c0958081007d016e001806b004a00cc62480ea80070264001847a809f055c23c8059147100ee0ab803b01f5004600880908077001401d40118006004401580e4806b15ac28f807a800701b4046809d01960984027814900d610b402d80b70b82040c032802b0006039c202807f18b6047435680350855039e046809d0196013c0a4806b00ca04e420289f881cb030c072406d800e03ac065804f005608bc03680e583b2025a027c001007a2a74049809d0196098402740bf886611cc01d8c531699027601580c680f70f3c222807a8123016c08f802b0006001c05b80cb00021e1404683ad020603ac086838308ee0f3c28f8581091610c422d408d817e016a031c0c7006609845a6405b805603a4001404f80d602740ab402b81ca016c04680fb00c604d402d811f0056311c075402b826e0b041d6802b00d60f4c2318477009e113c0f68b7104aa147c133858110ad018e048805b823e00ac0358463000e0004019805b01f60f4c0318039031a094c13f80e6821b0eb4075810308ee07bc1968a9514b5018e07d8395075a03ac23b81ef009f04dc160849b009e0cb40a1801d0205016e1d680b700c62ffc47f82bf0862016c28f8581091611cc0ab406387be018a053c395014d024601c810d104900ae072815701221804002843b00560c84069813a8057180400280fb07ae024409a80d5002630540c3802b01a610642a4813709fe0b8a09dc40b1491039605f80e4825f0cac1a34115817a0552088cb85083d042608a802d0275002610180090c62124c1988159027d041e0888109020e26540974171815a0d3a0b7c305077504d61ca8399026905b60b1816b82ca2edc02e4169815a01720b3c16302cd01661528058818b0e3c0624167872203120b2c3930189058e16680c482c30ed406240bf817e03120afc3390189013e23a804e801b0f6c006403f84ba00fa06fc39d01bd021e233808712fd05764e682890ded056e09683a1023d005617780588013002400a415980121a7206dc00901b5021e00480868183002406040ed801203b206ac00901a90256004809482af00244bd41558012)) (q (ReplayFast.packedGroup 5 0x56c07d80f3000201ac4768147002a078c221800d0a9d00560ad847b004a0d9a004c0f302ae003c07d83d70002002c00184730876001400a801700d623b40a38405000e11fc0048051011200fc4e28631041600844fd832914f50026002800b0006055c07d83d702b616842b585550cbe147c15f8009015a05aa00bc07100150056005800f000a10ec07980010006040400a80d1000e018404c81d902b600ec06d8143105e047a00ac00f000a10ec009c32101a61014524400f81e6002c009807100060ab420281570016000c00a814900ca003a00ac00b02c600541ef80f6801f003c51a401582c605a2009c0070016000c156801301e6055c00a81e303d20764020801b0052031c09b802d02590056005800301a60c8407982ad0026055c00a8053002e045c00c840500c2010c0508127003601640148a01003e08844eb401b8016000c0a1401981a60c840ab800b0006006200bc0d30642002c00182ad02ae0a1400b8019801e28b200bc8c900a6101405084c101d1005606983210016000c1568157002a005c14284bf16a2258409384c10136015c2028bcf15d9005e079800b00060ab4009811b022602ac05780f900aa005c02f80e305390056079800b00060ab400980150236044c07c8055002e02b40b8834d053a02a4071401781a60c840058003179e05241ea8044802b034c190800b00060ab40ab828516a2005419d8a2d00b204fa00ac4bf001610140888aed09820b42009c1570016000c1ba832101a628ac007c0590285002e0058001001b00cc076826304c20274096400b801a004408f809302061194005856b0a16003c0a18bdf00f22a9c04a400f801a006c00380eb0126040c232800b0912135c008888b02660004019809518910036065811902060034096811f08ca024c00585550a2e18bc2b5850b09f615ec24484e702a62f7c003814301d6057c007400d8232024c006810308ca002c24484e7002600e400380eb1466006456840138232004c00380668027031c08184650016024c08f800d006a01f40fa80b700290036079800d0026040c09b83a308ca002c08f801d000e011c0758017023207140a1401d8016040c09b83a308ca15ac285806b16a6050c0038017801600040818137074600cc009800d023e066c23284fb0af6122427380eb03de11dc00e815f001e046404e888b0266008a007cad1001e13f2006c103001604dc1d18001009600340358025011d0036081813707461194005856b0a16004c00080330096003408c800701d611dc24484e704d228cc4e48062801b004400d812d001a050a009c001026e040c009806b001611941d1854f0a6a) (q (ReplayFast.packedGroup 1 0x140068013001e00340808009000a10ec005800302ae11cc008815b01e60004068800700c211ec0a18085023d003600580f300e2002400780050022) (ReplayFast.packedGroup 0 0x37800f0876))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19747 : (runProg 6 (evenMask 217) (s19747,get4 s19747 0) p19747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h56 h63 h64 h66 h69 h75 h81 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19747 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5394 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1288,Z7613,Z1288,Z1288⟩,(R Z2635 u52 52),Z4862⟩,⟨⟨Z456,Z5538,Z456,Z456⟩,(R u128 (R u96 Z1642 96) 128),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨⟨Z758,(R Z5748 u124 124),Z758,Z758⟩,(R u71 Z2007 71),Z3689,Z5151⟩,⟨⟨(R Z1020 u92 92),Z6685,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2313,Z3885,(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z5420,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u28 Z1349 28),(R Z7801 u52 52),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2769 u118 118) u125 125),(R Z4899 u124 124)⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5584 u56 56) u120 120) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R Z1764 u66 66) u100 100),Z3375,(R Z5031 u115 115)⟩,⟨⟨(R u81 (R u65 Z843 65) 81),(R (R Z5776 u56 56) u120 120),(R u81 (R u65 Z843 65) 81),(R u81 (R u65 Z843 65) 81)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3741,Z5198⟩,⟨⟨Z1082,(R Z6881 u52 52),Z1082,Z1082⟩,(R u62 Z2364 62),(R (R Z4665 u112 112) u124 124),(R Z5308 u124 124)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5464,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z7844 u44 44) u52 52),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,(R u57 Z2935 57),Z4927⟩,⟨⟨Z641,(R (R (R Z5684 u56 56) u100 100) u120 120),Z641,Z641⟩,Z1879,Z3505,Z5065⟩,⟨⟨(R u81 Z894 81),(R Z5807 u115 115),(R u81 Z894 81),(R u81 Z894 81)⟩,(R Z2157 u44 44),Z3801,(R Z5217 u115 115)⟩,⟨⟨(R u7 Z1139 7),(R (R Z7168 u44 44) u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2452 u112 112) u127 127),(R Z4766 u124 124),(R (R Z5337 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5492 u112 112) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u62 Z1518 62),(R u62 (R u57 Z2966 57) 62),(R Z4947 u115 115)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5714 u56 56) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1945,Z3589,(R Z5095 u112 112)⟩,⟨⟨(R (R Z968 u67 67) u115 115),(R Z5833 u124 124),(R (R Z968 u67 67) u115 115),(R (R Z968 u67 67) u115 115)⟩,Z2221,Z3862,(R Z5261 u112 112)⟩,⟨⟨(R u96 Z1213 96),Z7304,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2560,(R Z4797 u124 124),(R Z5375 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z5400 u56 56) u112 112) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z1300 28),(R Z7630 u52 52),(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R (R Z2716 u100 100) u115 115) u124 124),Z4868⟩,⟨⟨Z479,(R Z5544 u112 112),Z479,Z479⟩,Z1712,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z5010 u124 124)⟩,⟨⟨(R Z779 u32 32),Z5757,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u71 Z2016 71),Z3712,(R Z5165 u112 112)⟩,⟨⟨Z1032,(R Z6791 u52 52),Z1032,Z1032⟩,(R Z2320 u61 61),(R (R Z4243 u56 56) u120 120),(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5428 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z7815 u52 52),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R u62 Z2781 62),Z4907⟩,⟨⟨Z583,(R (R Z5661 u100 100) u124 124),Z583,Z583⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),Z3413,(R (R (R Z5039 u56 56) u112 112) u120 120)⟩,⟨⟨(R u81 (R u65 Z851 65) 81),(R (R Z5781 u115 115) u124 124),(R u81 (R u65 Z851 65) 81),(R u81 (R u65 Z851 65) 81)⟩,Z2083,Z3760,Z5202⟩,⟨⟨Z1099,(R Z6906 u75 75),Z1099,Z1099⟩,Z2401,Z4734,Z5317⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5469,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1469 u61 61),(R Z7848 u52 52),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u57 Z2941 57),Z4933⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R (R Z5691 u100 100) u112 112) u124 124),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1899,Z3546,(R Z5071 u124 124)⟩,⟨⟨Z901,(R Z5812 u124 124),Z901,Z901⟩,(R Z2162 u44 44),Z3808,(R Z5223 u100 100)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7200 u52 52) u75 75),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2477 u44 44) u64 64),Z4773,(R Z5355 u100 100)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z5503 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u63 Z1566 63),Z3018,Z4955⟩,⟨⟨(R u7 Z713 7),Z5728,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1951,Z3606,(R Z5128 u100 100)⟩,⟨⟨(R u28 Z978 28),(R (R (R (R Z5844 u56 56) u112 112) u115 115) u120 120),(R u28 Z978 28),(R u28 Z978 28)⟩,(R Z2239 u75 75),Z3873,Z5269⟩,⟨⟨(R u96 Z1225 96),(R Z7397 u52 52),(R u96 Z1225 96),(R u96 Z1225 96)⟩,(R Z2581 u52 52),(R Z4806 u112 112),(R (R Z5379 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5405 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z7725 u52 52),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2723,(R (R Z4880 u56 56) u120 120)⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z5556 u56 56) u120 120),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1726,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5015⟩,⟨⟨(R u96 Z787 96),Z5764,(R u96 Z787 96),(R u96 Z787 96)⟩,(R u71 Z2022 71),Z3718,(R (R Z5180 u56 56) u120 120)⟩,⟨⟨Z1058,(R Z6837 u52 52),Z1058,Z1058⟩,(R (R Z2345 u110 110) u125 125),(R (R Z4303 u56 56) u120 120),(R (R Z5296 u112 112) u124 124)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5451 u56 56) u100 100) u120 120),Z269,Z269⟩,⟨(R u28 Z1398 28),(R (R Z7828 u44 44) u52 52),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2825,Z4915⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R Z5666 u100 100),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3451,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨(R u81 Z859 81),Z5790,(R u81 Z859 81),(R u81 Z859 81)⟩,(R u57 Z2095 57),Z3776,(R Z5206 u124 124)⟩,⟨⟨Z1103,(R (R Z7032 u44 44) u52 52),Z1103,Z1103⟩,(R u63 Z2409 63),Z4743,(R (R Z5324 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5479 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1487,(R (R u57 Z2948 57) u61 61),Z4938⟩,⟨⟨Z657,(R (R (R (R Z5699 u56 56) u100 100) u115 115) u120 120),Z657,Z657⟩,(R (R Z1919 u69 69) u97 97),Z3566,Z5078⟩,⟨⟨(R Z916 u66 66),(R (R (R Z5820 u56 56) u112 112) u120 120),(R Z916 u66 66),(R Z916 u66 66)⟩,(R Z2186 u122 122),Z3835,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u71 Z1171 71),(R Z7227 u75 75),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2509 57),(R (R Z4781 u56 56) u120 120),(R (R Z5361 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5522 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1574 u32 32),(R u57 Z3022 57),Z4962⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1974 u110 110) u118 118),Z3642,(R (R Z5136 u100 100) u124 124)⟩,⟨⟨Z1002,(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),Z1002,Z1002⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3877,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u57 Z1242 57),Z7519,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2586 u52 52),(R Z4811 u124 124),Z5384⟩⟩⟩,⟨⟨⟨⟨Z163,(R (R Z5412 u56 56) u120 120),Z163,Z163⟩,⟨Z1341,(R Z7774 u52 52),Z1341,Z1341⟩,(R Z2741 u61 61),Z4890⟩,⟨⟨Z515,(R (R Z5570 u112 112) u124 124),Z515,Z515⟩,Z1755,Z3351,(R Z5019 u124 124)⟩,⟨⟨(R u96 Z798 96),(R Z5770 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,Z2041,Z3735,Z5193⟩,⟨⟨(R Z1073 u69 69),(R Z6867 u52 52),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u62 Z2356 62),(R (R (R Z4503 u56 56) u100 100) u120 120),(R Z5303 u115 115)⟩⟩,⟨⟨⟨Z293,(R Z5457 u112 112),Z293,Z293⟩,⟨(R u28 Z1408 28),Z7834,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u63 Z2843 63),Z4921⟩,⟨⟨Z609,(R (R Z5673 u100 100) u112 112),Z609,Z609⟩,Z1831,Z3471,Z5059⟩,⟨⟨Z882,(R (R Z5800 u112 112) u124 124),Z882,Z882⟩,(R u121 Z2121 121),Z3783,Z5213⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7094,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2448 u112 112) u127 127),Z4752,Z5330⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5485 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2961 121),Z4943⟩,⟨⟨Z679,(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),Z679,Z679⟩,(R (R Z1923 u69 69) u97 97),Z3581,(R Z5086 u124 124)⟩,⟨⟨Z942,(R Z5828 u115 115),Z942,Z942⟩,Z2207,Z3858,(R Z5254 u100 100)⟩,⟨⟨Z1177,(R (R Z7276 u52 52) u75 75),Z1177,Z1177⟩,(R u57 Z2524 57),Z4791,(R (R Z5370 u56 56) u120 120)⟩⟩,⟨⟨⟨Z440,(R (R (R Z5529 u56 56) u100 100) u120 120),Z440,Z440⟩,(R u96 Z1584 96),(R u57 Z3032 57),(R Z4972 u112 112)⟩,⟨⟨(R u71 Z740 71),(R Z5743 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1990 7),Z3665,(R (R Z5145 u56 56) u120 120)⟩,⟨⟨Z1012,(R (R (R Z5860 u56 56) u120 120) u124 124),Z1012,Z1012⟩,Z2295,Z3881,Z5279⟩,⟨⟨(R u121 (R u81 Z1270 81) 121),(R Z7564 u52 52),(R u121 (R u81 Z1270 81) 121),(R u121 (R u81 Z1270 81) 121)⟩,(R (R Z2611 u118 118) u122 122),(R (R (R Z4846 u56 56) u100 100) u120 120),(R Z5388 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z5395 u124 124),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u28 Z1289 28),(R Z7625 u52 52),(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R Z2637 u52 52),(R Z4863 u115 115)⟩,⟨⟨Z459,(R (R Z5539 u56 56) u120 120),Z459,Z459⟩,(R u128 (R u96 Z1652 96) 128),(R u62 Z3191 62),Z5002⟩,⟨⟨Z771,(R (R (R Z5750 u56 56) u120 120) u124 124),Z771,Z771⟩,(R u71 Z2010 71),Z3707,(R (R Z5154 u56 56) u120 120)⟩,⟨⟨(R Z1021 u92 92),(R (R Z6760 u44 44) u75 75),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z2316 u61 61),Z4053,(R Z5287 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5421,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z7808 u44 44),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4901 u56 56) u120 120) u124 124)⟩,⟨⟨(R u28 Z554 28),(R Z5654 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,Z1768,Z3382,(R Z5034 u124 124)⟩,⟨⟨(R u81 (R u65 Z845 65) 81),(R Z5777 u124 124),(R u81 (R u65 Z845 65) 81),(R u81 (R u65 Z845 65) 81)⟩,(R (R Z2078 u100 100) u112 112),Z3756,Z5199⟩,⟨⟨Z1088,(R Z6883 u52 52),Z1088,Z1088⟩,(R u62 Z2365 62),(R (R Z4667 u112 112) u124 124),(R (R (R Z5310 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5465,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z7845 u44 44),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R u57 Z2936 57),Z4928⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z5685 u100 100) u124 124),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1885,Z3528,(R Z5066 u112 112)⟩,⟨⟨(R u81 Z895 81),(R (R (R Z5808 u56 56) u115 115) u120 120),(R u81 Z895 81),(R u81 Z895 81)⟩,(R Z2159 u44 44),Z3803,Z5218⟩,⟨⟨(R u7 Z1141 7),(R Z7170 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2458,Z4768,(R Z5338 u124 124)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5495,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u62 Z1519 62),(R u62 (R u57 Z2970 57) 62),(R (R Z4949 u56 56) u120 120)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5715 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1948,Z3591,Z5098⟩,⟨⟨Z970,(R (R (R Z5835 u56 56) u120 120) u124 124),Z970,Z970⟩,Z2223,Z3863,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u96 Z1219 96),Z7391,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2566,Z4799,Z5376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5401 u112 112) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1302 28),(R Z7632 u52 52),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124),(R Z4869 u112 112)⟩,⟨⟨Z482,(R (R Z5548 u56 56) u120 120),Z482,Z482⟩,Z1715,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5012⟩,⟨⟨(R Z781 u32 32),(R (R Z5758 u56 56) u120 120),(R Z781 u32 32),(R Z781 u32 32)⟩,(R u71 Z2018 71),Z3713,(R (R Z5173 u112 112) u115 115)⟩,⟨⟨Z1053,Z6803,Z1053,Z1053⟩,Z2336,Z4257,(R (R Z5293 u112 112) u115 115)⟩⟩,⟨⟨⟨Z247,(R Z5444 u100 100),Z247,Z247⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z7823 u44 44),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,(R u62 Z2789 62),Z4910⟩,⟨⟨Z585,(R Z5663 u100 100),Z585,Z585⟩,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z3422,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u81 (R u65 Z853 65) 81),(R (R Z5783 u56 56) u120 120),(R u81 (R u65 Z853 65) 81),(R u81 (R u65 Z853 65) 81)⟩,(R u57 Z2086 57),Z3762,(R Z5203 u115 115)⟩,⟨⟨Z1100,Z7017,Z1100,Z1100⟩,Z2402,Z4735,Z5319⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5470 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1470 u61 61),(R (R Z7849 u44 44) u52 52),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u57 Z2945 57),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z652,(R (R (R Z5695 u56 56) u100 100) u120 120),Z652,Z652⟩,Z1900,Z3547,Z5073⟩,⟨⟨Z903,(R (R (R Z5814 u56 56) u120 120) u124 124),Z903,Z903⟩,Z2177,Z3823,Z5225⟩,⟨⟨(R u71 Z1163 71),(R Z7203 u75 75),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2478 u64 64),Z4774,(R (R Z5356 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5504 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u63 Z1568 63),(R u63 (R u57 Z3019 57) 63),Z4956⟩,⟨⟨(R u7 Z714 7),(R (R Z5729 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1957,Z3609,(R (R Z5131 u100 100) u112 112)⟩,⟨⟨(R u28 Z981 28),(R (R (R Z5845 u112 112) u115 115) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2240 u75 75),Z3874,(R Z5270 u112 112)⟩,⟨⟨(R Z1231 u120 120),(R Z7464 u44 44),(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R Z2582 u52 52),Z4807,(R Z5380 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5406 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z7728 u44 44) u52 52),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2731,(R Z4881 u124 124)⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z5557 u124 124),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1727,Z3321,(R Z5016 u115 115)⟩,⟨⟨(R u96 Z790 96),(R (R Z5765 u56 56) u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,(R u71 Z2023 71),Z3719,(R (R (R Z5184 u56 56) u115 115) u120 120)⟩,⟨⟨(R u81 Z1060 81),(R Z6859 u44 44),(R u81 Z1060 81),(R u81 Z1060 81)⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4357 u56 56) u120 120),Z5299⟩⟩,⟨⟨⟨Z287,(R (R Z5452 u100 100) u124 124),Z287,Z287⟩,⟨(R u28 Z1402 28),(R Z7829 u44 44),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u63 Z2836 63),(R Z4916 u115 115)⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R (R Z5669 u56 56) u100 100) u120 120),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,Z1819,Z3456,(R Z5052 u124 124)⟩,⟨⟨Z864,(R (R Z5793 u56 56) u120 120),Z864,Z864⟩,(R u57 Z2099 57),Z3778,Z5208⟩,⟨⟨Z1114,(R Z7034 u52 52),Z1114,Z1114⟩,(R u63 Z2413 63),(R Z4744 u112 112),(R Z5325 u124 124)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5481 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1495 u94 94) u125 125),(R u121 Z2955 121),(R Z4940 u100 100)⟩,⟨⟨Z659,(R (R (R Z5700 u100 100) u115 115) u124 124),Z659,Z659⟩,(R (R Z1920 u69 69) u97 97),Z3568,(R Z5081 u112 112)⟩,⟨⟨Z917,(R (R Z5821 u112 112) u124 124),Z917,Z917⟩,(R (R Z2187 u110 110) u122 122),Z3837,(R Z5233 u124 124)⟩,⟨⟨(R u71 Z1172 71),(R (R Z7261 u44 44) u75 75),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2512 57),Z4784,Z5365⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5524 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 Z1580 96),(R u63 (R u57 Z3029 57) 63),(R (R Z4963 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),(R (R Z5736 u112 112) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1975 u110 110) u118 118),Z3644,Z5138⟩,⟨⟨Z1003,(R (R (R Z5854 u56 56) u115 115) u120 120),Z1003,Z1003⟩,(R (R Z2291 u112 112) u124 124),Z3878,(R Z5275 u124 124)⟩,⟨⟨(R u57 Z1248 57),Z7558,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2602,(R Z4839 u100 100),(R Z5385 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z5413 u124 124),Z184,Z184⟩,⟨(R u28 Z1344 28),(R Z7780 u52 52),(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R Z2744 u61 61),(R (R Z4891 u56 56) u120 120)⟩,⟨⟨Z518,(R (R Z5574 u56 56) u120 120),Z518,Z518⟩,(R (R (R Z1760 u66 66) u97 97) u100 100),Z3353,(R (R Z5026 u56 56) u120 120)⟩,⟨⟨(R u96 Z801 96),(R (R (R Z5771 u56 56) u112 112) u120 120),(R u96 Z801 96),(R u96 Z801 96)⟩,Z2045,Z3737,Z5194⟩,⟨⟨Z1076,(R Z6874 u44 44),Z1076,Z1076⟩,(R u62 Z2358 62),(R (R Z4541 u56 56) u120 120),(R (R (R Z5304 u56 56) u115 115) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5460,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u28 Z1409 28),Z7836,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),Z4922⟩,⟨⟨Z620,(R (R (R Z5677 u56 56) u100 100) u120 120),Z620,Z620⟩,(R (R Z1839 u44 44) u52 52),Z3498,(R Z5061 u100 100)⟩,⟨⟨Z883,Z5803,Z883,Z883⟩,(R (R Z2131 u73 73) u97 97),Z3784,Z5214⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7106,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2449 u112 112),Z4753,Z5332⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5486 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u62 Z1507 62),(R u121 Z2962 121),Z4944⟩,⟨⟨Z680,Z5709,Z680,Z680⟩,Z1924,Z3582,(R Z5090 u100 100)⟩,⟨⟨(R u81 Z944 81),(R (R (R Z5829 u56 56) u115 115) u120 120),(R u81 Z944 81),(R u81 Z944 81)⟩,(R Z2210 u44 44),Z3859,(R (R (R Z5255 u56 56) u100 100) u120 120)⟩,⟨⟨Z1182,(R (R Z7285 u52 52) u75 75),Z1182,Z1182⟩,(R u121 Z2538 121),(R Z4792 u112 112),(R Z5371 u124 124)⟩⟩,⟨⟨⟨Z450,(R (R Z5530 u100 100) u124 124),Z450,Z450⟩,(R u96 Z1585 96),(R u57 Z3034 57),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5744 u56 56) u115 115) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1993 7),Z3672,(R Z5146 u124 124)⟩,⟨⟨Z1015,(R (R (R (R Z5866 u56 56) u115 115) u120 120) u124 124),Z1015,Z1015⟩,Z2304,Z3882,Z5281⟩,⟨⟨(R u121 Z1274 121),(R Z7566 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2612 u118 118) u122 122),(R (R Z4847 u100 100) u124 124),(R Z5390 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z5397 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1291 28),(R (R Z7628 u44 44) u52 52),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),(R (R Z4865 u56 56) u120 120)⟩,⟨⟨Z461,(R Z5540 u124 124),Z461,Z461⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u62 Z3192 62),(R Z5005 u112 112)⟩,⟨⟨Z773,Z5753,Z773,Z773⟩,(R u71 Z2012 71),Z3708,(R Z5155 u124 124)⟩,⟨⟨(R Z1022 u92 92),(R (R Z6762 u52 52) u75 75),(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R Z2318 u61 61),Z4055,Z5288⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5424 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1389 u92 92),(R Z7810 u52 52),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u62 Z2777 62),Z4904⟩,⟨⟨(R u28 Z558 28),(R Z5655 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,Z1773,Z3385,(R (R Z5037 u112 112) u115 115)⟩,⟨⟨(R u81 (R u65 Z847 65) 81),(R Z5779 u115 115),(R u81 (R u65 Z847 65) 81),(R u81 (R u65 Z847 65) 81)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3758,Z5200⟩,⟨⟨Z1095,(R Z6903 u75 75),Z1095,Z1095⟩,(R u62 Z2367 62),(R (R (R Z4721 u56 56) u120 120) u124 124),Z5313⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5466 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1447,(R Z7846 u52 52),Z1447,Z1447⟩,(R u57 Z2939 57),Z4929⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z5687 u100 100) u112 112),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1893,Z3531,Z5069⟩,⟨⟨(R u81 Z897 81),(R (R Z5809 u115 115) u124 124),(R u81 Z897 81),(R u81 Z897 81)⟩,(R Z2160 u44 44),Z3805,(R (R Z5219 u56 56) u120 120)⟩,⟨⟨(R u7 Z1146 7),(R Z7172 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2463,Z4769,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5496 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u62 Z1520 62),(R u62 (R u57 Z2971 57) 62),(R Z4950 u124 124)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5722 u56 56) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1949,Z3594,(R (R Z5099 u56 56) u120 120)⟩,⟨⟨(R u28 Z972 28),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z2237 u75 75),Z3866,(R Z5266 u124 124)⟩,⟨⟨Z1220,(R (R Z7393 u44 44) u52 52),Z1220,Z1220⟩,Z2570,(R Z4801 u100 100),(R Z5377 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5403 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1313,(R (R Z7683 u44 44) u52 52),Z1313,Z1313⟩,(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z4876 u112 112)⟩,⟨⟨Z485,(R Z5549 u124 124),Z485,Z485⟩,Z1723,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5013⟩,⟨⟨(R Z784 u32 32),(R Z5759 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,(R u71 Z2019 71),Z3715,(R (R (R Z5175 u56 56) u112 112) u120 120)⟩,⟨⟨(R u81 Z1054 81),(R Z6816 u52 52),(R u81 Z1054 81),(R u81 Z1054 81)⟩,(R (R Z2342 u110 110) u125 125),Z4259,(R Z5294 u112 112)⟩⟩,⟨⟨⟨Z267,(R (R Z5447 u100 100) u112 112),Z267,Z267⟩,⟨(R u28 Z1396 28),(R Z7825 u52 52),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u62 Z2790 62),Z4911⟩,⟨⟨Z587,(R Z5664 u100 100),Z587,Z587⟩,(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z3427,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u81 (R u65 Z854 65) 81),(R Z5784 u124 124),(R u81 (R u65 Z854 65) 81),(R u81 (R u65 Z854 65) 81)⟩,(R u57 Z2089 57),Z3763,Z5204⟩,⟨⟨Z1101,Z7028,Z1101,Z1101⟩,(R u63 Z2404 63),Z4736,(R Z5320 u112 112)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5475,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1471 u61 61),(R (R Z7851 u44 44) u52 52),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u57 Z2946 57),(R Z4935 u124 124)⟩,⟨⟨Z653,(R (R Z5696 u100 100) u124 124),Z653,Z653⟩,Z1905,Z3563,Z5074⟩,⟨⟨Z905,(R (R Z5818 u112 112) u115 115),Z905,Z905⟩,(R (R Z2183 u110 110) u122 122),Z3830,Z5226⟩,⟨⟨(R u71 Z1165 71),(R Z7204 u75 75),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2480 u44 44) u64 64),Z4776,(R Z5357 u100 100)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u63 Z1571 63),(R u57 Z3020 57),Z4958⟩,⟨⟨(R u7 Z716 7),(R Z5730 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1971 u110 110) u118 118),Z3611,(R Z5132 u100 100)⟩,⟨⟨(R u28 Z984 28),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u28 Z984 28),(R u28 Z984 28)⟩,(R Z2241 u75 75),Z3875,Z5271⟩,⟨⟨Z1235,(R Z7481 u52 52),Z1235,Z1235⟩,(R Z2584 u52 52),Z4809,Z5382⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z5409 u56 56) u115 115) u120 120),Z141,Z141⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7730 u52 52),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2735,(R (R (R Z4886 u56 56) u112 112) u120 120)⟩,⟨⟨(R Z492 u66 66),(R Z5559 u112 112),(R Z492 u66 66),(R Z492 u66 66)⟩,Z1729,Z3323,Z5017⟩,⟨⟨Z795,(R Z5766 u124 124),Z795,Z795⟩,Z2030,Z3722,(R (R Z5187 u56 56) u120 120)⟩,⟨⟨Z1064,(R Z6861 u52 52),Z1064,Z1064⟩,(R u62 Z2351 62),(R (R Z4359 u56 56) u120 120),(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨Z288,Z5454,Z288,Z288⟩,⟨(R u28 Z1403 28),(R Z7830 u52 52),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u63 Z2839 63),(R (R Z4918 u56 56) u120 120)⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R (R Z5670 u100 100) u124 124),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,Z1822,Z3469,(R (R (R Z5054 u56 56) u120 120) u124 124)⟩,⟨⟨Z877,(R Z5794 u124 124),Z877,Z877⟩,(R u121 Z2112 121),Z3780,Z5211⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z7036 u52 52),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2438,Z4745,(R Z5328 u100 100)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5482,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z2956 121),Z4941⟩,⟨⟨Z664,(R (R (R Z5702 u56 56) u100 100) u120 120),Z664,Z664⟩,(R Z1921 u69 69),Z3569,Z5082⟩,⟨⟨Z935,Z5824,Z935,Z935⟩,(R (R Z2188 u110 110) u122 122),Z3840,(R Z5250 u100 100)⟩,⟨⟨(R u71 Z1174 71),(R (R Z7270 u52 52) u75 75),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2515 57),Z4785,(R Z5366 u112 112)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5525 u100 100) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u96 Z1581 96),(R u63 (R u57 Z3030 57) 63),(R Z4964 u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R Z5740 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1976 u110 110) u118 118),Z3656,(R Z5141 u112 112)⟩,⟨⟨Z1006,(R (R Z5857 u56 56) u120 120),Z1006,Z1006⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3879,Z5277⟩,⟨⟨(R u121 Z1265 121),(R Z7559 u52 52),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2607 u118 118) u122 122),(R Z4841 u100 100),Z5386⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z5415 u56 56) u120 120) u124 124),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u28 Z1346 28),(R Z7789 u52 52),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2766 u118 118) u125 125),(R Z4892 u124 124)⟩,⟨⟨Z546,(R (R (R Z5578 u56 56) u115 115) u120 120),Z546,Z546⟩,(R (R (R Z1761 u66 66) u97 97) u100 100),Z3355,(R Z5027 u124 124)⟩,⟨⟨(R Z806 u112 112),(R (R Z5772 u112 112) u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,Z2048,Z3738,(R Z5196 u100 100)⟩,⟨⟨Z1077,(R Z6876 u52 52),Z1077,Z1077⟩,(R u62 Z2360 62),(R (R Z4637 u56 56) u120 120),(R (R Z5305 u115 115) u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z5461 u56 56) u120 120),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u28 Z1410 28),(R Z7842 u52 52),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),Z4923⟩,⟨⟨Z629,(R (R Z5680 u100 100) u112 112),Z629,Z629⟩,(R (R Z1844 u44 44) u52 52),Z3501,Z5063⟩,⟨⟨(R u81 Z891 81),(R (R Z5804 u56 56) u120 120),(R u81 Z891 81),(R u81 Z891 81)⟩,Z2145,Z3787,(R Z5215 u112 112)⟩,⟨⟨(R u7 Z1132 7),(R Z7163 u44 44),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2450 u112 112) u127 127),(R Z4756 u100 100),(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5488 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u62 Z1509 62),(R u121 Z2963 121),(R Z4945 u112 112)⟩,⟨⟨Z683,(R Z5710 u112 112),Z683,Z683⟩,Z1929,Z3583,Z5091⟩,⟨⟨(R u81 Z945 81),(R (R Z5830 u115 115) u124 124),(R u81 Z945 81),(R u81 Z945 81)⟩,(R Z2212 u44 44),Z3860,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R Z1203 u32 32),(R (R (R Z7288 u44 44) u52 52) u75 75),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u121 (R u81 Z2542 81) 121),Z4793,Z5373⟩⟩,⟨⟨⟨Z452,Z5533,Z452,Z452⟩,(R Z1605 u127 127),(R u121 Z3060 121),(R Z4977 u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z5745 u115 115) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1995 7),Z3675,Z5149⟩,⟨⟨(R Z1017 u92 92),(R (R (R Z5869 u56 56) u120 120) u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2308,Z3883,(R (R Z5282 u56 56) u120 120)⟩,⟨⟨(R u121 (R u81 Z1276 81) 121),(R Z7586 u52 52),(R u121 (R u81 Z1276 81) 121),(R u121 (R u81 Z1276 81) 121)⟩,Z2632,Z4860,Z5391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5398 u112 112) u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1299 28),(R Z7629 u44 44),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R (R Z2714 u115 115) u120 120) u124 124),(R Z4866 u124 124)⟩,⟨⟨Z478,Z5543,Z478,Z478⟩,(R u1 Z1672 1),(R u62 Z3193 62),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z776,(R Z5754 u112 112),Z776,Z776⟩,(R u71 Z2013 71),Z3710,(R (R Z5162 u56 56) u120 120)⟩,⟨⟨Z1023,(R Z6789 u44 44),Z1023,Z1023⟩,(R Z2319 u61 61),(R (R Z4241 u56 56) u120 120),(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5425,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z7813 u44 44) u52 52),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,(R u62 Z2780 62),Z4905⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,Z1791,Z3388,(R Z5038 u112 112)⟩,⟨⟨(R u81 (R u65 Z849 65) 81),(R (R (R Z5780 u56 56) u115 115) u120 120),(R u81 (R u65 Z849 65) 81),(R u81 (R u65 Z849 65) 81)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3759,(R Z5201 u112 112)⟩,⟨⟨Z1098,(R Z6905 u75 75),Z1098,Z1098⟩,(R u62 Z2368 62),(R (R (R Z4723 u56 56) u120 120) u124 124),Z5316⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5467,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1461,Z7847,Z1461,Z1461⟩,(R u57 Z2940 57),(R Z4930 u112 112)⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,Z1897,Z3534,(R (R Z5070 u56 56) u120 120)⟩,⟨⟨(R u81 Z899 81),(R (R Z5811 u56 56) u120 120),(R u81 Z899 81),(R u81 Z899 81)⟩,Z2161,Z3806,(R Z5220 u124 124)⟩,⟨⟨(R u7 Z1149 7),(R (R Z7198 u44 44) u75 75),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2475 u44 44) u64 64),Z4770,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R (R Z5500 u56 56) u115 115) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1553,(R u62 (R u57 Z2972 57) 62),Z4952⟩,⟨⟨Z705,(R Z5725 u112 112),Z705,Z705⟩,Z1950,Z3596,(R Z5127 u100 100)⟩,⟨⟨(R u28 Z975 28),(R (R Z5841 u112 112) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z2238 u75 75),Z3868,Z5268⟩,⟨⟨(R u96 Z1222 96),(R Z7395 u52 52),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2579,Z4802,Z5378⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5404,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1322,(R Z7687 u52 52),Z1322,Z1322⟩,Z2719,Z4877⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z5552 u112 112),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1724,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5014 u112 112)⟩,⟨⟨Z785,(R Z5761 u112 112),Z785,Z785⟩,(R u71 Z2021 71),Z3716,(R (R Z5176 u112 112) u124 124)⟩,⟨⟨(R u81 Z1056 81),Z6836,(R u81 Z1056 81),(R u81 Z1056 81)⟩,(R (R Z2344 u110 110) u125 125),(R (R Z4301 u56 56) u120 120),(R (R (R Z5295 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨Z268,(R Z5448 u100 100),Z268,Z268⟩,⟨(R u28 Z1397 28),(R Z7827 u44 44),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u62 Z2792 62),(R Z4914 u112 112)⟩,⟨⟨Z590,(R (R Z5665 u100 100) u112 112),Z590,Z590⟩,(R (R (R Z1816 u67 67) u100 100) u115 115),Z3446,(R Z5045 u124 124)⟩,⟨⟨(R u81 (R u65 Z856 65) 81),(R (R (R Z5786 u56 56) u120 120) u124 124),(R u81 (R u65 Z856 65) 81),(R u81 (R u65 Z856 65) 81)⟩,(R u57 Z2093 57),Z3775,(R (R Z5205 u56 56) u120 120)⟩,⟨⟨Z1102,(R Z7029 u52 52),Z1102,Z1102⟩,(R u63 Z2407 63),Z4741,Z5321⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5478 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1472 u61 61),(R Z7852 u52 52),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u57 Z2947 57),Z4937⟩,⟨⟨Z655,(R (R Z5698 u100 100) u115 115),Z655,Z655⟩,Z1911,Z3564,Z5077⟩,⟨⟨Z908,(R Z5819 u112 112),Z908,Z908⟩,(R (R Z2185 u110 110) u122 122),Z3833,(R Z5228 u112 112)⟩,⟨⟨(R u71 Z1169 71),(R (R Z7223 u44 44) u75 75),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2507,(R Z4777 u112 112),(R (R (R Z5360 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5521 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u63 Z1572 63),(R u57 Z3021 57),(R Z4959 u112 112)⟩,⟨⟨(R u7 Z719 7),(R Z5734 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1973 u118 118),Z3620,(R (R (R Z5135 u56 56) u100 100) u120 120)⟩,⟨⟨(R u28 Z987 28),(R (R Z5848 u112 112) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2272,Z3876,Z5273⟩,⟨⟨(R u57 Z1239 57),(R (R Z7484 u44 44) u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2585,(R (R Z4810 u56 56) u120 120),(R Z5383 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z162,(R (R Z5410 u115 115) u124 124),Z162,Z162⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z7732 u52 52),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R Z2740 u61 61),(R (R Z4887 u112 112) u124 124)⟩,⟨⟨Z514,(R (R (R Z5569 u56 56) u112 112) u120 120),Z514,Z514⟩,Z1732,Z3325,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u96 Z796 96),(R (R Z5769 u112 112) u115 115),(R u96 Z796 96),(R u96 Z796 96)⟩,Z2035,Z3733,(R (R (R Z5190 u56 56) u120 120) u124 124)⟩,⟨⟨(R u81 Z1067 81),(R Z6865 u44 44),(R u81 Z1067 81),(R u81 Z1067 81)⟩,(R u62 Z2354 62),(R (R (R Z4501 u56 56) u100 100) u120 120),(R Z5301 u124 124)⟩⟩,⟨⟨⟨Z289,Z5456,Z289,Z289⟩,⟨(R u28 Z1404 28),(R Z7832 u52 52),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u63 Z2840 63),(R Z4919 u124 124)⟩,⟨⟨Z599,(R Z5672 u100 100),Z599,Z599⟩,Z1825,Z3470,Z5057⟩,⟨⟨Z879,(R (R (R Z5799 u56 56) u112 112) u120 120),Z879,Z879⟩,(R u121 Z2115 121),Z3782,Z5212⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7052 u75 75),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2440,(R Z4749 u124 124),Z5329⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5484,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1497 u94 94) u125 125),(R u121 Z2957 121),Z4942⟩,⟨⟨Z677,(R (R Z5703 u100 100) u124 124),Z677,Z677⟩,(R (R Z1922 u69 69) u97 97),Z3570,(R (R Z5085 u56 56) u120 120)⟩,⟨⟨(R Z938 u17 17),(R (R Z5825 u56 56) u120 120),(R Z938 u17 17),(R Z938 u17 17)⟩,Z2189,Z3854,(R (R Z5251 u100 100) u112 112)⟩,⟨⟨(R u71 Z1175 71),(R Z7273 u75 75),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2518 57),Z4789,Z5369⟩⟩,⟨⟨⟨(R u1 Z401 1),(R Z5526 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u96 Z1582 96),(R u63 (R u57 Z3031 57) 63),Z4969⟩,⟨⟨(R u71 Z739 71),(R Z5741 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1987 7),Z3663,Z5142⟩,⟨⟨Z1008,(R Z5858 u124 124),Z1008,Z1008⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3880,(R Z5278 u112 112)⟩,⟨⟨(R u121 Z1268 121),(R (R Z7562 u44 44) u52 52),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2608 u118 118) u122 122),(R Z4843 u100 100),(R (R Z5387 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z5419 u100 100),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u28 Z1347 28),(R Z7799 u44 44),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4898 u56 56) u120 120)⟩,⟨⟨(R u28 Z549 28),(R Z5582 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R (R Z1762 u66 66) u97 97) u100 100),Z3373,(R Z5029 u112 112)⟩,⟨⟨(R u81 (R u65 Z840 65) 81),Z5775,(R u81 (R u65 Z840 65) 81),(R u81 (R u65 Z840 65) 81)⟩,(R Z2053 u56 56),Z3739,Z5197⟩,⟨⟨Z1079,(R (R Z6879 u44 44) u52 52),Z1079,Z1079⟩,(R u62 Z2362 62),(R (R Z4639 u56 56) u120 120),(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5462 u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u28 Z1414 28),(R Z7843 u44 44),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4925 u100 100)⟩,⟨⟨Z635,(R Z5681 u100 100),Z635,Z635⟩,Z1871,Z3503,Z5064⟩,⟨⟨(R u81 Z892 81),(R Z5805 u124 124),(R u81 Z892 81),(R u81 Z892 81)⟩,Z2154,Z3789,Z5216⟩,⟨⟨(R u7 Z1135 7),(R Z7165 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2451 u112 112) u127 127),(R (R Z4765 u56 56) u120 120),(R Z5335 u115 115)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R Z5491 u56 56) u112 112) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u62 Z1510 62),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4946⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5713,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1937,Z3585,Z5092⟩,⟨⟨Z948,(R (R Z5832 u56 56) u120 120),Z948,Z948⟩,Z2217,Z3861,Z5258⟩,⟨⟨(R u96 Z1210 96),(R (R Z7289 u44 44) u75 75),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u121 (R u81 Z2551 81) 121),(R (R Z4796 u56 56) u120 120),Z5374⟩⟩,⟨⟨⟨Z453,(R Z5537 u115 115),Z453,Z453⟩,(R u128 (R u96 Z1641 96) 128),(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z4996 u100 100)⟩,⟨⟨(R u71 Z751 71),(R (R Z5747 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1997 7),Z3677,(R Z5150 u112 112)⟩,⟨⟨(R Z1018 u92 92),Z6081,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2310,Z3884,(R Z5283 u124 124)⟩,⟨⟨(R u121 (R u81 Z1279 81) 121),(R Z7601 u44 44),(R u121 (R u81 Z1279 81) 121),(R u121 (R u81 Z1279 81) 121)⟩,(R Z2634 u52 52),(R Z4861 u112 112),Z5393⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19747 ok19747)
