import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s37766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 8412634117704157593628) (lf 15235113123) (lf 15235113123)) (node (lf 128107668971721) (lf 126459138850916) (lf 128107668971721) (lf 128107668971721)) (node (lf 1099008066820260004) (lf 8781541974282720559126) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 253969) (lf 3490133) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 123151745466408) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 134705745166440) (lf 16040714439) (lf 16040714439)) (node (lf 109412288176133265261412394) (lf 7969849211738563002400) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117108525670533) (lf 3539325) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 1035933474257289280) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 792710504794947596) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859795) (lf 7969849220534656024624) (lf 1859795) (lf 1859795))) (node (node (lf 8117414157133615890572) (lf 14227767303) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 8486511192379956658252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140202833862863) (lf 8781587009179482718228) (lf 140202833862863) (lf 140202833862863)) (node (lf 17249067233) (lf 1044957166320730180) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597579) (lf 3473717) (lf 1597579) (lf 1597579)) (node (lf 10847144907794660253702) (lf 1035913683047989276) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15772278987) (lf 1103500665357533196) (lf 15772278987) (lf 15772278987)) (node (lf 131407277777063) (lf 7674566195271317061658) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433759) (lf 3342687) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 17046683688) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 1103509466550960216) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941613) (lf 8191327234213792120864) (lf 1941613) (lf 1941613))) (node (node (lf 1777815) (lf 85767678558219) (lf 1777815) (lf 1777815)) (node (lf 1548475) (lf 9372062987713613070400) (lf 1548475) (lf 1548475)) (node (lf 136904298930377) (lf 8781541968785162420236) (lf 136904298930377) (lf 136904298930377)) (node (lf 2040055) (lf 999903583229689918) (lf 2040055) (lf 2040055))) (node (node (lf 10671579287) (lf 15033524320) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 1026937269984608340) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025212113) (lf 720658408315027478) (lf 123710025212113) (lf 123710025212113)) (node (lf 3449251) (lf 8781623070961850581072) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 12550791339) (lf 9371999917527620468764) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947084) (lf 1103500666028621846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870067985174806694) (lf 7674701303260138422298) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1450129) (lf 3309929) (lf 1450129) (lf 1450129)) (node (lf 1466531) (lf 9371900854828492554298) (lf 1466531) (lf 1466531)) (node (lf 1728659) (lf 7674512144379207122956) (lf 1728659) (lf 1728659)) (node (lf 13503584176538181550126) (lf 855785095410728998) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671595675) (lf 139646432772107) (lf 10671595675) (lf 10671595675)) (node (lf 106115691405487) (lf 13422477384) (lf 106115691405487) (lf 106115691405487)) (node (lf 122059885199514) (lf 7674566191972782178324) (lf 122059885199514) (lf 122059885199514)) (node (lf 1040507) (lf 936859785516154954) (lf 1040507) (lf 1040507))) (node (node (lf 10625756967207516225552) (lf 837755296490520604) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687883331) (lf 9371981933915436531796) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181475939) (lf 7010555464011580047382) (lf 7181475939) (lf 7181475939)) (lf 3227925))) (node (node (node (lf 1400971) (lf 3457353) (lf 1400971) (lf 1400971)) (node (lf 15906250917) (lf 109956934729768) (lf 15906250917) (lf 15906250917)) (node (lf 6376005711) (lf 1103509463061299236) (lf 6376005711) (lf 6376005711)) (node (lf 136904835915977) (lf 7010555469509138186272) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 900825484362317888) (lf 12013854871) (lf 12013854871)) (node (lf 1098999269653364884) (lf 7010456379322219577356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974931) (lf 7969849217236121141290) (lf 974931) (lf 974931))) (node (node (lf 10478164982626875768844) (lf 1008916274136809483) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 936849887495585812) (lf 14832804045) (lf 14832804045)) (node (lf 1810621) (lf 972881979022803006) (lf 1810621) (lf 1810621))) (node (node (lf 8265006124671624773776) (lf 102265050841116) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 1144039658134208598) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 7305766419586253045782) (lf 1876069) (lf 1876069)) (lf 3473693)))) (node (node (node (node (lf 286731) (lf 3244331) (lf 286731) (lf 286731)) (node (lf 6778298403) (lf 9150503880653881835548) (lf 6778298403) (lf 6778298403)) (node (lf 1044953874766045382) (lf 139653278580836) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61029942616103) (lf 8191291199919214952470) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385031) (lf 3424599) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 136347495612456) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 134704133701700) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407546245323) (lf 972865486348386336) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10256777031044682629126) (lf 3441023) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957843482) (lf 8412724209487914467392) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526426865737) (lf 101164465553420) (lf 66526426865737) (lf 66526426865737)) (node (lf 2040053) (lf 1071953475719954480) (lf 2040053) (lf 2040053))) (node (node (lf 4228128799) (lf 1144030862041055239) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 9371954907919625748556) (lf 1597507) (lf 1597507)) (node (lf 1144037465621381278) (lf 8560289130689348747284) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 17248821441) (lf 7969930297422576746566) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 873787397950750852) (lf 3391803) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15503581351) (lf 1144000075715493916) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 1103478675661520916) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526599) (lf 765696603612069914) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 1369121227842846736) (lf 105565599039546) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1008921229322191048) (lf 5534689831825006821388) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1639370194860933196) (lf 8781650066171335786528) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 14564139157) (lf 1026906483658555403) (lf 14564139157) (lf 14564139157)) (node (lf 1548445) (lf 112163608428616) (lf 1548445) (lf 1548445)) (node (lf 1117015867454554312) (lf 8560262104693537964044) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2039929) (lf 111063023042628) (lf 2039929) (lf 2039929))) (node (node (lf 14966579351) (lf 1144039658134208519) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 1117009263874195540) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025113761) (lf 8191075027137100775446) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195149) (lf 8781650096957661364312) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 15772115115) (lf 918836583665713192) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871693) (lf 1103475377931894816) (lf 130305886871693) (lf 130305886871693)) (node (lf 57731273498665) (lf 7674737332057157451802) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027202705) (lf 3457387) (lf 14027202705) (lf 14027202705)) (node (lf 20669939748) (lf 8412724206189379584058) (lf 20669939748) (lf 20669939748)) (node (lf 51133264076869) (lf 8781316788803793485836) (lf 51133264076869) (lf 51133264076869)) (node (lf 131407411994799) (lf 936849888703545382) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671579283) (lf 102260353220615) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 8634085142770878251080) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 7969732111551181389844) (lf 6510321693) (lf 6510321693)) (node (lf 1007709) (lf 1071967774337515594) (lf 1007709) (lf 1007709))) (node (node (lf 123705863954589) (lf 85767678656540) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768226848774) (lf 136353669906516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913024035) (lf 7969786155846221561878) (lf 6913024035) (lf 6913024035)) (lf 3227927))) (node (node (node (lf 81000833945388945089052676) (lf 3342667) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906152589) (lf 1008918473160097832) (lf 15906152589) (lf 15906152589)) (node (lf 7449731147) (lf 1103500667102363686) (lf 7449731147) (lf 7449731147)) (node (lf 128108541542600) (lf 8191147090228696973344) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1946329107) (lf 3449251) (lf 1946329107) (lf 1946329107)) (node (lf 16577257623) (lf 7822338327135587500096) (lf 16577257623) (lf 16577257623)) (node (lf 52232775720983) (lf 7305631306099873546252) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007667) (lf 7969903260431649685546) (lf 1007667) (lf 1007667))) (node (node (lf 103914386186389) (lf 954875276826345483) (lf 103914386186389) (lf 103914386186389)) (node (lf 1441187619047604256) (lf 8412670172889455689804) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690001999) (lf 7674701299961603538964) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884496544902529118) (lf 8781541996272953114686) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422855203) (lf 8633941003393546321948) (lf 3422855203) (lf 3422855203)) (node (lf 57729796874311) (lf 1117021358502264918) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139018789) (lf 8191210135125922136086) (lf 57731139018789) (lf 57731139018789)) (lf 3211553)))) (node (node (node (node (lf 548899) (lf 3211569) (lf 548899) (lf 548899)) (node (lf 10773348921001831055364) (lf 8412670146501176623132) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328513094859710474) (lf 139653412798566) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 61029808136231) (lf 8560262110191096102934) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 3227993) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1144037459110920232) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 1103500669249847366) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407411962027) (lf 7674737335355692335136) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237139) (lf 85764591550471) (lf 1237139) (lf 1237139)) (node (lf 105015911211163) (lf 125357211287616) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987498056) (lf 972878683977744396) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8523817079) (lf 8781541988576371720240) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375596059) (lf 125351037157387) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 126457528238156) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018337) (lf 7010456384819777716246) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195139) (lf 8560262136579375169606) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 9150593952646429409308) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458688581) (lf 1103500665894404116) (lf 51132458688581) (lf 51132458688581)) (node (lf 135805726941351) (lf 7969759136447480545306) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 3424613) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 8265060181606887161914) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322158224) (lf 6124985642184786214924) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 15906676941) (lf 936849888569327652) (lf 15906676941) (lf 15906676941))) (node (node (lf 1777849) (lf 10470121500) (lf 1777849) (lf 1777849)) (node (lf 69823350956091) (lf 8412670170690432434248) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967005387) (lf 828744804740546580) (lf 14967005387) (lf 14967005387)) (node (lf 206716307046488) (lf 127555697705028) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 53330676293663) (lf 15704342539) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042021381) (lf 123159530176596) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397716005191888) (lf 7969732112650693017622) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162383))) (node (node (node (lf 13422952580) (lf 3260741) (lf 13422952580) (lf 13422952580)) (node (lf 11879669925) (lf 12482723880) (lf 11879669925) (lf 11879669925)) (node (lf 990906280989769868) (lf 1103496268653133856) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66527500738633) (lf 7969930273233320935450) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (node (lf 12819308723) (lf 9150611983537613340730) (lf 12819308723) (lf 12819308723)) (node (lf 12544200349672429731908) (lf 7305586270103599759372) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140203773452463) (lf 1071957877524906022) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 12482723851) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 8486529204579442917448) (lf 12819325103) (lf 12819325103)) (node (lf 12839366271999003951132) (lf 828759098391920660) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 2105581) (lf 1071971072872398928) (lf 2105581) (lf 2105581))) (node (node (lf 12953329821) (lf 1116978477548240924) (lf 12953329821) (lf 12953329821)) (node (lf 127007486189767) (lf 1035951066443415638) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789635) (lf 101165136642070) (lf 15369789635) (lf 15369789635)) (lf 3162395))) (node (node (node (lf 112710479126669) (lf 3211601) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062952877965000844) (lf 1144026463994478632) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14027448523) (lf 16443179076) (lf 14027448523) (lf 14027448523)) (node (lf 1925227) (lf 909828290536620064) (lf 1925227) (lf 1925227))) (node (node (lf 5704425477) (lf 3187075) (lf 5704425477) (lf 5704425477)) (node (lf 1107986675349635222) (lf 9371864829330008408128) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511432038939215151126) (lf 7969732107153134878732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13651140118577370775602) (lf 891813893100847152) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 103914654638221) (lf 13690830859) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691323553) (lf 9150539935839179931724) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364418639) (lf 972858889278619668) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358887647) (lf 8191327250706466537534) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11208532131) (lf 7822320292945868685340) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 125359358771296) (lf 57730333745221) (lf 57730333745221)) (node (lf 13134550210374361710628) (lf 909809593067536406) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3326241)))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 9150539909450900865052) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 9372063010803357253738) (lf 13758980291) (lf 13758980291)) (node (lf 131407277777123) (lf 6493974574551758274586) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695889) (lf 3162463) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 15435874344) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632368042000) (lf 1103503968455868496) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1071986469458690218) (lf 7969930276531855818784) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1319063) (lf 918820090991050763) (lf 1319063) (lf 1319063)) (node (lf 855787295844155546) (lf 128655746220096) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101272277) (lf 1044912086343778316) (lf 15101272277) (lf 15101272277)) (node (lf 8523800663) (lf 8781623053369664536624) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805829787) (lf 139646433148939) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 136353133035596) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517712) (lf 8559982887014198624278) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293443) (lf 8781587038866296668234) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155205) (lf 3277119) (lf 1155205) (lf 1155205)) (node (lf 58827831894059) (lf 9371972895929856196636) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 134702523662358) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 7969786158045244817434) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715085) (lf 3359079) (lf 10805715085) (lf 10805715085)) (node (lf 417827) (lf 954865381355978810) (lf 417827) (lf 417827)) (node (lf 1745107) (lf 7010429357724455305228) (lf 1745107) (lf 1745107)) (node (lf 69826438324327) (lf 1044925280483311652) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10404224882845128286218) (lf 5771689995) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 11732417495893935505438) (lf 9371900862525073948744) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122060556353738) (lf 7969687075554907602964) (lf 122060556353738) (lf 122060556353738)) (node (lf 9445854497302812360888) (lf 972886383511928902) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53330676293649) (lf 16644137080) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926681115943859833552900) (lf 125358553464916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397715736690848) (lf 7674611229068567592982) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293455))) (node (node (node (lf 352267) (lf 3227975) (lf 352267) (lf 352267)) (node (lf 11476967565) (lf 105558888153128) (lf 11476967565) (lf 11476967565)) (node (lf 1062970472298815628) (lf 134702523777060) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13282196222757368004680) (lf 828753601639006240) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013707411) (lf 3359091) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 9371999934020294885434) (lf 12416508055) (lf 12416508055)) (node (lf 12544200349672429617172) (lf 8781325796003048243212) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1144045712696787118) (lf 936849888971980842) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 18143888187405) (lf 1026926274868150279) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866527) (lf 126457259802696) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810589) (lf 8781442893991406600212) (lf 1810589) (lf 1810589)) (node (lf 2007261) (lf 1044957171689521246) (lf 2007261) (lf 2007261))) (node (node (lf 123708011454621) (lf 7822257242551085383708) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457260597442) (lf 1144037459110920278) (lf 126457260597442) (lf 126457260597442)) (node (lf 15504007331) (lf 999900282413105174) (lf 15504007331) (lf 15504007331)) (lf 3326235))) (node (node (node (lf 13758472325) (lf 3342673) (lf 13758472325) (lf 13758472325)) (node (lf 3288719403) (lf 1053958868151468072) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 114361558327376) (lf 13893198023) (lf 13893198023)) (node (lf 61030076801067) (lf 1044936279357980704) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 9150539929242110165056) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348821) (lf 7453250294686092181516) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 999900284157935664) (lf 2007219) (lf 2007219))) (node (node (lf 8117288054694580748428) (lf 116554004594695) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115288670369) (lf 13690912844) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658228184424395685918) (lf 8781541973183208931348) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153061708850118846) (lf 1071971067906097220) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 11476983971) (lf 9150485866255372320796) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 128657893703776) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132901) (lf 1071939182068793366) (lf 130307766132901) (lf 130307766132901)) (lf 3227943))))) (node (node (node (node (node (lf 548869) (lf 3457321) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 8486421093999130017820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 9371981942711529554020) (lf 14564335817) (lf 14564335817)) (node (lf 1099008067021611172) (lf 7674755344256643710998) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 385041) (lf 3539285) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 125351037157416) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 134706147819630) (lf 16040845519) (lf 16040845519)) (node (lf 109412288167125515646877738) (lf 8191210140623480274976) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 954848892909928580) (lf 3359103) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 12885606464) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882121) (lf 7305703363693911605260) (lf 66526426882121) (lf 66526426882121)) (node (lf 1859763) (lf 891809487940780080) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 14227767307) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595480224) (lf 8634085144969901506636) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140202833862815) (lf 8191327227616722354196) (lf 140202833862815) (lf 140202833862815)) (node (lf 17249067201) (lf 7674755370644922777670) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 1053928081825906716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772246211) (lf 1103509461450686476) (lf 15772246211) (lf 15772246211)) (node (lf 135805324288199) (lf 8781370839695903424538) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695903) (lf 3408225) (lf 1695903) (lf 1695903)) (node (lf 35737416622121) (lf 1144050653250650152) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724066449) (lf 1103512765085892696) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315742821) (lf 8560262115688654241824) (lf 7315742821) (lf 7315742821))) (node (node (lf 1319061) (lf 1008892084880637959) (lf 1319061) (lf 1319061)) (node (lf 12685107357) (lf 7822338331533634011208) (lf 12685107357) (lf 12685107357)) (node (lf 15101272265) (lf 7969930265536739541004) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 1044939579503476798) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819095707) (lf 15301640199) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 1035944469373567060) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212065) (lf 7305631311597431685142) (lf 123710025212065) (lf 123710025212065)) (node (lf 3514795) (lf 8560289163674697580624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 136349911810076) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939107644646129676) (lf 1103503964563554326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 7969849208440028119066) (lf 1908841) (lf 1908841))) (node (node (lf 1712273) (lf 3359083) (lf 1712273) (lf 1712273)) (node (lf 1466515) (lf 1026922976333447226) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 7969660049559096819724) (lf 1744981) (lf 1744981)) (node (lf 110621361574202983892762670) (lf 101166210383910) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 102814874558611) (lf 864793387331960843) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405471) (lf 1117002666804428872) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 7969714097152671875092) (lf 1810525) (lf 1810525)) (node (lf 1007723) (lf 972888582535184458) (lf 1007723) (lf 1007723))) (node (node (lf 10625756967207516209168) (lf 864776894657396764) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 98530627489893313900199942) (lf 128657088397396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806339) (lf 792716002353086486) (lf 6778806339) (lf 6778806339)) (lf 3326229))) (node (node (node (lf 1663115) (lf 3162443) (lf 1663115) (lf 1663115)) (node (lf 12685025421) (lf 1035937872303685672) (lf 12685025421) (lf 12685025421)) (node (lf 7449747535) (lf 134702523793446) (lf 7449747535) (lf 7449747535)) (node (lf 136904835899593) (lf 792721499911225376) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 8265042170506912530496) (lf 12819161239) (lf 12819161239)) (node (lf 1098999269854716052) (lf 7453178237092054122508) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 974899) (lf 1071950177185071146) (lf 974899) (lf 974899))) (node (node (lf 88521223397525) (lf 13422362631) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 9372062992111659581512) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 999900282278887444) (lf 14832803997) (lf 14832803997)) (node (lf 1153055660864929980) (lf 1071961172301348926) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1335331) (lf 7527136358968959959068) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 15435874390) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139264549) (lf 7453340372176197894166) (lf 57731139264549) (lf 57731139264549)) (lf 3490077)))) (node (node (node (node (lf 548875) (lf 3309867) (lf 548875) (lf 548875)) (node (lf 2751766533) (lf 9371864809538799108124) (lf 2751766533) (lf 2751766533)) (node (lf 1663051) (lf 9372063007504822370404) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 8560226081394077073430) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385055) (lf 3490135) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 1026943867054456872) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 134704670638148) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407546245291) (lf 999887084515262496) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1252047976952643590) (lf 3506559) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 11585104749883086422042) (lf 123158187999296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526963769417) (lf 891813890684928012) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007269) (lf 7674737344151785357360) (lf 2007269) (lf 2007269))) (node (node (lf 6375612447) (lf 1144030862041055243) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 125358016593996) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 8781650059574266019860) (lf 1843297) (lf 1843297)) (node (lf 1157564758855778496) (lf 8191291226307494019142) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 126455515504802) (lf 8412724189696705167388) (lf 126455515504802) (lf 126455515504802)) (node (lf 51132727140427) (lf 134702523645972) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407143526567) (lf 7305676349792728727578) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731789) (lf 3539297) (lf 2214731789) (lf 2214731789)) (node (lf 1369129474381430800) (lf 9371810782835944980538) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8265082710607389065360) (lf 5682263784414951669772) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 15906726117) (lf 828753601907441700) (lf 15906726117) (lf 15906726117))) (node (node (lf 1515681) (lf 1053928081825431559) (lf 1515681) (lf 1515681)) (node (lf 1564735) (lf 9150503904843137646664) (lf 1564735) (lf 1564735)) (node (lf 14967087307) (lf 8560289126291302236172) (lf 14967087307) (lf 14967087307)) (node (lf 1693419988264484952) (lf 114361557975108) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14966841503) (lf 1144039658134208523) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 1144030862041071700) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490593) (lf 8560009908611962896406) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244301) (lf 8781695132953935151192) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187973) (lf 3178821) (lf 1187973) (lf 1187973)) (node (lf 129204361715875) (lf 954865381221548072) (lf 129204361715875) (lf 129204361715875)) (node (lf 121510062301325) (lf 134702523744288) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500755017) (lf 7969885237237047148570) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (node (lf 20669939732) (lf 123157785346106) (lf 20669939732) (lf 20669939732)) (node (lf 51133264076821) (lf 5903633720499123699724) (lf 51133264076821) (lf 51133264076821)) (node (lf 140203773485263) (lf 972878685722574886) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12550660251) (lf 102260353220619) (lf 12550660251) (lf 12550660251)) (node (lf 17114341567) (lf 123158724870216) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 828753600833699860) (lf 6241820749) (lf 6241820749)) (node (lf 893021) (lf 972891881070067792) (lf 893021) (lf 893021))) (node (node (lf 12953329823) (lf 1008892084880736284) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768159698950) (lf 139652204838996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106993846205060452603936802) (lf 8560081966206000955414) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3277079))) (node (node (node (lf 9887797105876965343236) (lf 3391821) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 846773498378748044) (lf 1026932871938015272) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 6375989319) (lf 134702523875376) (lf 6375989319) (lf 6375989319)) (node (lf 1117020816129425608) (lf 8781442900588476366880) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5704425491) (lf 3473785) (lf 5704425491) (lf 5704425491)) (node (lf 855785096216887446) (lf 8633995066380284166208) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106488855) (lf 7674566187574735667212) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 8560199070791429079082) (lf 811091) (lf 811091))) (node (node (lf 103914386186381) (lf 112155958018059) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926222913568) (lf 8486457149184428113996) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701911) (lf 7969849205141493235732) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544902529086) (lf 7969903271426765963326) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6644080675) (lf 105563585773596) (lf 6644080675) (lf 6644080675)) (node (lf 57730333745223) (lf 1144042956669141078) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930162274341) (lf 8560145016600784257046) (lf 59930162274341) (lf 59930162274341)) (lf 3244321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 8486457122796149047324) (lf 15369281699) (lf 15369281699)) (node (lf 12175328513094792527882) (lf 9372063008604333998182) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108203214782563847118798918) (lf 8781623039076013375510) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187979) (lf 3277145) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 15301640232) (lf 16040468655) (lf 16040468655)) (node (lf 12396576851988690042896) (lf 1103503967784779846) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131407411765419) (lf 7969885240535582031904) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302679) (lf 837755296490422283) (lf 1302679) (lf 1302679)) (node (lf 102816351084699) (lf 9150611986836148224064) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449987481672) (lf 1044936278015803404) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 8121147495) (lf 7969903263730184568880) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112407) (lf 125353654517846) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 128656551526476) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 7674539171474529533974) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227907) (lf 8781623065464292442182) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3162431) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 9371954881531346681884) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 1103509461987557396) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 8191120065332397817882) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 3457381) (lf 5436088337) (lf 5436088337)) (node (lf 105564995960976) (lf 8633995063081749282874) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229187940496) (lf 6272559594774731063308) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941733) (lf 972878685588357156) (lf 1941733) (lf 1941733))) (node (node (lf 972878685320429716) (lf 1116978478823964700) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 69823350956079) (lf 8634031099575349706824) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967005339) (lf 7010438369321756573716) (lf 14967005339) (lf 14967005339)) (node (lf 141303956300009) (lf 130854232637508) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 35736342732817) (lf 15704612970) (lf 35736342732817) (lf 35736342732817)) (node (lf 97926090784102505085681668) (lf 9150593983432754987092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8302034753247350751392) (lf 828753600967917590) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211535))) (node (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 11879669901) (lf 1116994970222805032) (lf 11879669901) (lf 11879669901)) (node (lf 1062963875027697804) (lf 1103500666699710496) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66527500738601) (lf 8191327230915257237530) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5570224147) (lf 3309935) (lf 5570224147) (lf 5570224147)) (node (lf 12416606375) (lf 9371972912422530613306) (lf 12416606375) (lf 12416606375)) (node (lf 12544200349672429731860) (lf 7453160222693544607756) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144045712696983758) (lf 7010555475006696325162) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 18143888236565) (lf 1144016568389681163) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 125357748158536) (lf 12819325087) (lf 12819325087)) (node (lf 1843421) (lf 7010555462912068419604) (lf 1843421) (lf 1843421)) (node (lf 2105565) (lf 999917876880851032) (lf 2105565) (lf 2105565))) (node (node (lf 15100813469) (lf 1144000075715117084) (lf 15100813469) (lf 15100813469)) (node (lf 127007486173379) (lf 1053965465221333078) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369789603) (lf 891813891356016662) (lf 15369789603) (lf 15369789603)) (lf 3195163))) (node (node (node (lf 13758505101) (lf 3244369) (lf 13758505101) (lf 13758505101)) (node (lf 1062952877562298508) (lf 116554004594728) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14027448519) (lf 134703463465030) (lf 14027448519) (lf 14027448519)) (node (lf 61030211084387) (lf 936849888300892192) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 10182981046450943836164) (lf 3219847) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974287171734) (lf 954868679890862144) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103367511405016791359471638) (lf 828753600296828940) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023669) (lf 909828291610361904) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682637) (lf 13691347020) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197744817) (lf 9371900864724097204300) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825364418591) (lf 1071938082557165588) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 8560262132181328658494) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11476967587) (lf 900805693153017884) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098593321028) (lf 9150612004428334268512) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 13134568224772871192612) (lf 936831191234412566) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 9371900838335818137628) (lf 56627600613411) (lf 56627600613411)) (node (lf 129206375243971) (lf 139654620758136) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608643271) (lf 828750302701420570) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302667) (lf 3211615) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 1144040757645852712) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 1103509466014089296) (lf 114912858317001) (lf 114912858317001)) (node (lf 1071986469458493610) (lf 8191291205416773091360) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12416458903) (lf 918820095219302428) (lf 12416458903) (lf 12416458903)) (node (lf 846779546229620890) (lf 9371999937318829768768) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136903762026697) (lf 1071933684510654476) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986798679) (lf 891817192172601406) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805829783) (lf 1026943867054456839) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 139651667968076) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517664) (lf 6493974572352735019030) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3318163) (lf 8560262138778398425162) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1220741) (lf 3309887) (lf 1220741) (lf 1220741)) (node (lf 10994520702000933650442) (lf 8634112140179386712092) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928820162573) (lf 134700241289238) (lf 59928820162573) (lf 59928820162573)) (node (lf 8781695141208057757862) (lf 936849887898239002) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456909) (lf 3424615) (lf 11879456909) (lf 11879456909)) (node (lf 417811) (lf 8412670162993851039802) (lf 417811) (lf 417811)) (node (lf 14295916739) (lf 666609715228344332) (lf 14295916739) (lf 14295916739)) (node (lf 61030076833871) (lf 8560181053094384680996) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10404224882845061103626) (lf 327687) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11732696719620923834398) (lf 1008916274136924232) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 122060556353690) (lf 828750302298767380) (lf 122060556353690) (lf 122060556353690)) (node (lf 9445854497302812229816) (lf 999907981276201030) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10625612834976808796176) (lf 17046683659) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681115943860034904068) (lf 9150611997831264501844) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9445746396616225063072) (lf 7969759134248457289750) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3326223))) (node (node (node (lf 614411) (lf 3260743) (lf 614411) (lf 614411)) (node (lf 15906201765) (lf 12885426216) (lf 15906201765) (lf 15906201765)) (node (lf 1695823) (lf 1103490771363348516) (lf 1695823) (lf 1695823)) (node (lf 13282128667113555558440) (lf 6494019613846566944800) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14161191059) (lf 3391859) (lf 14161191059) (lf 14161191059)) (node (lf 16577405095) (lf 136351925076026) (lf 16577405095) (lf 16577405095)) (node (lf 1098999269854716114) (lf 6125012663782550487052) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144045712428351662) (lf 972878685991010346) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10478164982626875818004) (lf 12885426187) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 17114325167) (lf 128656283091016) (lf 17114325167) (lf 17114325167)) (node (lf 15101305045) (lf 855785094202769428) (lf 15101305045) (lf 15101305045)) (node (lf 2007229) (lf 1071978769453793374) (lf 2007229) (lf 2007229))) (node (node (lf 15100813457) (lf 8264979100320919928860) (lf 15100813457) (lf 15100813457)) (node (lf 126457663258823) (lf 1035953265466703958) (lf 126457663258823) (lf 126457663258823)) (node (lf 15772442819) (lf 1044936278686892054) (lf 15772442819) (lf 15772442819)) (lf 3375389))) (node (node (node (lf 13758603405) (lf 3391829) (lf 13758603405) (lf 13758603405)) (node (lf 3288719399) (lf 14227767336) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 134704671424600) (lf 14966972619) (lf 14966972619)) (node (lf 61030076604459) (lf 855771894694527008) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10537312389) (lf 3441021) (lf 10537312389) (lf 10537312389)) (node (lf 2039993) (lf 9371900858127027437632) (lf 2039993) (lf 2039993)) (node (lf 48934106603593) (lf 8781415867995595816972) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023651) (lf 1044936280431722544) (lf 2023651) (lf 2023651))) (node (node (lf 8117414157133615939732) (lf 116554004594699) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197630113) (lf 1117004865827684428) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321423) (lf 7674755343157132083220) (lf 15101321423) (lf 15101321423)) (node (lf 1153061708849987774) (lf 999917870841004100) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12013854883) (lf 7822338307344378200092) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906183) (lf 136354475212896) (lf 128107668906183) (lf 128107668906183)) (node (lf 1099008067021611234) (lf 7453376400973216923670) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3260711))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 8633995046589074866204) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 128658162139236) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 8781559988681230073878) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 3359063) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 126450683002920) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 1103500668712976446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 109412288176132714901618730) (lf 891800691847757856) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 1116998268757917760) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287332425) (lf 7969786150348663422988) (lf 53332287332425) (lf 53332287332425)) (node (lf 1728691) (lf 936845484885573680) (lf 1728691) (lf 1728691))) (node (node (lf 2214846491) (lf 14228217940) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 123158993305676) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114587343) (lf 8560262109091584475156) (lf 17114587343) (lf 17114587343)) (node (lf 17249018081) (lf 8560199086184591867974) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 10469687324) (lf 11745419427) (lf 11745419427)) (node (lf 8634004080183119200394) (lf 1103472078591655956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805324288167) (lf 828753601236353050) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695919) (lf 3440993) (lf 1695919) (lf 1695919)) (node (lf 35737416572945) (lf 7527136375461634375738) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556881) (lf 1103509466953613406) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315742797) (lf 8781623044573571514400) (lf 7315742797) (lf 7315742797))) (node (node (lf 1515669) (lf 1008892084880637963) (lf 1515669) (lf 1515669)) (node (lf 1581245) (lf 8265060189303468556360) (lf 1581245) (lf 1581245)) (node (lf 16711950553) (lf 8191291194421656813580) (lf 16711950553) (lf 16711950553)) (node (lf 2089207) (lf 1071961177267748926) (lf 2089207) (lf 2089207))) (node (node (lf 14966579355) (lf 15301640203) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 1053958868151484500) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179345) (lf 7674566193072293806102) (lf 123710025179345) (lf 123710025179345)) (node (lf 3383707) (lf 8781650092559614853200) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3506497) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 139648446742556) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 1103509462121775126) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755045) (lf 8191210137324945391642) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 3391851) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1053944574500323386) (lf 12550824099) (lf 12550824099)) (node (lf 51132995625029) (lf 8191020978444014092300) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773485287) (lf 891813892429758502) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10537361555) (lf 918836583665713163) (lf 10537361555) (lf 10537361555)) (node (lf 140200686117051) (lf 1144024264971305032) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321749) (lf 8781370836397368541204) (lf 6510321749) (lf 6510321749)) (node (lf 1007675) (lf 999910180299456586) (lf 1007675) (lf 1007675))) (node (node (lf 10805829789) (lf 918820090991149084) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 9150639019429028773972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181492323) (lf 7305703369191469744150) (lf 7181492323) (lf 7181492323)) (lf 3162391))) (node (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (node (lf 15906250893) (lf 13422362664) (lf 15906250893) (lf 15906250893)) (node (lf 5302214727) (lf 101166210834470) (lf 5302214727) (lf 5302214727)) (node (lf 1117020816129425608) (lf 7305703374689027883040) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454247) (lf 109964048269376) (lf 16577454247) (lf 16577454247)) (node (lf 48934106587207) (lf 6493974566855176880140) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007715) (lf 7674737340853250474026) (lf 1007715) (lf 1007715))) (node (node (lf 88521223397517) (lf 13422362635) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 954875276960628812) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832738461) (lf 1044936278552674324) (lf 14832738461) (lf 14832738461)) (node (lf 2089087) (lf 7674737351848366751806) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 7822284264148849655836) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 1144040757645852758) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930430971973) (lf 7674701301061115166742) (lf 59930430971973) (lf 59930430971973)) (lf 3522845)))) (node (node (node (node (lf 286739) (lf 3326251) (lf 286739) (lf 286739)) (node (lf 6778331173) (lf 954848888681562140) (lf 6778331173) (lf 6778331173)) (node (lf 12175202411205714526218) (lf 128658296356966) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61029808365639) (lf 8781587010278994346006) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 647199) (lf 3178841) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 15033172008) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395921) (lf 134705744511044) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307900137643) (lf 1044923081460056096) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1252047977422446598) (lf 3539327) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 105015911276715) (lf 9150593972437638709312) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210438565960) (lf 909828289194442764) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2007253) (lf 7969885249331675054128) (lf 2007253) (lf 2007253))) (node (node (lf 2080595991) (lf 123151745466379) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 9150611993433217990732) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051161) (lf 8781695095570539806740) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162371) (lf 8560226107782356140102) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 8634085118581622439964) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162635) (lf 134700107071508) (lf 59928820162635) (lf 59928820162635)) (node (lf 127008828350631) (lf 7453250302382673575962) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 3342691) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 109963645616186) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 941365585509941392) (lf 5903624713299868942348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 15906726093) (lf 828759099465662500) (lf 15906726093) (lf 15906726093))) (node (node (lf 1777825) (lf 10469212167) (lf 1777825) (lf 1777825)) (node (lf 35738356244527) (lf 954873077937373256) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967087259) (lf 5903633724897170210836) (lf 14967087259) (lf 14967087259)) (node (lf 206716307161192) (lf 118759604551748) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1318945) (lf 15435874315) (lf 1318945) (lf 1318945)) (node (lf 55530236715013) (lf 8412724220483030745172) (lf 55530236715013) (lf 55530236715013)) (node (lf 123709890961617) (lf 8781370837496880168982) (lf 123709890961617) (lf 123709890961617)) (lf 3260685))) (node (node (node (lf 1646725) (lf 3195205) (lf 1646725) (lf 1646725)) (node (lf 129205167022243) (lf 1008908577555300392) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323533) (lf 134700912377888) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500754985) (lf 8781541976481743814682) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1543675923) (lf 3342701) (lf 1543675923) (lf 1543675923)) (node (lf 169328146415636) (lf 8634103149472806371386) (lf 169328146415636) (lf 169328146415636)) (node (lf 48933972254741) (lf 6493929530858903093260) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773485231) (lf 999900283486847014) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12550627475) (lf 1026922976333217803) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117039) (lf 9150593976835685220424) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241820701) (lf 6494019607249497178132) (lf 6241820701) (lf 6241820701)) (node (lf 208915397443676) (lf 999913478834339920) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 15100813471) (lf 1053928081825529884) (lf 15100813471) (lf 15100813471)) (node (lf 113812943986883) (lf 9372062998708729348180) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504023779) (lf 8781442895090918227990) (lf 15504023779) (lf 15504023779)) (lf 3293463))) (node (node (node (lf 9887797112474236461066) (lf 3490125) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1062952877965000868) (lf 13690830888) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 7449731143) (lf 134701986119728) (lf 7449731143) (lf 7449731143)) (node (lf 136355080093896) (lf 101165807730720) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1946329093) (lf 3506553) (lf 1946329093) (lf 1946329093)) (node (lf 1107989974287270054) (lf 112163071557696) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232641372183) (lf 8191075021639542636556) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 8781623050071129653290) (lf 811059) (lf 811059))) (node (node (lf 121506572230797) (lf 1008918473160097803) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 8634031101774372962380) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690001951) (lf 8781505944386189901844) (lf 53332690001951) (lf 53332690001951)) (node (lf 14093884496544902398014) (lf 7969930293024530235454) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 16643981398) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134568226422340206660) (lf 8781505945485701529622) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3277089)))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 8634031075386093895708) (lf 15369281669) (lf 15369281669)) (node (lf 13893214411) (lf 136355146301546) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798886) (lf 8560289131788860375062) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302673) (lf 3342681) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1117018059967332392) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 1103509465343000646) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 129207851638955) (lf 8560181050895361425440) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1237141) (lf 864776894657298443) (lf 1237141) (lf 1237141)) (node (lf 855787295844221098) (lf 9371972915721065496640) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709622493385) (lf 891789696731480076) (lf 123709622493385) (lf 123709622493385)) (node (lf 8121147479) (lf 7969930285327948841008) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375596055) (lf 704523) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 9150639015030982262860) (lf 14161600707) (lf 14161600707)) (node (lf 53332555800657) (lf 7969687076654419230742) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260675) (lf 8781650087062056714310) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3211583) (lf 4630683653) (lf 4630683653)) (node (lf 1333122667058085924) (lf 8486529180390187106332) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 51132727140421) (lf 1103469879702585366) (lf 51132727140421) (lf 51132727140421)) (node (lf 135805189808295) (lf 8781415875692177211418) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 3506533) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 112162668904506) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 6493920523659648335884) (lf 1728595) (lf 1728595)) (node (lf 1941709) (lf 1044936279626416164) (lf 1941709) (lf 1941709))) (node (node (lf 1269787) (lf 1144000075715018763) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 116561655005256) (lf 69823350956063) (lf 69823350956063)) (node (lf 14966939803) (lf 8559964871516177481748) (lf 14966939803) (lf 14966939803)) (node (lf 136904835801273) (lf 909835988728627270) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 53328528777233) (lf 16643981319) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681079912863791333380) (lf 9371954912317672259668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191840) (lf 6494019608349008805910) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244303))) (node (node (node (lf 106507) (lf 3162439) (lf 106507) (lf 106507)) (node (lf 15906250923) (lf 918839882200645672) (lf 15906250923) (lf 15906250923)) (node (lf 8707854109071898132620) (lf 1103503965234642976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 57731139051561) (lf 828752502127362080) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (node (lf 12819308711) (lf 126456320278586) (lf 12819308711) (lf 12819308711)) (node (lf 12544182333624451366932) (lf 7674521151578461880332) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1144045712696983726) (lf 7305703380186586021930) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 18143888236557) (lf 954868679756480523) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325179) (lf 9150611991234194735176) (lf 17114325179) (lf 17114325179)) (node (lf 1810645) (lf 792714902841458708) (lf 1810645) (lf 1810645)) (node (lf 2105533) (lf 1044953873154637912) (lf 2105533) (lf 2105533))) (node (node (lf 106113677893777) (lf 7084387479601361141788) (lf 106113677893777) (lf 106113677893777)) (node (lf 113263121064130) (lf 15033172054) (lf 113263121064130) (lf 113263121064130)) (node (lf 15772475619) (lf 936849887629803542) (lf 15772475619) (lf 15772475619)) (lf 3244315))) (node (node (node (lf 10537246853) (lf 3260753) (lf 10537246853) (lf 10537246853)) (node (lf 1062952877964951692) (lf 1008922871206674472) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14966989007) (lf 108864000188486) (lf 14966989007) (lf 14966989007)) (node (lf 61030211084363) (lf 972878685319921696) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10537312403) (lf 3375485) (lf 10537312403) (lf 10537312403)) (node (lf 1107989973884518550) (lf 8634031095177303195712) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038939215052822) (lf 6494019602851450667020) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007267) (lf 936849889374634032) (lf 2007267) (lf 2007267))) (node (node (lf 103914386137229) (lf 1144026463994478599) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171377) (lf 1026932871938097228) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913153249393488019486) (lf 7674737328758622568468) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 140203773386943) (lf 8781623061066245931070) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013838499) (lf 8265042150715703230492) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013063) (lf 9371972933313251541088) (lf 119311039013063) (lf 119311039013063)) (node (lf 13134568226422339960868) (lf 972859988790247446) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3162407)))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 1204363) (lf 1204363)) (node (lf 10846892702916925472774) (lf 1008892084881113116) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15772262603) (lf 1103463281961631756) (lf 15772262603) (lf 15772262603)) (node (lf 128108608643239) (lf 7010483408616565243930) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433739) (lf 3277151) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 15704342568) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 1103503968992739416) (lf 123709085573325) (lf 123709085573325)) (node (lf 1062978719843958954) (lf 8560226086891635212320) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14563942551) (lf 954848888546885639) (lf 14563942551) (lf 14563942551)) (node (lf 855786745484361882) (lf 136352327729216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 7674737324360576057356) (lf 14564368585) (lf 14564368585)) (node (lf 17114800375) (lf 936853188446388286) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819112095) (lf 15033171975) (lf 12819112095) (lf 12819112095)) (node (lf 1017928978064261315) (lf 9372062994310682837068) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 12986944728738600452128) (lf 828750302432985110) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326211) (lf 8191327260602071187536) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 10994736874783047434250) (lf 126454307012636) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928551661581) (lf 1103490770423824406) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076843046387410583718) (lf 972878684917268506) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940557) (lf 3457383) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 8634031091878768312378) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 7305577262904345001996) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291535) (lf 828755801064947750) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 87421711769747) (lf 327691) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732696719070832476190) (lf 1026930672914841672) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122060556288154) (lf 720657308803399700) (lf 122060556288154) (lf 122060556288154)) (node (lf 9187586568371679461560) (lf 1044943977549987910) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10625756950164884652048) (lf 17046790270) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 9371972926716181774420) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 8781415873493153955862) (lf 1859683) (lf 1859683)) (lf 3178773))) (node (node (node (lf 1155211) (lf 3293511) (lf 1155211) (lf 1155211)) (node (lf 15906201741) (lf 1116998268757737512) (lf 15906201741) (lf 15906201741)) (node (lf 5436465227) (lf 1103496268921569316) (lf 5436465227) (lf 5436465227)) (node (lf 136904835916005) (lf 8781415878990712094752) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 3424627) (lf 10403111059) (lf 10403111059)) (node (lf 12819259559) (lf 139650460008506) (lf 12819259559) (lf 12819259559)) (node (lf 9003002018649834406036) (lf 6272586616372495335436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007735) (lf 999900283755282474) (lf 1007735) (lf 1007735))) (node (node (lf 10478164982626875817996) (lf 1144019866924613643) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17114325151) (lf 9150639012831959007304) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 101165002424340) (lf 15101305037) (lf 15101305037)) (node (lf 1941725) (lf 1071984267011932264) (lf 1941725) (lf 1941725))) (node (node (lf 15101075617) (lf 8412553052910864777244) (lf 15101075617) (lf 15101075617)) (node (lf 126457663250626) (lf 15301640278) (lf 126457663250626) (lf 126457663250626)) (node (lf 15772442787) (lf 1071957876451164182) (lf 15772442787) (lf 15772442787)) (lf 3391773))) (node (node (node (lf 7526974222789667537028) (lf 3424597) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 1117009263874179112) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 118759604838488) (lf 16040714443) (lf 16040714443)) (node (lf 109412288176133265261609034) (lf 7305766425083811184672) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14295474325) (lf 3473789) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 1008911876090413120) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882133) (lf 828759097855049740) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023635) (lf 1071957878195994672) (lf 2023635) (lf 2023635))) (node (node (lf 8117414157133615939724) (lf 1026937269984591883) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7121298999747529801888) (lf 1144026463994560588) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114603743) (lf 8781559987581718446100) (lf 17114603743) (lf 17114603743)) (node (lf 1148553160883421374) (lf 1044953867785797700) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15235080355) (lf 918820091662532636) (lf 15235080355) (lf 15235080355)) (node (lf 14564270279) (lf 139653010145376) (lf 14564270279) (lf 14564270279)) (node (lf 9003074085041039229092) (lf 7674737329858134196246) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309863))))) (node (node (node (node (node (lf 155659) (lf 3195179) (lf 155659) (lf 155659)) (node (lf 2751766563) (lf 112160655638556) (lf 2751766563) (lf 2751766563)) (node (lf 15638143177) (lf 136354743648356) (lf 15638143177) (lf 15638143177)) (node (lf 61029942616135) (lf 7969930271034297679894) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385035) (lf 3408215) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 704552) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 134703462531140) (lf 1712209) (lf 1712209)) (node (lf 131407546245347) (lf 936836688792551456) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1252017190627065862) (lf 3408255) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11585104751532957909018) (lf 1144019866924793920) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526963769429) (lf 8781442889593360089100) (lf 66526963769429) (lf 66526963769429)) (node (lf 1108019663920054450) (lf 972874282441408560) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214846487) (lf 1117009265149542484) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 9150593979034708475980) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114587295) (lf 8781623037976501747732) (lf 17114587295) (lf 17114587295)) (node (lf 17249018049) (lf 8781560015069509140550) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 1116978477548617756) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1103473178103300116) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 828755800259641370) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 927837191354318986) (lf 3490145) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11215908654132681310224) (lf 8412580091001303466042) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709085524113) (lf 1103512766159634536) (lf 123709085524113) (lf 123709085524113)) (node (lf 7315693645) (lf 8560289137286418513952) (lf 7315693645) (lf 7315693645))) (node (node (lf 1777813) (lf 1026906483658555399) (lf 1777813) (lf 1777813)) (node (lf 12953559197) (lf 8412634141893413404744) (lf 12953559197) (lf 12953559197)) (node (lf 16711885001) (lf 8781587004781436207116) (lf 16711885001) (lf 16711885001)) (node (lf 2023655) (lf 108863999754308) (lf 2023655) (lf 2023655))) (node (node (lf 12819095703) (lf 15301959780) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 14227783764) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 7969714098252183502870) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178765) (lf 8560289168072744091736) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319495) (lf 3522881) (lf 319495) (lf 319495)) (node (lf 15771984035) (lf 864793387331960872) (lf 15771984035) (lf 15771984035)) (node (lf 121509793849485) (lf 1103472079396962336) (lf 121509793849485) (lf 121509793849485)) (node (lf 57731273498697) (lf 936833390257668122) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14027071633) (lf 3441003) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 12482953274) (lf 12550824083) (lf 12550824083)) (node (lf 51132995624981) (lf 8559955859918876213260) (lf 51132995624981) (lf 51132995624981)) (node (lf 131407411994831) (lf 909828290939273254) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12550643867) (lf 954865381221548043) (lf 12550643867) (lf 12550643867)) (node (lf 12953575599) (lf 8412724213885960978504) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 828752501322055700) (lf 6510321741) (lf 6510321741)) (node (lf 1007725) (lf 1044946176573243466) (lf 1007725) (lf 1007725))) (node (node (lf 106113677910173) (lf 954848888546983964) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821732469624815622) (lf 9371999948313946046548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6913024067) (lf 7674638250666331865110) (lf 6913024067) (lf 6913024067)) (lf 3211543))) (node (node (node (lf 9887580933094851559428) (lf 3244363) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12684927117) (lf 954875276826345512) (lf 12684927117) (lf 12684927117)) (node (lf 6375989323) (lf 134701315031078) (lf 6375989323) (lf 6375989323)) (node (lf 136355080093924) (lf 7969786161343779700768) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 16577454231) (lf 9150485886046581620800) (lf 16577454231) (lf 16577454231)) (node (lf 52232775721031) (lf 828750301761896460) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007699) (lf 8781541985277836836906) (lf 1007699) (lf 1007699))) (node (node (lf 86322065875085) (lf 13422911560) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 8265096220299510841420) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826911) (lf 1071957876316946452) (lf 1826911) (lf 1826911)) (node (lf 69826438225983) (lf 7969885257028256448574) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2885984291) (lf 8412580074508629049372) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 15704342614) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930430971941) (lf 7969849206241004863510) (lf 59930430971941) (lf 59930430971941)) (lf 3178785)))) (node (node (node (node (lf 548883) (lf 3178801) (lf 548883) (lf 548883)) (node (lf 6778298373) (lf 8265096193911231774748) (lf 6778298373) (lf 6778298373)) (node (lf 99740291179273090748661770) (lf 136354877866086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 56631493189671) (lf 8191327228716233981974) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 3211609) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 1117015860944044072) (lf 11879702695) (lf 11879702695)) (node (lf 53331750363153) (lf 1103496271203270726) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407411962059) (lf 1071944679626932256) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10256777031044682629126) (lf 85771235328007) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276699) (lf 8486529200181396406336) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900403601495457864) (lf 936849886958714892) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2023543) (lf 8191246178216592326704) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 125351037157383) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 9371972922318135263308) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 5903651740395191353366) (lf 53332690018385) (lf 53332690018385)) (node (lf 3187075) (lf 8781587036667273412678) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 123155772080156) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 1103490770289606676) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941383) (lf 7674611231267590848538) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957261) (lf 3391845) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 7822338323837052616762) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322190992) (lf 6051198665889813790732) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941739) (lf 101166076166180) (lf 1941739) (lf 1941739))) (node (node (lf 14564139169) (lf 10469212171) (lf 14564139169) (lf 14564139169)) (node (lf 35738356244511) (lf 8265096218100487585864) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832787659) (lf 6493929535256949604372) (lf 14832787659) (lf 14832787659)) (node (lf 206716307161176) (lf 122058139484228) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 53328528793629) (lf 15704342535) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042086981) (lf 8486511196778003169364) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 828752501456273430) (lf 141302345441489) (lf 141302345441489)) (lf 3326221))) (node (node (node (lf 1646737) (lf 3227973) (lf 1646737) (lf 1646737)) (node (lf 8633913991695749628042) (lf 1053944574500093992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970472298815690) (lf 1103490771094913056) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 57731273269289) (lf 7674755346455666966554) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812111379) (lf 3162479) (lf 1812111379) (lf 1812111379)) (node (lf 20669825044) (lf 125356808634426) (lf 20669825044) (lf 20669825044)) (node (lf 51132995510293) (lf 675616914483101708) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773452495) (lf 1044936279760633894) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6862900449933387776138) (lf 1053944574500093963) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200686117023) (lf 9371954905720602493000) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241755165) (lf 8781415872393642328084) (lf 6241755165) (lf 6241755165)) (node (lf 2105589) (lf 1044949475108126800) (lf 2105589) (lf 2105589))) (node (node (lf 10805813393) (lf 10469310492) (lf 10805813393) (lf 10805813393)) (node (lf 127007083520195) (lf 1026943867054456918) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772459235) (lf 855785094336987158) (lf 15772459235) (lf 15772459235)) (lf 3326231))) (node (node (node (lf 10537279629) (lf 3178833) (lf 10537279629) (lf 10537279629)) (node (lf 1062946280492531852) (lf 1117004865827602472) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 7449862223) (lf 1103500667773452336) (lf 7449862223) (lf 7449862223)) (node (lf 136355080077512) (lf 891813892027105312) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5704491029) (lf 3539321) (lf 5704491029) (lf 5704491029)) (node (lf 1107989974287270038) (lf 9150503900445091135552) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103367511432038939215151174) (lf 8781370831999322030092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 855785096081817648) (lf 679987) (lf 679987))) (node (node (lf 88521223348365) (lf 13690830855) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 116561923440716) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701903) (lf 891794094777991188) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304358953199) (lf 8191291221909447508030) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6644097059) (lf 9371810766343270563868) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874309) (lf 17046683734) (lf 57729796874309) (lf 57729796874309)) (node (lf 13134568226422340206628) (lf 891795194289618966) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3293473)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 116558702215196) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206509478091) (lf 139653681234026) (lf 129206509478091) (lf 129206509478091)) (node (lf 108203214755541699262988326) (lf 8781650060673777647638) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433745) (lf 3342685) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1144039658134208552) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 1103500669920936016) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1071986469458690250) (lf 8781541979780278698016) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14563860629) (lf 900805692213133323) (lf 14563860629) (lf 14563860629)) (node (lf 855787295844221082) (lf 126456722931776) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904298930389) (lf 972854491232108556) (lf 136904298930389) (lf 136904298930389)) (node (lf 8523800679) (lf 8191327243009885143088) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375858207) (lf 1138774) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 9371999943915899535436) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 8191048005539336503318) (lf 53332287299617) (lf 53332287299617)) (node (lf 3285391) (lf 8781695123058330501190) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3244351) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 125354795368476) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1103472078725873686) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266394310) (lf 7305703371390492999706) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187981) (lf 3539301) (lf 1187981) (lf 1187981)) (node (lf 483379) (lf 9371864826031473524794) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 828743704692031500) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1071957877390688292) (lf 1957999) (lf 1957999))) (node (node (lf 10404098780955983101962) (lf 116553870016519) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823216705567) (lf 9150539933640156676168) (lf 69823216705567) (lf 69823216705567)) (node (lf 14161633435) (lf 828747003763834900) (lf 14161633435) (lf 14161633435)) (node (lf 9445854497302812360920) (lf 936857586492899398) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 53330676293661) (lf 16643981323) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681115941660810297348) (lf 8634103163766457532500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005126304) (lf 7010528442413815775254) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260687))) (node (node (node (lf 221195) (lf 3211591) (lf 221195) (lf 221195)) (node (lf 12684976293) (lf 954868679756480552) (lf 12684976293) (lf 12684976293)) (node (lf 1062970472097464460) (lf 1103509462792863776) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 66527500509225) (lf 7969732118148251156512) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 16577454265) (lf 128655343566906) (lf 16577454265) (lf 16577454265)) (node (lf 12544200348022960848916) (lf 8559964867118130970636) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1076488969238724782) (lf 7969786166841337839658) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 15944730714125) (lf 1008911876090232843) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 9371972920119112007752) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810637) (lf 7305703368091958116372) (lf 1810637) (lf 1810637)) (node (lf 2007277) (lf 1071975470918910040) (lf 2007277) (lf 2007277))) (node (node (lf 123705863938193) (lf 7527109337371195686940) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177416278210) (lf 1117015860944044118) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15504007363) (lf 972878684648833046) (lf 15504007363) (lf 15504007363)) (lf 3277083))) (node (node (node (lf 112710479093893) (lf 3293521) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 1026937269984591912) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 134704134553680) (lf 16040730831) (lf 16040730831)) (node (lf 61030211084331) (lf 999900283084193824) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 14295408787) (lf 3391869) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 116561118134336) (lf 1581241) (lf 1581241)) (node (lf 1777753) (lf 828755799320117260) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 972878686393663536) (lf 2007251) (lf 2007251))) (node (node (lf 6936696433977169445004) (lf 1144026463994478603) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557105825) (lf 1053954470104973388) (lf 106115557105825) (lf 106115557105825)) (node (lf 12913288357932668928030) (lf 7969885233938512265236) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 1153061708850118878) (lf 1071965570347876420) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 15235063971) (lf 109961632350236) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035271) (lf 126458870415456) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474425509) (lf 1044917583901917206) (lf 128108474425509) (lf 128108474425509)) (lf 3211559)))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1026906483659030556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198019) (lf 1103472078054785036) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777095) (lf 7305631313796454940698) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695883) (lf 3318163) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 16643981352) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 999917872787210328) (lf 123709085573321) (lf 123709085573321)) (node (lf 1071985919098699946) (lf 8781587015776552484896) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1515671) (lf 954848888546885643) (lf 1515671) (lf 1515671)) (node (lf 12953559227) (lf 139650862661696) (lf 12953559227) (lf 12953559227)) (node (lf 16711885013) (lf 7969885229540465754124) (lf 16711885013) (lf 16711885013)) (node (lf 16712130791) (lf 972881985465417790) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966595743) (lf 15033171979) (lf 14966595743) (lf 14966595743)) (node (lf 55530236715075) (lf 1008922871206690900) (lf 55530236715075) (lf 55530236715075)) (node (lf 12986944727638820388896) (lf 7010483406417541988374) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3350935) (lf 8560262142076933308496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380318601226) (lf 128653330300956) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 100344827939109294114947140) (lf 1103496267982045206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 1044936278955327514) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1319057) (lf 3228009) (lf 1319057) (lf 1319057)) (node (lf 1532083) (lf 116560715481146) (lf 1532083) (lf 1532083)) (node (lf 1728707) (lf 7453151215494289850380) (lf 1728707) (lf 1728707)) (node (lf 13503516619794991923246) (lf 828759099599880230) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102815008792731) (lf 1138728) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575611) (lf 1053952271081717832) (lf 12953575611) (lf 12953575611)) (node (lf 120960373571738) (lf 7305631310497920057364) (lf 120960373571738) (lf 120960373571738)) (node (lf 9445854496202495295672) (lf 1071965575314260038) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10625756967207516225564) (lf 1144050654123114616) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 56630687899719) (lf 126458065109076) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040483) (lf 828759098526138390) (lf 6913040483) (lf 6913040483)) (lf 3195157))) (node (node (node (lf 1269899) (lf 3342663) (lf 1269899) (lf 1269899)) (node (lf 11879620749) (lf 954873077803057192) (lf 11879620749) (lf 11879620749)) (node (lf 5436465223) (lf 1103500666968145956) (lf 5436465223) (lf 5436465223)) (node (lf 128108608659657) (lf 828759099197227040) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161207443) (lf 3506547) (lf 14161207443) (lf 14161207443)) (node (lf 12819259543) (lf 9372062984415078187066) (lf 12819259543) (lf 12819259543)) (node (lf 1098997070630109332) (lf 828747003226963980) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 974947) (lf 1044936280029069354) (lf 974947) (lf 974947))) (node (node (lf 10478164980977407000588) (lf 954873077803057159) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9371810785588751483038) (lf 136352864600136) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101304989) (lf 891813891221798932) (lf 15101304989) (lf 15101304989)) (node (lf 1941693) (lf 891817184522174526) (lf 1941693) (lf 1941693))) (node (node (lf 123708011454609) (lf 8633913981795782049820) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 1117018059967332438) (lf 1646665) (lf 1646665)) (node (lf 8634112179769926238370) (lf 855766397136388118) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440925))) (node (node (node (lf 139275) (lf 3473749) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 1144030862041055272) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 134705074077790) (lf 14966972615) (lf 14966972615)) (node (lf 109412288176133265261609002) (lf 7674701306558673305632) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14295408773) (lf 3506557) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 1026926274868330560) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 7010555458514021908492) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023603) (lf 7674701315354766327856) (lf 2023603) (lf 2023603))) (node (node (lf 8117414155484147122316) (lf 1053958868151468043) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545776) (lf 8412724216084984234060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321375) (lf 7969930269934786052116) (lf 15101321375) (lf 15101321375)) (node (lf 17249067257) (lf 1071975465952673860) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013887651) (lf 8265060165114212745244) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 9372063005305799114848) (lf 15638012103) (lf 15638012103)) (node (lf 1099005867797004452) (lf 7969885235038023893014) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p37766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138a26fc70d09bd136e38684da89c31c3427047398e121ce239ec7090e791cee384873a829f017c0a74ff387263fca896c03d1fb541c60619070a2571e043b15129853e424a893c6b10ec544962e8839c82f3176c014417782f21d840bb51238d6a09b27dfc789064a3efa3e4c80911c21f2485f50cf8d6a113a85fc18f008e42fa41bd067106d413e0cf85889077227c41d4385850e011c0c790cf070a413a890c7530ec20dfa3fcc287031e0c04827833d070b1fe4470883686fb0e143aa837c90d320f443450a78f4e1f4647887d08ffb004c85387fc820f0334083511f81820a3c88b511d84e6446e05d82b2a233032488bc2f70565445602f81a52201444e1068fc4a22307c410b510f82220392886c2f70701442e01e8050a1a30f7c24b47b781464342048c7b70121442608f82f4a20f148c2dd510587fe0142881c0c908e6029a880c0c921ff11d405350fda10201aa87dc293056543e60e883868f630d8c0dd478f81221e3c3d850d781a2063486b50f7884e12b23dcc0910f72227c46987670d8143d685a81c0a1e70e3c86d50f18502413a877c0c921d543b642b886591e62192875c061051a029a874c0bb21c9439e54c8a9d0d722a82872c28f014d046e17a811b05d9438e04c82b2a1c311f436c50df853e1b6286ec2990db11eee3dd8090a1b719ec20950d98ece0cf241cc0910f6e234441c8338a1af13b408750d58f620242869c30106794146828821ea1a3028436c48db91f2236c37850cf86020ce2866c3630559432e2c98496a1930d84159504b8122412c0e050618026024483087909017227c40550c38b26118486150c790de125a427c8e1109d43160f9827090bf20f442f5081a10202423d9c7b301213f660488fd90921430e04884971fb33f643d850c1a1520daa85fc0d1020d08ee180823aa17b0a441af50b3814242ca85dc059047542e61988364a16f241c414c8f9105142d683387eaa167025415950b1818a0aca857c879107a1eba856c28f056542ae0ee85baa153239c421479f8f3e21e2853c89f0f31429639690a38e9a239447c88f69007235c40150a18966166a84fc7110e59239e47488e6a13b1ee4048509b911622a4485487b91f221ea815c2b70595209e81588268edb1c642b5876ca1330adc164509788ee1b62481c905120640e284ac0d1021d424e23b80a6a11f0adc8474807847a02448308806900b23c4402509191c21fe240bc045020d043e0228091102e043a847c2c9203e0c1a846c905104d422e1649089a06e1cb2408c80710220aa23d4c8f30f51421e82682a89f8f1bc43a68fc711b11e963d2876ca10b23cc4035077808e41da841c18502aa024403490818f6223c43d3507f815a0aa283ec85f0f3f02443cf87ba8f6b1ed4048507b81220f143da885991c2216283cc7fd113e217283bc1ed043d41d61c784ed079541ce0688796a0e300f47f1506f8f5220464798810a0db018c835c471014d41a640b80908f2f1e5c048506791c21f2240bc7c911c21ed23cbc7970f6d1f5e1fc86368f371e6c40b47c591e21f123e5c8d10fad1e5e3cb87cb020d41960c68106a0c7197c10b47d391e61f4a42ac8f110a9418647987b2a0bf0dc41af505d8fce06f282dc1bb0122412e82587e6a0b31f2c46887faa0af1fa43dfc8f30f7d41563cd87fca0a7241c462c8f9118941463fe80910f361ee2827c1ed04394136048880f209723c43d850498536411e0f8822aa08b1c443b590439f6a1caa3d2c9030f4a23d647a874c9f6f1c447db504181460d7a81fc70d0ac2136a80fd01f104d40f60fd81fd0e0d40ee0388458a0731c448115017a02e209a81bc8e5103b23e440e47a191ce1e844218364a06b0a841b2478f8f1e21bc249503383560d7c818c0a50b11409e3a6859d204e23da817c7210e121e1c17c873a8f47229c3d1884506cd40b60fb8028a0571e9441f502990f6409e47c88a2a04b06dc1b350238e821db240fc81f06ce1e8442150219206407e482881aa03b0b2c7fac74d1fea207a46ec8dd0de1406e3ef887d91d221f280cc71d0ef1405e48288e2910b2414442501591d2207a809c6ad0aae107422750118b3212ce47388e9114912a625480990965403e38585fb0eba136a806c77f0e71402e27d9009896e13420fac1f503e60c6a803cad50c9a294239fc7850e7d1fd615487f511e2203a802c321063520ce4788832a0071c1c31683dca0031e0c7ffc3250ec53ff642d8ffb91a21f2a311c3d70c36188c3834ff9813e00a27fbc74d11623fd647488fa83ef07d40fb87069fe711e41ea4ff186422b6a7f7c483014d3fb62ae84549fd71e1c39f4fe98e3e1cf27f3c45d0929226647888989fcb157422c4fe3880a01427f0c7090e3a1cea7efc5a91fbb11d42584fdb818201427ecc8f110dd3f5e14986da8b4f169c2d087629fa311cc7e84fd588e60fe41eb4fd388e60fe41ea4fd187f212c27e7c74d06ca23dc47c88409f9b1ad437b8fcb8aca0ca43b14fc98aca1d8a7e3c90511e93f1639685ef1f872394457c8f9115d3f0637b8fbf8d6a3ef62ae87629f77036c071817a9f73127c25380a69f6f1cb43b58fb591c63ece48289029f5f3ebc7d8cbb109fa2f527d7c5010a0e2e9a7d6c4bb097a00a2586c72f15c71b8c1644ae195c214042818ae295c32b842858afc95cf2c1458684ff15cd) (ReplayFast.packedGroup 6 0x12ba905c7e502bd482644088d8a40f155427152058d4646da901c87b115e17b437584d08887152c1d78442a40312e427051ff86620c228fec55700f647ee0a3817ea3f315ac280859aa39f1c448e751f79196230c34151f58e0217ea415c82b202a40aa8f9c2492009479627e91e509a547c62e78696a3df07641c051ed8aae107429c51e78ab2479a8f5c7e311b147a643d856b114616628f3c1470a75479644088ed0e5d478e43e84d2a3c31c4439751df852e0d7a8eec84d10e1449e2ab870b224d476e08084e0a3b3174c2e88028a36715248d951d78a0e134c073818108b206b4243859ea3ab12e429c51d38dfa14e28e8c3210ec5075e85483668393075c0e480a6a39f13dc39751cd81de057a8e5c4fd2369472646188caa38f0cac1b351c5a11a1f6a8e1c2490d3147063a686dd0e5d46fe47a82b7211a0c2a8ded0a30e5546ee1248314a3730adc18551b780b601648d551b5a1461cba8d9c05700aa46c60db815ca35f06b41c051ad91ce1cba8d5c5c10d0546a6023885d10b241543da8009043d469e02d8469115139162ab853e837706ec8a780669b2f365c0c691a69b2f365c6c881951c89365e0c9818f032e365a8d3c191031e37a28d2c7a910ad33fe13f828b19fd468e0cf80c721fd237602284ed11ba3ff408451a1805a0114055919f020e1f143d3519f82b2019a19cc27d06c60ce28cec70b042d466e2ea8696907309f41b18838a33302b4219803100d5465e2af8180a32b00e403e519388ee1b5a8c8c1a101ba053a8c7c6b508ad463630386be8b73148c2d9c5b90ea616ca8c5c067229e06f28c4cfeb0e7e07828c3c193102d461606b819902c6053a8c1c0af006210e403551438d56450a8c0c14f01c614e28bfc03d080e01428bec187019a13ac084850f112a1f3a0bcc5dd02f145ee23a85888c53009406c80db07ba18a43178706a2f3158c3b15177872e0e54383437786f60ddc3b1517588ea100c25851738b1612c28b8c0c9056545be23088a8a2db069c053516b90f2125a8b4c6ad0d39459e2e785faa2cb0d7c8afc32322bd458e2038132a2c315843b1515f857e0c6a1a1c343014d440614881ab220145760d59146a2b71b6c36c91598baa1a728abc597092145561c583c2a253069c8945153804a0f528a8c1bd00d2453e3d487e8a29b152c3a6514b843e00441e2513d890644f216fc2e705be1c1a8a4c47f07b9451e14f8feea28b11fc1ed51438b9e1a728a0c7c10f5544fe23f83d4a27b1dd4865513b8fa204da89cc5f70e0d44de15b8304a26b10e40344fe381863f8a899c47307a944c62cb81bca25f042482c8222a1fb0424879cffb0f29436e23984aa84cf09a41338762a16b164427481bd216a042286ac27b0c121fd410f50cd89da042282ec8a920b908462f48210a1970a7c36d508f899a03ca841c60507b941e6305907587160f12828c4cd15ed09be357826c84d709bc3af826a8ee70a7c3b9835ea08b1dd42c445f39fee17ca7f0c7ab20ce205a7dbc6af04e12b9e3a68ae1908e0d9a482c463092524063bf8fe0902309e40f38811047923fe46c88a70b3123f61ff910a85e7419c83242eb85d61bfc17948fba0f20f1247cc05521f923de02390508f4b1d043d248f38156420a3fcc0470ff108ee02c823a91e3118486548e984fa4332470c05b21b5237e02d90f291bb119c83a48d78e823eda46acae115cd041e0c3810691a71d1484748cf8e824112342c7430d091a063a186808d071d0c341467f8e8619fa33ec7430cf90876023821c80d70154035423d80b208f209bc057026d04ee02b813a878f01241e343c580920f12033c05500cd103e02d840e878701241e143cb80920f2a1e4c049079104e602b81388447011c111421f808e087a110c04704410426022810882170114085410d808a0432206c05b0819104602d841080d30154034406d80aa01b2209c05b08251da63a08768860b1d14182430b8e8a0c2a184c74506110c1e3a283068ed71d043b5423f80b208fa466c8e911b922ee47488ba911323a444448b191d222c2464c8f9119921ae47c886a8fbb23e43ee479391c21e4a45fc8e1117d224647088908fe723843f947c191c21f02454c8f121a91e36478878c90c723c4467484991e2218a423c849108d20c64248830904b212441247e590921f92453c8a9114d222e454888a910322a4440486d915221b23f1c8a90fc5230e46b88c8917b235c45e486191ae2182459c8d71165225e482889691732414461483d920a22e2354c83d0d51172e41e85ca8aa320f42a848a1907a235244fc83d1141225641e889490f320f443c4853907a214a3cec89f0f39234644f88d29183227c460489d91a22272449c8d111251fb646887ec8f2323cc3c8484d91e621323a6c9010e99236647f874c919b23dc3a648cb91fa1d32456c8fb0e991bc646f86f0912f236437846a9919a1aa23cec8cb0d51172e45685ca8aa3225c2a840138f3a004a3ccc79900251e563ca80128f271e4c00947918f22004a3c6c78d002543c602390f0a0cb034402290648edb1d043b6500d8e12403239fc7090e7d3fa63848fe89fd71c247f54fd181863f427efc0c71fbd17f638585fc884b018c212424f80c2093a39bc7090e6d137638684dc80fb017403e45fb8e1617ea301c70b0c0517fe38585fe8c031c2c30044e38e1a)) (q (ReplayFast.packedGroup 6 0x4ea60d29216a74f176401450438e22410c3b453a5871a10a420653098c3e4c229d1c03707de17a41da46d58d5a176c20d86968da71b4c05286d4a7430924136539f83a20c9c3c18380a73b1bec37a8701207a4e6e147822aa733015c02484e7032241f498953978d4e17b29cac7130b7e4bcc39653938d4e3f129c8c5bf0c8a1cb447288af11b61d1c2f6530f8c224c3a9c7c56503014e360b2807ca71721ec451859ea7131da47da872ea2a300b48a8449590f212529c3c7a10e614e1625892718b5a49c29c1c1870162043a938c5af0ec5202e85d880b24e106ee05581baa7033ff41e54fe1805a03340c38fe126f54dfe7ad8f450cf63b72866c195219905c60b88762a6fb155c22a537b82b202ac03453798f821f52853c035214d45460ac9150a28300b40559140a6ef17ec9bac70109c14dce7fd810ca6e317342fd536f91d61cc29b6c575113e1f3a26ac87b09a91e7e3cf8494a6d7209416753698e2a1cba9b3c72d206e0b2a9b2c1ed11ed41de1409076a6c7240c84f437586ea45c29b0c4b924314d7e38e8736a6bb061c0e0535b828e0afc18b52b3a56640aa9acc6e305954d5e42d88591ff61ed40038108a6ab170435185eea6a717342fe53518cde19b42e6860091e7015c479534f90ca1fda31fc81d059d18ee31f86fb0c754d360c38ca8a697002c1e5514182b245029a4c4b90aaa13829a3c56109c14d163888768a687107434b5341850e41a299fc6b500f6116299ec33120714cee1c7840ca12b063484a533991ca4cde40e82c8a66b083484c52b7a56e1cc28a0c069228203ca999c87b11464cc62a2859aa05340a426c500d8e3a4032991c32326454cbe3599000a5a31c8417c92d0a65b1acc3b1532ba55a0b22994c663042d4c9e79d86111eb54c96423890ca4530ca491453238ab2051c0bd5321903a0b2a98fd01511494c7618f8382a63715643b153198b9a18f219cc18906714c5e15f930586420c5a853c0af0322055c89a90a726094c562ac8180a6270e2c1f183c2a6230794987c289043d4c3600d8021004e3eb426f530b88ba10a4433c40d0766213c433530989020f5a983c6c70baa18da982c0cf02ae04da981c7250ef13f261918fc8a1b3065c14590d8a60306340688108a5ff0e6c38352fd8502088a97dc0b700a14be6021860083af075c39852f788fa1a3c1cd8424a52f1e0438987150e1e265c5f185530afa1dec3bb832b06b60d741aa86b70d9e1b1456380a717ce4be43a5929709722e9c2a6854b25ed4a5e37186df0a7614e409a840b060e4a5c33e52f98aa61c5497c86a516f212940ed85b6a5f31b8c36e86df0e9a23d441888b9060e19f409a840b0a794bde5bc8a25094a4b960e492e4a45b0c7c91652f58456007c05352f391ca22bc2f652f1863e1d8a977c7230eed4b8e35392e29fff1e247ff52ed8e4219a439b42cd8dda0b32975c3ab25d317042f652e78dc21b8c95052e58abe16da94cc72506964a62971c3a90ca217b2970c7110e554b7e1d59202a43b151490e52dd883a115a96dc5cd258d4b662e782430d314b5e19486b500f609c296ac519240d4566031806122b14b4e38f92d18f0e1ce2967c8ad202a0b22966c50b0a9246d2965c88509e14b26292873aa58f197c2fd493381de24ca962c06300be156429e52c3a58633542148ccea58710bc2198df2a48f491c2cd52c183ba0e1a95fc88109a14af62a591b4a577159422a52b98d6e1daa69bcd3b1a6e055465b52a58aa64a9295bc8e5103a40aa95ac2cb25672094477872ea563017400a8061003e085c13952af8a2a136a956c8b310414a8e193805d00be4a8a905d20b0e993fd67fa9098a5572394954c81d21314a9e2e085eea54b018c02f857d0a794a8e2af81d902f94a6e031805f0aaa4a6a950c4d3253f0b2c94ec82511054a6e25c853ea5331e0c3bd5297918620b294ac8cb116617b2949c8c30cfd4a46138809d01260aca947c015003e085a946d1c90cfd4a2e3a288c8a513194c49f5287a25a0e1a942c4b108a94a0e15b901ca50307441c0527f80ba017c2af927d83a605f293dc8cd1211478e8f188aca4f348242685277852a07e41155275851e411a939c6df0dd613ba0ffc1ff04021c1a938c05904f24272937c32900f949b62c4926b812a12ba934c0c9095d499e30883c8a4cb163c2bc4e8ba4ca163c2cb8e8aa4cb3dec2c98e88a4c71c5c3b55261818a497e0ce80a6a4bb031492dc19f014d496624083daa4af11cc25643038e8a0c0c46d4b0d9a2600b46b2484386ce2104421881d11ce2c3292ac65116b1494e325864516a5240e48188e29f873f0c3965251a48a029c02f831aa49f10bc2148cbaa49b21a4009524b8cf62042924c67b081d1f2e3e587ad00d1491e45388d8a11f00d4847524580c20a5c05352438d5a1a62920c0cd01a232aa91fc7810eed48f62eb923b8e4e1c1a91cc27903ce08f291bc46d0c0e0f1291ac0a5013208ac919c01900a141a60c39069021948c633f832b046e0c52917d015108548b619f922b857e0c52914c56500f60602913d227070d46be19591aea44f44042dd52258b7e17ba911c4b709f2134a90ec4b7243948862b5876d0b36487e453890aa43b13e43b684d310fa242290dc7870ec548662ad84daa42f035c0a75215a3ea136a909c4b9207d484625c84daa41f120c36d520d817a) (q (ReplayFast.packedGroup 6 0x4044970431d857e0c727e1c6a31f864ba2a7fc2a129b953f6a68905329dd4afe97488b5a57e22d281dc565207553ee7fb92e8a9f3234442e54f783a20602571c82515c553d635383af24f153ce0d68842a9e31c4c8da54ef8d721c5c3b44bd989fa2f62a76c23704e553ae37986f50c6d4a7e94f84d89183230442e54e98ad61da2a73c3bf0c96140ca73544d896e5132a73c72f11d6539645e8612a38f06b48e354218b8a1ae4a105035865640d2a3ad4751759538e95682cea85f229c44588810e3212dc2b5942ea9c30afc39382f0a83715aca0d54df8a6e1c1aa67c323028e533aa6ec1ad06d5536e32892eaa9b31c743bb54ad8e2652b2a6bc1dd0b694f562ac832327a94bfe1cc92fea6d74dac3a654d5863e486aa69c4fd0a0e2f3aa68c5c50d7219f2a67c53b299b1bdc3b154cb863e0afc19f8316a993141ca63c0ef289d2d9e4ff8b6713f6151c5074b678a92153c5b349ff8a9615142a689fea98b010403e54c39432153c5b849e595d2153c4f254c18a022832a5fc1b715cd52f6283944ea97711c42d8544fa5ce513a514c7110e2a28a21b4c7e5108e06dc1909005062a04d419591b106d201941508270a9731a943518b8c960f1c5458345df8736177a81bd0370e5552de07792e7292552d6260814d0a7552ce1069224a96311c421254af80ca09d2a56c6450e5952ae1068a78a953208c41288810e9a1b9c26b54a786aa1c943bd53e7a7ce135a999c56b2666488aa39d47317e5529615f923ca94715ac92354a1872611e42124ae195c224329e6d3cd0ef5527e35188c8a93b13f450e549b86a60c52a4cc7430b821a8ca4bcff70bdd52569f289a4a92750c439754919f5a136aa47d0370e61523607b910e8967166c259872aa3b715848ed51ad8e2246b2a45c325243552268c285b497a7142c2818bd2a90f1dfc9f75485a6a2180a9eec71527b9520e146824ea9030a5c0d1835ea8ff04d48dc547d8a0e475c398547b81ce0b2a251c4a3014d51e60d68366a8ef1c243c28762a183430439754758a022e828d5c6a3235551ce27c8bdea8e30714053546f81ce04d40bf546d827e05f2a32c35528c9475e2b288e511da21ec45391d6a8d71e0497754698f061ddaa33c0ef28c15196392877ca03f407c89b54638e8a4a0a80bc331213e405c89b5461a05640dc84f545f8e461902a2ec39b0bf5080610081f30bf9503ea078908a8b7193453d545989fa142459f545789fa14245a054558a0e514e2848b4aa8a30814300544f8e5e4fa6472881d10f64fa2a26d29d09a5512e06384b0a6734ce439854498e82501a9acc8c9115a239480a93590e59511e0db8160a88b03bc51e54438cba4dc2904d20909ad51061a982eea87f3bd472f85931df150f635c8b58a877072c17e8380a873149c20454378d722fdaa1ac6b9177d50ce280850b165950c631f88e4a85f134427783e10b3150b6917836aa85702d43c751138ca6444aa14c36b21521cb2a0ac4b72829509e00d8216a3cb12dc8f25425856209d290dc7092435508e8dc901f213150861df8612a83f171435c8684a83b0cc45634ad186622b42a0dc76d243e4cc2a0cc3ab2015505e44088ed25c14e2e27c80ef036e4e2c911541581de479638a91e4a82720941655411842a18026adcd5b1ace1d9c6b1540f91ce427aa06ca4301de2f22a05d015059550260cc80a6a80f2324472909ea0d3011483451f78e8647da469c33111a550163a088c911ca4b82a01c5050a0e2d52a00c7111f894ffe14682b2a7fb239439553fb81de4fe626c929d059d4fde0db815aa7eb07e414a824ea7e703bc0db8d3aa7e30fdc3208666a7df1c743bd53ed836e2c725a1c5050a0e13e45a153dfa7be28fa9f5c1f3042d4f7e3518a3698ab4f7c2c7859718a94f963a186a327c9350e6a18d7f0b26360a9f4c4d327cf1bbc16551bf8e8a46fa9f2c5c123ed482e077920aa7c71d0438891b4a7c3428c39853df98a6164c64e53dd8a0246d28c5c0ab231542d60c590b4a73311ac9cc53958c8a4e528a8c0ab22a14c2e1c6930a855b02d4156526d88ea49b2932c46124c923760ca88dca1a70a0c869518d88da4632314c4810c51435611890d4a28f01748a353a18d5e4e829edc02f00d54f660c8813aa5d71a8c97552dd8aae4b72933c46d24cd49563229254a26b02bc89a5261852249828cfc02d233d47f619191fc84770a0c11d48f1816623c2474c0b111d1237e23288dea55f156c95753d78ab24f5a9d2c45d27494dee016937aa67f159499f52d98d5e4b62911c545244549be05e926e820f01140835105818244129e3c783278d47c635591f0a73b18749ce535f8efe4d7a97dc03925f540663bf9018a36f1abc8db53d7828e14f29eac14727a714ec382831aa7a3015c02c91b8a36f46dc4d853cf88fe029a8e4c4830532029a8dbc7430d421acc4d291c9236d4f3637f8314a797138407382cea7930afc17653618a2a4d829e3c34b26054f160118017042d4f0e2e786ab0bf94f0638282f0a77f0e2c1e352fd83da4bf29dec7810ef54eee0218102a7733d1c7ae867b1dbd4ede9db8c050d4e2e4a9dbc6a50d462e2a9dac55b09b9304e38d87150e32304a9d9c7270b9a18da9d8c0c10565494e077921c96a32d549298b50a28f02dc8a353af8072101497d53ad83ca0a1c10e5195816e46529d5c4b90a75) (ReplayFast.packedGroup 6 0xa40a19560a21f050c609c0f5221d2f966098be491ff15ac47f562d856e58b2b1cc0fd25a958de28c8f908417082c84c4ad98e8a1d0c56c563589761382b19c05f00c20c6ab18c75503013dee7bd8f60ac5f06ac18b562d86620c1a524ca490a96292ab15d17b0a7958a62a2859e9ef73dec3b38f7eabbf0514aef56278b1214f2b12c28d05261a6278acf151ccd44d60189134ac471c0c2fd56218ba21802b0fc5910ece163c74f561d8212001c454561b819a0422b0cc297049d585e33d823cac2b1c0430050fb8b9e43eab09c32b103f207c1645611853608aa09ec13d02f6066c072560f86620d9a810d02121313dc620c844e9d433a847b883631e2d58362ac960c9e3f3c7c7a987671ead583626081452c1a55fc29f560d8ab2579429d8425028a3fe2b05c1410a7558263939607ac021c1ab02c2f101be1c1ab01c097012a0d7ab00c2c12c0143ee87d8698ac030b0c01455ff88ea12aaafec29d04553ed63888fb4a7131c449c455fb8a8e122c2cf55f9828a14faab5c141038a05ea5b1c567281d2d3e5b18b4f2ad557de0938176abeb426456052bb80f64aea5ffc70505d92d8e5b18bcd0a0a2ffa5a7c5090a0e2d3aaf9c1d30b6557c678f8ef706c639d2182c331060957be0d482eaabdb2d842458b9aabd7157ca3b55e981b2036c3835471839e51c2af3c565231d57962ac8538abc70bec17655dda556427a87dc6af21f6577435783290e16578ca21878b2635578e2e786af0d3a11f436d8215042657742e786af0d3a11f403180a10ab2108c01481450982162429d55e180de05f2aefc4c10a75577635785cf0d3a1c2c194855f0ec643ec10a82132bb95456396909f2a292f963898be4abbb157c031842300520514260853b0b5603d40bd50fb865209cc136806f21f54af627e92bca7a70ca42e786af04921a64aed81470ab24f4c18c829f0eea06ac8b2540fa81e4d12402c8050fcd576e124922c86870d041a155d98d5e575e2af8ffeabab0ca403782b104e1574e8f393d72ba312fc212545983a65162ae7d11314f5516625085b89667516459985031749573638895cb8e2a2fbaae3c2372b8d57260a3853eab8f102c34155c58cde18daae1c5b10b7616040e4467d8b8219f2323c647181d5706328865314c956fe3a08743178d2cae1d78b2aab7b1c6484d876896570eac59555bb83a616eaadcc4a1220d55561ab9555062956de252849d014d56d607e95b38ac61382a95d52b0bdd4e9e2eb93a6a137426c27855b181661e3a8d6c76d235a2422965d2cb11c54f2e80a93caab5f051ca6555ada15e1242ad5c0b5092556a642487a6a6df22cc9b7480b84f2202aad3c2370d6e19faad2c3232a814e3e048889d0ae901de03b938ea86f50dc5fe55a3826a05eaad0c8652749567e2e0867eaad30bec39d54fb8e8653ea995c4a32ad2029a953d32b254d4a4e46585c1252548be91782ca8947126c251559da2ee0f727dac72f1f6a1daaacdcfb325715666205844ea3d31efc42b500b8a0a47a4805559789162b92acac5052b2713e45a0559189162cd2ac7c5670656521a93cc3a724f1563617d8738ab170b5418a55898d6217eaac3c2fb0e795616ab2853eab0702642c455819192241c3b44c198e821d0c60c557f88f61092abec3a7201555ee2a58b84aaf3151c5b7557783ce1e4c40490ba8f1b1e3442583b4aaeb17342ff5573886e16628e5c715239555c62b3877aa0234044397556f8dc249e291dc70b0b9a48ea597cb230a8e2cbaaacd1c1104a5564164556d8dd20b22a8cc5650d625462ab5cbb50a162ce2ab4c415089d4a1602e80630126027c942543380be55825a1cb4d168650ccab454539f3e3a8c2c98fa697670b1418a4b4d9766514c5a64bb3973e2ecc2818b2e969b2d3427d8bd6aad32ea427f8b36aacf11ec23e94d8aa3b158ca8e556588f61622ab1c19d02f5558618b831900c20b12aafc05f00c20c627b7d55f1ede165c741555f8b22163c73f4f158b263c527b6ce811eda164c7b842c5858a0b1c014555d80be01740bf555b8ba6080a8e0c8ef2381556637486e32369555e05e84b0aa3b12e4a8e555585321de2aa9c0f320ae06f2aa8c783068a1deaaa7c70b058a174c38355258ac65492839c04520e5498e2458b5aa463171435c923124c5553632e873caa97158c07e95498a3a138aa7bc0fd29ed550e25a86ef2a85551e31e863909020f52aa2c6b125b5410e2b585012085550ea3d84e0aa4b147ca925541828e54fe15f8355062d54f615f8355062954ee2938fe8aa732324420836aaa6f15ac2cc533389f24ccaa9ac5cd0c8617faa99c6b10c0154c62a48547140953663bf94d8aa5f13dca92540ba8161b7437492b4aa5b3f1447286ed266d54ae371932aaa53039c27b9527a8621cc2a92c0fd09c5548e073851f240d54863ef87e5202a1d3437482caa7ef15249fb551f8a02142c59f551d81fa1382a8dc7270bb21c1aa8cc07708b1545e2458598aa2b1c4c38a8be4a85306dca1455138e060c52908c5552421502e8da88ad0dc6502aa88c72f040a50c25e7c503179d543e15f83510629137628e84dcaa17542c2a38549140154362a789caaa172dfc2a78a2aaa1354245c4854f146554262a385491415541e2aa84b92a0b010c27050538d7253448299262aa071c2415f87210e0d1e863d0872caa03)))) (q (q (ReplayFast.packedGroup 6 0x4dea64cc4f718aa3264628574790aa212a64cc5910b2e3262aaec5bf252953ee35194faa8072eeca018bf2930f14244c34b47968e500c59849878a162eb2499c0e70eb21d6c384870d2aba24cc4c3574597aa074c0778a24ad3f2a1c3848bed0e16194c5ee4ba98e121c34266803507160edcb4f8ba914e616fc353871322255d0e0ed85baae8300d4b4f573f8eb21bdcb274c9389d613a464942ad816a0ab2b9ec72705e95cee35785d50d315ce610695dcae6f1584b61545da8ba1092af4c54d203945e6386832922f1523eaf48028a7fb039c81584f7291d4ea672293a90a71480e90193fcae6b1c1c16e8640ae67091480257318d8a18dab97c20d2a555cb636293c6869f120c1a7572b897247b2b94c6c529b15c9e20e93d6ae4b120c23d919aac5f0694b17572388be118c78857218eba1d7c0be548d89720afc0a6948cae3f1c342aa8762a13712dc38c876d0ad613e484d5553819a061caa9571d8ac65242a6fd4df06355c56357824906320c5438185350d39386e24190de99bf5c5470d8cde8feb02b43fa571b8d62180ab8cc0d701b614eab8bc75b0eb205eab8ac15919bd336e0ac815319b52ffe37e8bfeae2713acb2f5711831202cc3dd570f8da61b5c241877aae1b0a64127570b88e60f6a756cead1d6a3bec1168ece9d5b3ab4119822f1d7d3ab675682311d550d363c1834d0ef55c262b084e2ae0f16c406385b4ae0b1534464541d960650745f74d8d8c1618446c65703a2665c0600d805091f711b447d4ce7997632c465e846d03ca23ee1c583e311f5337e673815319bd5bfe1f184cd13e1386e0ab8e1aadf75bf4b7d8a9eadfb5bf4549864515315bf6326865318015bee6038649181d5be632a8c06a29f02ac0ac937b229e070a40ac7ed10295bde11582db20795bd60688136ade70c9c0be56f183460c448c0516ba2d61fc2b77c1f90c4208aa825c27d209536460c48d90addb025405184acadd7102c29c56e78ab65b9ab74c1a5029d5b9e28c85baadcb016402b8cdca09b118c2368d1c855b09fc82682aca1eb061c87a8816adc7214c3d756e1807a085c898c6b30bf53dbe05991309edb3dbc7b656df8b9a19742fe50ad818242b2b6ec47907260f7247bd1a9078a0046005801111ed5b6e14990e31fad5b669ce92750c01455e1f39156a9f353e435f56d788de118c2cc56998d565a62361c46f0d855b5620e8e44ada7154c2be853aada32ef428c8bf4a97715eca5d8538aa5b15348da552baa5a1b7ca95552daa5a1cb2b67c0ef0a9a513ab66c45d09255b2e3a89442a48f152492351ad8a0246b2a0bc4b709fa505c26956c98e261ae43b456c78e0214ec29f839b2afd49ee93d9022ad8b15d409b87d311355b0e356921aad83072cb5fc34906f95af62118538ad770bdc0e8837cad73148caf9520d888a4832290c7850a421cdab35c4fd2cd64782b5bd56101ba00a27ccc46708c211bc7cc56b58c22182479e56b3953a5ac63528a6c972b1a9c5ca506b8332017c063906a82e706640a7417182e605c23cac38d006e1e5282fc19d20bd5abe42f8012ad5b1cfc25853a388524e8aacec2d305b65672b55c19509d2586ab54c46b26255a9e22f84eb26255a9606190ff835643fab51c465071e0f0ab50c0cf030a04dab4fc38b07c65a7626683b2ad37100c06185a52bfd437634990dcad33173c34c567dacfa21029d5c55527555a5e28f8900ad2b149c4805693a0564a7694e9222aae30cacab856918e2a4acab47c6b325b55a362ea91c2ad17415411154bd8a8a52f2992d3252c1d5a260dc878ead0f151c4645685828e5a0e1918316ad0311b40f288faacff1a4c212567d90520c1a26ec56301fa1372b3dc0d3019a134a183c2b7060d59e628e9206acef12dc2774ff79fee4e5ab3ac54d09b159ce76284ed1d9959c628e9210acdf1d1415b8896acdb20743a282b7112e23242a19542acd72394b34c87b201146ee19091baaccf1acc9ba8600accb470c1249512a3871abc8e156638c6657f23fec1e50ffa4eb2a1dc78728750ab613f82aca1a7063c86955e780f6579a33ec6a30cf957262ac95c8ab3f1a8cacf56418d6a5042974c6a325d1451e0d59146a7430c849d053db815a4f6a96ec6ad25b9467e055919ea7df1dfc9f755df8ab2577a9abc6b32c812b663a08ad8a5931c843c282fb2591400e8bb9002a683011c9a04797808a1e5a41cc1891071114e022935688a3114c3ae8450acc313341db48fb8c2223ec987565f830e586a84ac057212950b6a16902aa43f166490f9022acbb0ac415780a6a84b1e042a99424acb7175c1ea53ef8e3a1ddc14f93eeacb31c8c3688778acaf4bec135565581de40aaabec54b2af9594e1208318a76b14649da525d882a14e21a7c29324b90d361a7834d014d535e28c94d6a84b15f42db522fa45e583a970c1b70a92166a72bcc150d4a2e62481c90325c136c613a8273055e093a6a4c06f284933c672b8d4919e246846d8565180ba018c22b564f80be018c29f500b8a8a402aa19c11105e14596191805f00c2026c04e9165286559362e885faac971c0c37d82eeac9300b40c481ba8c6318c43835647864e07648cb4b2f83560d7a592cb2f0a8a152c59256458e4e18f2b21c54727b9477e8ef819d034605f2b20c5d3042617f2b1fc0db02fd0806100824eac7b051407a817eac77) (q (ReplayFast.packedGroup 6 0x330ab77c27704f209ec13f8cb319625bbc664523784f6117c02480b5090611f46628cbf00b648dc656818b0f6a2164be897d387ce5f12be8d6a32f7b13b42738ca92f530484661523780b6117c02497d32fa221643da8195246d07ee0fc81f104d6330422f80492f9232b405997df064a09cc3ae818103f60dbc65b41fb83f232cc02c81fb03c6008c65c83152f7a0a0c0a787b32f5232aabf0c46319915f7e0fc81f12fbb42b413557db83f20814becc0c104d55f5e1ea809900a15f46b51923709d65f42beac0b5092d5f4e1f397d1825a330abdec18903265ef291bc11919510b6616c8cb69183181c65d977507ca48dc460865aaf9f0b5465b57cd871a32ea9b2c05926c95f2e65697c9825632dabe3c231045a331c657918d20e233028c6c61108da02d465b81310256330c65697af07ce463443957c599865f0e0988cb6a2b702c40c590d48db306ac23a80c3248a0a7c3ba915d00c64a24663840522b612b435686d8af7f5efc65990770ffe228435f867b2f8314d465f57bf88fe06ac9228311017e32b40c38ca9232214b469b57bd9952046465650d584625ef400490d4af7b09ec0239086af7732b40c2818b198a14d465557b99f5e2a7aad5cff3197d463642c95ab07890aae8c697b9016a09fc15557b9af7208c465b8cb102560b54656836319715ee68c6827f016a0aa2ad5c38b1975463630383e904fe02d422f8813101e206442c886310f248dc1e4918d0d8256ac24b8389071e15ac3388427197e55fc66257b7823e32dabdac611071611b41e54d37865201bc0c04b1399be34da568cad11625582e6d2858f1b5127b657c80ef13d935ee2ac960a98b7316c6bd84331981316e21c8429197d30de62f8c3718b65e9c61257b3871648dab31c4812cc544463859110acc7598c319802707b95ec60c384eb02195ebe22f859707ce125abd6c01b07ad5eae0668796af030164bc057a9a10a08eabd3c4eb00655e9601f8102af4710a4b66867b2ea321c4432840ead9b10a4b664c9380662a0e385870915065d4427e8bf3041a2a3a541c70b0e121c3427c8501186929de53b8a9509fa2a0a621c4eb09ce310a61ec4e9006530be61e8c91185e324c01957a189020f7259ec4fd16795e7e8578492af3b043c229979b801e0f0a0e6c1cd0b655e660e685b4af2f02f422595feaf2b589c053579381c2053abc8c5e916615636390958caf1f0bec17557718a9a153c5b54fc78bc63f1a95ec71525794a26bc7929b2ee24a24b57898512e626cc2a586a52f264a944de9791132d5e4e4b989b30d4a1d0c94d89850a9626849ee8996af2313f49f1578f8aae1ad4b28578d896e13f426955e981de57a2bc5c6b10ac25942bc4c55f22555e1e2ad851509c54a264d392892ee15e1631c96faaf07018c02e8450ac4f027c04d806300be589abc0c2830f2d58ce18f9632aeff1abc8ac4fcb8d6a3f2aa5fc549297d5df68ad869aa45f0adc917577b8d625942bbcc2bf2c655dde030805f057e4012bbaccaf0bd232eabb9c5530a7d5dc632189b90e42024c00a80510a4e561abb7c06100be0d5418e576d82aa06f2bb5c85907895da604f809b0b115d9e030805f06395d9618f8318ae631c8c2ea9730aec70acc13557618ca60834a18909ea6eb15849ba9532a8271d0c352854f119122de9748fc3116e1b8ca09575f804a12fc72296e9add214e2baec32104a60a4418d81a3014d5d6e3a5972f8ca65cbabacc5490a8a2842babc1d12eab03f49145561864255841228bb2aea712e490c85af1ee15586014814d2ac15d1620a857b0a71276e2a3854f13b55c4e12482c7029a4012b57c06100c6450aa08c6b328215a7e124832127424e7613980bb00f94cde2e982132a650c4e189870681d30aec07482caa1e749dc9ce8698991f15244644c89875e4ba262ec47d2195315e20b869698a304741774c4f915e25e699b86ed0be100ce4bc80330e122fb2019c0330a0e5d12626c6a72a5531268728638988f03340854c359776083453e4c23947208344e94c1f841a27425d4c6ed059125e63868ba680675a7c01984cd191a00cc2668c4d078e10146388c89023e30ecb2f818720ce03bc3f58f6e878f1c2c384866e806700cc385870d14e608345d0403380665a7c61a83c718c2316408f8c37019a597c3e387cf0f7e22544bc92fb183e00b40ac80f292f30f7c202850d0b2e31721e3d69f187e0f7c4bc8c81023e3114b2f87c70f9e213442f88950a1a165c64d83f9191a32541c58ba9078d25e661f870b007a085c0f981e320e2308c4bc4c3f8e1600f410b81f30eb61d5c97d912d04e125e61ef8979023e31c463b8c730b2e117c2869313173f215444649798e1a25e44bd8b9f0b2e32246478c3f006a0e2c06690f32e2530d63858c4b18ae311c08f9071007a30d46288217008a03340f181f3189201646118c4f189a00d4b53838b2d5d308e3ad875707fe441497d827080675a7c27b87590e9e162c2dd80331846315c8388c469847030cbaa910b25f6014462c8c1f0056047c05581592aa630da019c4f70eb21d3c2dd858b2d3e1c2c38480332ea65d5497d866f1902308c08f80ab02b2554c6225755ad3e0f7c202850d1902223408f87c52cbe3112ba9c70b0e12315c202866eaea31c2c3868bad041a29d2ba7c1d90b695d3642583b6ae9709ec10f57498f52) (ReplayFast.packedGroup 6 0x30c65e8cc9221632bc11988c094c711d40618087198e4a240538cbd21ca0a4c6588d8d0c76060c531512f818611d41ba8cbd2f9232b40439071195e44bc65a97ed1976029c872910107160f8c1498cb1197233240c496812f6e32a42758fd8a25f41c4061847506ea32f40438cbb07160f8c8978cbf00c6029c65b96ef2f9232b405882a1023e32a40c384eb248211b4664829904d5490622983c2a25f0dd465e8cbb07c65bbcbe48cad0162016c2328cb7023e32a40c384eb2f390dd689f801b06ea331c7f190bf8036441465a97c9195a02c41c98cbf1976330462d845d2f86330c2cb83ed1f7f124444ed5a110e10dd689f839319760dd42288c5b19820fbc5944375a27e030cb8042d9810e09dc13f819bafd632d20c1c22f046232bc8968cb4810f021c1ba8cc1196e04c466183ed1975021e1ba8cc1010e117465f889d197a060c661819987fa3fca0c1c3751982021c2308cc5035632e40d48ca9033e32b40d2924120f2165c89790f4810f0dd46608183033232b40438cb9034e068c0d58ca924823314be18cc309d204240cd87ce810f0dd466090791f7e021c0cc8cad05b232c40238183050e02443f690bf195206a46628593038244be04a80a106c20d8c1598cb4a17f0b64658804706ea330483c808703060a1c3da9091044600343cb408786ea330483c889d197a0b6465880a300b6015c0438cbf19560e4c0d081a3034a32a465c8cc5225e13a41ea83fd1985066e43c88f083330dd4660907905b232c40c1819b0332067485f8ca8a0f302ccbe54fbf8c0a227465e837519825f24656907907fe0ff46638cbb1986165c7df889d197a5b741ba8cc105b232c40238183197e316c1c6849110e621bc42788a927460a0413d9265995e32cc1288cb4a0f3227465e80a307b53efe02d9380913b3efc654889d024241e288fc3e122a941e61ba8cc11f7e32a40cd8cad035233142c98cc30b660f9c2738b3a913b0dd4660845f1f7e32a40d08cab00ae060c16c8cb1008e066c65680b3034e32e41438091113a1ed442c81a9198a028c05083df20f2330c27392650792499c3b286050db6332285fccb91956490414397faa0f30f7c2038cc720f232ea7dfd7c52f96447c1bac2d919620254be48cad06ea331c7df822f196e32bc098910b023e330c1fc90bf195232f442d8ffb2f613efebe48cad2f86330c9a087cf2f6e32a4bd88cbd07f23efa9a0c85f1f7e42fe1ba8cc705b232c41ef840307f2330c65e8cbb0c164efc27384eb287633127dfc09522160dd466397752dda5c6c5494375af9232b416c8cb1183a3efc65a827b01620dd27dfc40501460254050917109623efcb764375880a42fc66293ad2682015c0038cab0342068c6548375300d42fe85f943b835232a285fc1a5195606ac65c82d9196242fc1bad05906e94eb6235980119790dd665c82d9196241c465781e5080a02849d68223045a181465b8cb506ea45c4a1d866ca6830b646588047030602447fd97b719524d0466281ab034a32e485f8caaa6835f2465682d91962601c92081a3197260149a0580783060424c02c4e92f89600e0988cc2b00311bc2338cc9197e0e4c98457fd83fe093a9c0d6dd197d0f5e05897ca85b30b64be197c9195a0f5c09982d505ee32e488b8cb506c6296a1ebc3d72fc544663e7885f07910f5e1eb8605300218843138cc9197a11b465d97c9195a0284c018cc1080a4e0465c97fd016232dc88c8cb4b00711b41c580b307c25ff41e28cb910b6068c0d58ffb248243346625801844e331c88b8cb5046632bcbf9c03d042e1734b70511fafe633021ebc0950142411c1158caf0032009c02883d7198e08cc65b911f19690f5ebe48cad080e0f5c2028cc3197632f466097b11ffa5a9a2bcc4e72d5215e444e885aafff13b41e457fd83060a2c23697f909da33140d28cab24825fee02b8796aff3114c83480592fef002c65983cb0c0a49dabfad7cf19715fce05997b12f5e21e43e7511781820a3c88b8cb699cf5f2465680b3077a0f7c2038cc31976339cbd796a5871602cc22f804910e621e442c83c50c0a49dc6598059050a5fc43dd48c199760e2c46053818536030cbe48cad030e5fb402896a519760064662838b045613b4302938102193f561fc97011fa943c687887ff10be13ac9df512f8326011400487b5021e424400682228013001c004912eafe3061c65481892fdf0b8c65c4fd99976030c0288fd9197a5ed49b9d37310b53f6601e8caf045a32d465b80c1025632b41178cc700363f647e98cc09fb33f64ad5561d90e621bc833961c9fb3117402d80b307fe014465d924f00364c2466483d71962011c1448cb70262047c6618ca90b2e0fb40c38fd887af0ffc313923507ad5fb600a806301264a2465f8cc700a2101466083ff219232f2bf5c0c1014d5fa60c4827d11515f9e02c82830f6943be13d8281196a43bc65957e587263f4abefc04f22b95f4605a83e110e65b32864d7d321925f7c65a50c981660e3c22e80c1249e5f4466290c90312061c0c28cb9195232ac090805f198645748ab8cc910e621641e2861105c632c2864d24f01825f14059804908ba016c2cb915710de21d445487ed04ee43240e057d1a49e02cc22e8593092221cc42c97d0afbf5f7c0c397e3af6e32a2befd6ef0092016c22e80b3115221bcbe180b32f5e))) (q (ReplayFast.packedGroup 6 0xb9eb7783d70c860b9c66484052f6e32a4be48cad0db233142378187197a13b42298cbb2f6a5fe4658465b88fa196a673d7c9195a165cbd448dd830e13ac920483788be0f8483a4695af9232b422f8483198a5f4c2c997d4855732f46588695195e48dc66482ab198e339c7ec469584f6012483c845b01324634664847d090632fc662805b071e5f4c34a88f70f6a182c42c8cc70786139c8bf8cc28d2b062cbe5462f996a0f5c2408479199232fc11581f103f232bc6598233249515e62e7860085cf030c17343f78b2215e2173ccc7196e0b9c65a83f71fc604c4202801b1986047c65d9309195232f41f184eb14c10fde23b808707ee363465843f7853a188497a42e791f6331a00ec6af04e90046064909280130fdc65e90831956002423584652f823312004c01d1962002466283f7197a0b9c1eb8011196a0a4c1468cc91966184497e934f0d290b9ebdb8ca9230e0024662908319562374bdb862f195100760048cc5003a0a54659829d19920164173828f196a0f5cbdb8ca9008a0a6c65c81930f7621a434ad08319560fdc65e853511be32fa00ec6950012331400897b719520b9c06597c9195a061c00e8cc9106e1e5a00ed0831956038c1fb8cbd004a005c00e8023183a08acb04861d20b3331c88b82ab1969237602d97c08d2b0024662801d010e330423a82e58186029a008c01d010e02a483c80a708ea3302004c0091962004414d97b7195206541fb8cbd09da420c65580e301c20b9c0658c1d11ba043c02c805b196632fc18893f50d2a0b9438348dd80462372008c0091962008c00883d7196a0a3c46ec8dd0c0a08aa008ccb900220fdc65e80cb2f6e32a48669067001232c40ca84ed210632ac070804505ce043cbf38cb3052a20dc66482ef0e4a1d9c4cc401187ee32f406597b7195243343e7885f20ce0024658819509da01141738011021e5f9cbfb4011a10632ac0718c1d07ae32d414796f70c0a2372004c011196a0fdc65e905f1992184482c97b71952065427682e701962374004810ea0b30fdc65e97b71952032c1468cb320b2433282fc011196a5edc654819507ee32f427682e701960a4c82f810f106f420c655802300b2016c65991a9197d0046bdb8ca9032a0fdc65e84ed05ce032c1eb97c9195a0044664810f0046016402d8cb3197e20dc349c6932e1900461eb97b7195206541fb8cbd09da0b9c30897c7002120de8418cab07ee32f4bdb8ca901960bfc1888cb9219a20dc19c51a98d2605341274011a35200441e550d788d6435a46ec3f7197a5edc65480cb003a021c0549079014e330423a8471198a237465f5083826a5edc16184c101c918be06582e70f2d0fde1fb847f198a5edc654845b032a11cc660907901960b9c23c8cbf00b61e5a1fbc02507aa420c3e7887907be5f241fc83fd195a330465d8cc30b2e499c3178cb507ee45ccbf05083af6e32a48419187830e5f2a841d7b71952032c40b43f7af6e32a402282e7019600949d68293051e0a441468cc9196232e4659819300b2420c3da907919820f541fb8cc70c124bf482a87cd230d416682c92fca75b007404397eaa107424484192fca7475f9465f419b810e08c40cd50ef884a155c29d505f803a021c0549079014e11dc660489fa60a093a318c62d0c6a1c1a173c63119920b9c60e82c3113e13042bb489f85ce09dc011822a8c630a2c65c97cf05cd15de315863085cf09dc00e8087196209ec65a97eb196243bc6608281196609ec65a828719720a24664808304ee032c0118087183a120c6628577113e417c1af824f058632b41b0836f0d22164cb0282e721ea32a244fc289199211f465f8483198a43bc660828119660a1c65c80cb05fe0c4465593d90fb221a49d28cba8aef0a246648483198a43bc660828119660a1c65c808f011609dc06580230eca1b2c12782ff062232ac9ec87d9113e15dc2c997caa1df0a24664808708ee43ba62dc463090e32fc62d92670cf60e34ba8538f8316430a9c0c46305161ed29a0ccbd07be4d043088cb12d4a23c29a0ccbd0716117c1ef83c510b221cc478530f997632f41c5845f0092018c1ef9079010e11ec9878cc92f9232b406097eb21ca43ac1488cb1196632e430881892ed65f9a987c08708f6196e14997ea8c5f41e431797af197918be1ef862f11e23312317c3ff07260f7c2cb9079183a5f5424c8463084e332497b865b0a6232bcbd0862f03ee5b82933d079090e32fc62d845d0921196e1ff8cc704664a2410283df19765dd432d97df1971196e2cb9079090e23a44098819117e21e432d84990c0a5b7462d51738902021c14997eb002a4a248828cc6a25f13a4023805b031611842cb907904f64e3a7ecccb103ca32f498787ff10be3f6489797bd198944be36c8cc12f8a41e46588cbd03ca4c3c3ff88792f925ebc6564fd9af6a32ea47dd7c9195a101406480872fda424c6648051003632ec8388caf222e32c40f288fb226632f247dd7c9195a1b64662818b11f65edc65484ed1fb123ee47d930f19861ffc090885f195213b4bda50938526424a6c6c22d046232bc8388cc694c75e6c86648c18a665cd23fdc2852c2d1b66be280c308ea0dd465e97c9195a021c8978cc725120fac0538a63196a02c446086d9053a0a6465c8cb1196606241b181830c1641dc3fd87ed22e60702460ccb5198e) (q (ReplayFast.packedGroup 6 0x181410f8cbd05ce331cbe48cad010e162c2c98cc5044209f48228cb88443061c1f4845f0092088442a88a900160f12110c80f0551066e10f8cbd05ce331c0618cc107d2117c0608cb50152026404b81fb0c0a4a24be48cad033609ec155845283f7087c65e82e7198e4a24be48cad03f632c43058221012e026405480c10186066c65a8cc108a609ec22f83e90557339c9a688f68443087c65e82e7198e07ec658860b0306332494497c9195a021c11182211969088e658821f030633241738cc72512021c1188223014e11dc1558cc084470b9c6638231043e32f4305818319925f246568299053e32cc65c822320ed08be10f8cbd030633241738cc725125f24656808704430044149865b056633040538cbf06c241e422f83e909060e3c66283c50316164c42d87ed038107ee10f8cbd030633241738cc725125f246568087053a49dcafe90472fe232cc6578221014e11dc0fd422180b2087c65e804905ce331c05480c1018632d466082790466117c843421f843e060c66482210902013c1ed421f85ce331c0c18cc922e632d411080c319820f5c94480090c0a18cc658827b046208bc4098819212221e410f81e303ca32bc01e8029072632ec65f83ef2d9908be0c18cc922e632d41738cc70c6632c4118827b07ae0aa2110c183199245cc65a848105ce331c94497c9195a021c0538277053a0a6414f8cb1196632e411881ed0442181410f8223a122204c4744221af9232b40c18cc9053e32e40c48299196601648b98cb505ce331c14e8cb10462011c13b83d704423304474880f1152117465f83932f41060e1738cc7251200240c186050c12181c6588cbd24ee32cc1108cc120f2118c1178caf007a07c48238029012e0e241c98223197632fc1ef97a2845f0b9c66381830c1232c4302822f012e5f6c115422f85ce331c0c186050c0e32f41108cc108c641e43048cb124ee32cc14292892f9232b4043822307be0ff465d8cc30b2e125c62d887708f21e6c8728cb504660aa2111c051246a5eb2110c0c31fa9060e0c18cbd08da0b9c6638cbb07ca0e2c1e2885d20aa088c658828905ce331c11092fd046208bc932422385b226b40c18cbd08da0b9c6638cbb07ca0e2c1e2885f00925f24656927719660a14bf887bb07ae32d493a822285b3060c1738cc70d6e4a24004863b05b200f40f880290bae1c9c31b42d98d6e0b9c0c1863b197a11b46638cbb07ca0e2c1e2885900925f246568caf222e32d41eb8233127a5fc4156c27f0f69088e1738cc7044633046578183197a11b465d83e507160f1442b908501864a240438cb304d6079c87284710ff632fa111d7c5044626b40c18cbd05ce331c1f4907908da012494497c9195a5ebc439887910b20f141e4838f09ce32fc66297bb08f60b643dd4223830632f435b82e70c760b9c82c418385ce331c111847308f2330465f82ad196a060c1e8912d1976114492795752eea0fbc593418384460b9c663847319820ab465a83752f9232b423f8cc50b262fdc2d983fd030648d46584375953211e465f847319820b9c66383d1225a5dd4228924f2aea29aa156c22308f232fc02d97c9195a11fc662818b08e633042c9907908b609fc156893b249e1e7a156c2a1013202941738cc7046208cc6588caf0c5e0f44885422385ce331c9448009055a088c65a8231046632c4657803d03e200a41cb96e084470ab41738cc725120b64be48cad010e030487597eb21ca32cc1488cb100b207b465c8047030606241fc8cc1044641e48489380855b0b9c6639289010e0e1465882ad196a030487242ad870a32c4be48cad0d863314be78cb903120d8c1ba8cc108c6330449e893b05591b0e1738cc725120b64be48cad2fea11bc3b388e90d82218c407438585ce331c94482d92f9232b41c28cc503161fdc65c86c3196a0f5c36c88e88d870e1466287f719721d9cbe48cad031611bc1738cc725120b6404380c121d632cc83b93650ffe41e44508cc10d8619ec9d147f788de0b9c66392892f9232b4043915b196a0a44bf5438585ce331c94482d92f9232b41c2808d0312061465c97bf19550e161738cc7070a32d41eb90d508c633041bac3f906e91b6602382e7198e4a240048813101e42448d3821f262232fc0f18caf072600f4014438585ce331c94482d9010e030487597eb19660a4465c90770fee21941c288e10ff21b62470d0770fee42140f6833121750e161c286d9995614d465f84692f9a2382229c27b08be0fa430597d510e62164848914a85cf0b9c36c8cc908a632f41ff90bf2611114e2298cb52dde5edc65482e719825f2465690792f8a237622f818707ce13ac46e800b2f391b662298cb52dde0b9c66090792f9232b4bdb8ca9030e011423186d9197a5f0c66197af09d6587246ec3e711b91b661ff86d9196e23ec65883ff2b56114c65a82e719825edc65497c9195a44bcc0148fb87fe189c91a83da88a75f2465697ed11f633242298cb691f70b9c66097c9195a021c8b9865b197a432465f4453af9232b4bf6845319760b9c66097c9195a0ffc65e9341219233149878cbe88a732ecbdb8ca90262330c22984eb09d232f436cc3751989114e1738cc119860fb4be48cad0b2e118c83c97b71952061c59d85b306ea32f4864838b248232fc23d82d885cf0b9c47d8cb485cf0b9c20280c32e05) (ReplayFast.packedGroup 6 0x5b9607789e0aceb03bcb3a56e393be03bc55e56cd8d462c62141c28705063af29f6cbfb27da290ab60c20511a55aa6a5d9224ad4b4bdc29c56a182a6583ab40cbc32d9e28faa63ca371772531c6035675836e48bab1dc6ff0df21c14bfe56318e061bfc38281ff27ea5c3431c561dadd214fab0bc7151681583607b80ff005150be0c2942ea4ab031c92a51878e2e461a965c4fb2595114e1188452ac0b11acbff48dd81662372adcc0b32f5d53a638c94e8ab571064baf55a386425c52ad0c6532e7152ee2a994baa9c7008ca714d49864e35228e6c54d239946c62a491b0a677119499d52bb8a3a4aea9d6c6f5275955ae0648172a4971e2492552658f1249925a8c2fb16a1447e22f911e8b431684bcb55698aa65d1270dc7751c3543a602e90e8a41b11c490650dd88fa4372ab2c4e72d5155460a996a0a2cb0bdcb604021804245925f2c72917c93f563c08fd4a3ab15548ea553b80aa5b929f8d3f10cdd546e191963aaa2f0b0cb024db1864a36c2953c6a3254d4afe35192bea9cf1c54a7354b78a9a52da9c5c54d2715482e2a6920aa7231c4c9c84839816220e2a71c0172c19459600a91649ee3155c7b84be58e222f92a6bc55d2b71533e2ac956aa8830b04a8d543b8a9a53229c6c559299d4db69b6961a817302e49c6502d808640b2a17c0ab2ed9506e11582770f2d4fee3a8844e86e702b4843436d86da0dcc3b153d987ca5eca9e0c6fd27811ee60cb87b8a75b1bec3818646a753040407c93a6a747157435884a1089d4d96202933ea5c741c47a552038a8e0ebc2839202916322b48de88b10dbe4b8a9a7c56b243d4d3628f95689f931ad47e45343aace1b5a9a0c5bf0b921e321a7c783069d4cb61c28600a14342849b4531183e65c32979d1bd0e561b94979530f8cc24b4a97ec85f106d4bc617d9248a5971514a174cc7864e331a95dc0ff09bd4ae693b83148407089c1015227915e16f42f647f98f12157c19392270ff14a4e965872aa4f31574895527381ce568a935c5cd2a65499e2a59278a4cb157cba7525f8d6a474292dc70b2659495623b8374a49f59741c1524b8ab6535a924c6612a7548de32e92d0a44b5c1c25685b0a3df03bcb3a51a9981e1ae460a518d8aae1ac420c845682e711dc25840e1857e03840b947f5845a1fd28c3c5c50d7218528b9cafb01de27ba8b7c41d0ea61d4434e869b0e021dc429c51678d8a456e357919aa2971a7434b912f85321b6a403c059100d445ea719224a1e30bbc178829b010d43962b393aaa1ab156ca3b434f869e1dea864c345069e55422bcc6ab0af142fe1069082a177117c249509389f2506a848c03107665b8c034508391961d344598825175217ba83ec5bd0dbe4ae434c5079a556478283bc90d204532b60248caca0eb14049b4505f89f218da82cc3310ed9415e2a39516a0ab1004254435f828e0d7a822c18703793f7625c841d275213827ecc5cf07d21ac42bc825925b93f5639185810d9e1dda322c6450e26422a1a7c78307020dfc1a787789f8b1c6c9398616855311a41544df1a58637c26c6c54d27f5339e2ab845899931e249784cc785ee4a02448c50d111a224442a87eb0786023404281bc973f11ac2c884e707862e7c2864cc58e461dea2bac4670b2215d2661cf6f20ae423a660c467081932fe051926a997b05f401f817a8f93010c020817e83db07b43e4823a997722b437285ec99731abca454cb7807e01f2323d17707b108be11786470ca2192c60046478c8e301a65ac57f1af532ce356934291ef083447b82ce9963141c8de4caf8bba0fa2656d7b308da41f23e5c031015605543e58136995747642ff4ca98d5e09241908272859b22bc40e82cd0bdd316e10682b721153076351929296a3149c390873c8227044c15f9440964f0ebc9cb4a918dca3f12545c75308b129ae194817a91ef4ab42f848e98ab616ea470c6dd27c12286031847b24b521de3a8875f06fd218e2508fe490332a445458a6914ea0ebc7bd4813863e0e02407c6fd0e0a0bba3ffd5fd0d311fe63c4832723dd1fde35a84ac8f3f0afc317479b8d66180236cc6fb0dfa403a317c3230c5d1b0e35591668d2b02c4843465b89fa18de25b83af0a961342317d1e72b9258bcab245d7835616222bbc6af04921a721f4c41d22d10f5e7d695b2872f1ad495d43858e061bec1764375853e497a156c0b105590b9e193838285b31d4cb1842ab816645ba154c38d249108be5a8925516bd088e36986db08fa1a72110c417043f1ab48cd41fb8a02141c579419b87be3fca0c1c5a51fb9021e81e822a801307ec3028009010e08bc65a4087801207ec302821f197a060c66482e7198e4a24043819b198211dc0538cbb053a0a641f28cb119665f0c1188cc321e25f8a0cdc00903f6181410f8cbd030633241738cc72512021c22f83e904460a74053847d0d2a32fc439838f2ed500260fd8605043e32f40c18cc905ce331c9448009183a03040618cb51982117c1f4819b196208841198caf196e00f40f882d3005215dc1c4839919760f1465f88592fa108860cd8cb105ce331c0608cb50186330410f8cbd07d2117cbe48cad044232a467397d510ee1e6c47497ee84430b9c66380c1196a030c660821f197a0fa422f81fb0c0a0884bea887310b220dc65d422183f6060c66480c31982030465a80a90132))))) (q (q (q (ReplayFast.packedGroup 6 0x133401a90031b8a600c1c58857109a0eda400c8351bee200469a4835962e5ffc58e4801962e296c58e864d20a238423f7d1a917ca1fbc40086b91632234c56b480197962a845f78add0c9a13f47d147ef962e30444698ad48ecf592cb7045f782723662174c42705c305448ca42a7809211b483d4171899a2e7a09cc2a702721c8416d82e1009e45fc9088170831f583426f41718b16385209cc2e1054e07c4c04822b013a57f4b0892772736013c8bf88fb080a00f48889329042e1acc2fb817102720b4cc0341398b160294050809d2ea20bbc2c4960124223dc43b28779073a382c3aa853504e246540a882e902725f4c6ca4139831e434c18088350fa604e2174d7d31b7505c60f8803d3012584417082170d664ca4153858b04560284afe92772736013c8bf840522221df417483610f161d9c0f0832902e209c23b3d60b1bf63db41b18da885d307c4afe96110efa08ac050927727360ba417b96bb245a4484ba882ef2f2614ea174c2e90cce5a643b391a9160a2c842b58e168ecf140458142e99c26379c7078767163d0b860f898090456027401e911105d20b84088821707ef4764c0342a783e26024115809d007a444410b85f7054e0ba419cc2e1300d0a9ec04803d03e20fdc10b85e1045609dcafe961124ee4e6c027917f11f6101432183df040a08646988da71b3a0a9c6f288511b6d0a9e0588189054e070411a87ef100220ec40e9099067121460588851109e1fb443981c1092e06246f64da79b8e5fd46e28dc11b9234bc6da8dc32e4602cc0c4803500b20e2c26688a92e99367605883631bca37b46db91dd092d34c6c04803d03e20fdc10b95fd0bc24e6c027917f11f610141ef8d31025636946cd8d2d1b46369c6d68da1016a00d41c584cd092e47741db4d319baa36fc05a8d31109e21cc24b8ddc9a63374c6e88dd71b3a34c26dcc4cd006a0eda6dbcd331bc2379c6ef8d9d806a0e2cb3043f783e2602411582772bfa584493b939b009e45fc47d840507be048c08a812507ee374c6ce80491b9e36dc7068dc71b72379423680b100b206248254dcf9b9e0d8c6df4db78166117c024916b1bda377c6db8de9092e0e2c02c886f2f4622a46f185351b1d45ae059818922d607021fbc3df0ace16e4c0583f71ba6139c4c6980d1b390fde1fb8de4b01b01249c7c0b3271d602e1be8e071b4e37fcaf88de70166062402489572185602601e8df0ac17159cc0485912c156026c048e069bf7371c6cd85971b91340e9fa827090eb21d405780b3199521d6c02849110e621d442c87ed078a340c6f78cd1233237eac04c5931b4d0fde0cb8da51c1a381c6fe8df308de1d9c1fb56598f025962c03c7071c07130470152c383a6157c5354e15afa6375a705d7d31bcd380e25f80289b3307c4bf94cd79bee382c66b8d991a6a429c70a4df183e2418a669d2c31be2334c21c8e02b00b1eac3d7885910f20f142488dff0b2e368ac01cdcd1b8a4f646e148638d6a218ac00c187102d5ce60169738a45707c4b08927724555ffe3268a5aaff70d8c6f34d039e1a399471b8d030b2e50babfcc4fd0a0e2a02bfbca3f0d4a281a9d9c1f12766085abfac045009237127c3c45f08c611747c357f191ba3c42bf7d7ef09d60d8c785511988da446408657ef9bca13ac7b2449788c6125abc0c1932f015fb601e8216a4570c8491557e38cc61b0a92ac781277a16d492a85b0ab4f1d7c3a886a106aa54f4ad38778afc315dc23e91c2afbf010410b550d8a8e5432bedd65517712b7e3a0874515bd5f4e7d78bfb17da13e45e4570797e22f742b58c08acff1a9c8df4e3997fa306ca1d8bca9c3b2b944fb81b716950a9e1b182a69b3f1abc2ee82470d31364646e8e389b1f363c0c68187032638726c7cd8f030a063c6cf4d8f9b22363a7dbc32104923edaa47c54d01de4daaa1bd43717f1514eb838a070a922e12955c47d2cfd47268d29182a2c301848e4449387be124a8a7c4e926010c3e0d1830f2f253e9e2ed85dd2c193e8e955872a9f031c348b04e9d863e0c526c4cd891d3a163ca294ea78076523a6c4c59128a534ae6c48fa71f023a9c6958fa30b2e10e48a756b59eba5ad476754c3a98615342a58a08902b19ac40a542b88c650aabe8c5530af614f2be7cffd2601032606484b0ab771d743a895baa35346a460d50eda67643b4b5157cda7ee15248f557cb840a4262be4c32914855f1e392857d27795f1681f87012a655f0e09a967ca0ff08cc1675037a06e40aa837c27d27b641bc83f53218dc64c82be0c77b114e159c97057bf8d8a466abdec0bf221522c632886a711615eee389864d0e594d4e32f9352af6f0cc485457b597861a945b74eb39d663bdc1168ecaaf6708cc85c57af8162201abd6c5cd0f3559f6b3e8366af5316f43cd50a986ce42a484f57a1845649dc147826aaed75dac2fd579b95ae1a9455a5797804a006c0815775956a1a9c567576d8d92466abb5d1d9042a180aba7d74f0fd55d7e71c83011dad5d46407829b27810a9e0c482a6902b08bc7aa42a781620a9c40a81c0ae9f419c9805745823e369ab9cc42f08ba23e285bd33d216e58b2b8acab10a92275ab83c5470a9e28bab80c0ab00d55bde0db960ea1e31c0c87852a7856e083495352838a9a03bc9414b899712282ca1d8b72a3c30d8c6ef49eda2e647844f656ef957e) (ReplayFast.packedGroup 6 0x39247238e2109d611b41c580b1248104ee022805701a241943e387cf20ce1f4c42f813b060211b440182ad1d310c0677283011ec9200e022846d09d645541568e868f9b58440828d8f24ee011423187cd1006015c068906528361f3c059885f1cce3994b538e62900738dc6c88e188f9b50ac02c80571c4d1d9e35b9699008a1624a1b8f6d03263d343b3942b00b23b723b3cf0f1e2e237473442db824a0414b25812306fa1adc1ef839d2c1a00a406b831d1b1e5dcc2c4943705b650747b646c18216049409c810503e23664b088766837738fc7988e791a2606340dd433d90be559219dcbf317be2eec90e8c0a85d313f45e54235824e042a0ddc03102aa06ea0fdc46304fe1b020aecf8f277e3de2085c139020a07c41db822b2c22025c085917f02621d9a085c33d027207c401e83b727365844afe822b013a07ec80c93030f021d4c271815d046a064c93b87510eaa09c43b282170bc209dc1ef880305d235cc6bc8ab9090e483408584651af90ba60c980cd102e1f1c3e6884d0f7e20ec19d82e91e120d8c799812b1d1d0ba62668035211e0ba41dd48038456029404b95fd1a663e4c7bf8d87095e0e2c0668035084e34c440b4235afa63dd20aec15d03e20edcb0895fd03f64c0c3a984e30f024064be9415d82ba07c41db939b2c2257f40fd93030ea200f411581390eca085c13b809d046a0cf47868f670326205c3e6883b06760d8c79c812b1d250cf61db803d03e208ac04b80a52c2204e4082911111fa56743b3423581960334bb588fb1aed05760f883b7273649dcb0895fd03f64c0c3a8803d0456025c09c87250eaa09c43a984e30f021df480c815d042e028404e83bd1c065f4c11a9065067a064c40b80cb019a47640148d390a6a0e7219ecd6b1c86041c740816503c108d609c81f1076e4e6c93b9611007a085c0fd95fd20321c943be93030ea21e043a984e30eaa09c4be985e107be1f1c3e98865109a08d47b08d6b1dc20e2c066803511be0ed47b584270a6a46547218151031a04da11ac7cf10be1f3441d87c710ca419c09c81f1076e4e6c93b822b2c2200f40fd87652bfa4064392877d26061e043a984e3013a5f4c701846d04ee064c19d833d046a4f644018ed72ebe237c29a8f12900704e40c983b703f61c9401e81f1042e584493b8105008a0d8c40187671db64b8c05a97e6900700f4888812b05a644e475142359e0e0d8c796812b1d11042e27585e107be0e2c8aa885710b621347fd8db90216043406581932ed610146b441fb876e00f40f882171006198c32181fb2bfa49dcb4c8234900707ec09c815d03e20edcafe9277007a08ac10b9699013a58440828205100508d68d48be5040a086411a872c95e70c8418a4803a4562d443b382d32dc21c048ec84df01ca04d43f741fb900607c41db95fd24ee00f411582172d32178413b80a52c224e6c09c83df03f6101447d8ab91f1e3c446bc8f691dce3ddc05a80cd099a00d40c99781102e3e1c3e3884d1b720eec1c4842708492ae62758af315723d8c7848ee31ef2064c05a805908be5e72579cc47021a064c6b64ab987161f1c3e7884d10be36e4b538d8083f7200c0ae81f1076e57f401e822b042e1784052809d2c224e6c09c810507be44449158b510ece04ac16996e10e02476426f959d0196039409a81fb1ab239ac7848f11099a0e2c2758ab922fa2e7c5d590b715e507ee5828d791ed23ddc74b84cd06c602c40fd8af8960b13ac08587c70f9e213442f96a31a6a3d8c747836301622c140fdc1fb21e934d61c595651b7235f429a8d8a900705740f883b72bfa49dc01e822b042e5a6405280a1013a58449cd8139020a4444102880324562d443b3812b05a65b8438091d909be567406580e5026a1fbc78c8f751dda3e4c752819300b202c41b1941b21ea11ac2c585891f51200e0f883b72bfa49dc01e82172d324e6c09c82050432190c20288fb0cc6200c699d5fd2c2249dc7d08f191eea361c7768f9308be02d40c980cd00b2506a698c7c7109a0ed2401d1a917ca1cac11ac8eb100608d4873415d83e20edcafe9277007a08ac10b969904ee02940509611273604e408283df04320bdcb5d93c7245a0df4407876710ee448419281ad025a077426f8643080a23ec331827100ca46542c48427089e102cbe9815d1a6204d40c691a905b65a045f186b917dd34c67d08f191eea361c7768fa9016a0334230978082bb2b64be9815d23522f2452180ef1b0d05765f2872b11ca23ac3ee88c5117a5a04698874b02ba28f48c38a449a6334c4a688bbf241628f2698cbcb24162912035c45d085e1244857806a99f3016402a805b19f134b66948fab1ee636147cd80af05165ce2590cfad09c120d61c582a690035fc473545f780ae435a1dbc1f1007a418c6cc42dbafa601141db84ed1f3a394c7d482db1e2d0ede7c48e4b1f263c3416dc057285504e60f8813905b65fcc0f8803d0456044410b809d23b25b8216dc13903e217dcb0882db024a1d9a16dc1390bee2d440f8961127361d9c09582f702625b8438084df10020edc16d8d2f1a660d8c69643b79b5637ac1b18dca85b704e42fb81f127362d4401e82172c221d9c17b81312dc21c0426f95fd02562004169822b05b617840529111076e20d442884cd23c23682428d7fb2e8920d65df945b17910ede1ef8dc91b86)) (q (ReplayFast.packedGroup 6 0x1e5c0668d5c8277117c74481870f2e03346b881251e59042e01e810b024e3c647338d051e0e061c02a83e11069042e10b85e1021600246728d01076e041a085c45f00aa04ec7318d55030e5eaa047c03d0016014404b904727661814061912d2f7a4bec04781690216366c6668dc71b92049c69781591b8644d48d28836827710e401883e1071620dcba383b4821700f40058051012e411c9d9808f021604c40b480c31baa023c01e800b00a2025c82381f12766042c10b865d026205a43218727040a04ec17782b504ae0f846e84257a6722d7a09dc03d0016014404b9047012607c49d9861d0e4e444411a410b82d200f4005805101865ef4703810b024a375a085c13305aa0bdc4288df507c22b92047c08f1bfe04c46e9408f801644b4bde92fb05c6045408f81212be235dc68f8f671d260564b24408b801644b4045810b007a014404b9047012607c49d9861d04b6095c39392fb2222023c9fa883b300e108cb00413983e200f40058051012e411c39397bd22220b8c16a82dd157204ca047c093057e601a045c08b007a002c0288097208e181406197bd25f604e409d808f05b60cf475281271a8a033474783b7102d0cf600592fb2f7a00f402880c305b6025c8238605067a04940938f56867b0cf48d081071a360ede97e87ce867b00246b9831da39220da16dcfa11d3e349c09391a11b01023e047808b09d604343e7885f07924c4c1f38f78827704e401e800b00a2025c823808b0c0a030c896827f027613ac88c83e707c63c1209dc139007a002c0288097208e024c0f893b30c3a1c9c89697bd25f6444409d823585ba601a09dc27f051633fc7308f012342049c6a941398016022c896813b051609fc09c823505c604847804235807a002c0288097208e024c0f893b30c3a1c9c89697bd25f644446e48dc11b3633340939735042e34bc7d6865d005a0564294858b231504e609d827f051600f40058051012e411c04981f1276604e412d8257011e18743938605018644b4bde92fb222213dc11a8dc11b8e37ec16a82dd07ce04cc7538ab9071220ec669831110e908d613f828b0116002c01e8051018644b4bde92fb05c6045467f8eff1cc2354c2cb802d02b2462a09dc00b225a04ec6e6811f1df904ee047827d046a04ec171811f1e4904ee09d803d0016014404b9047012607c49d9861d0e4e181406180a92f7a4bec8888e0d19b237b41f382d505ba04cc7538ab9071238146699805233237e211ac1210262377209dce1305c63dd209cc00b225a5ef497d813905b604ec11a811f02423d5a16dc2db050a09fc72d8cf51dae46840938d4c85b70b6c13c8eed19f6397409391a11a9d0b6e78c8d071cd6049c8d08d58846b002c896813b046904e601e800b00a2025c823861d03e21c9c3028093225a444409c813b02d208d66de82791b9905a601e800b00a2025c823861d03e21c9c0499111067104ee005912d05160a1413f8db505c63b4a09cc08f011613ac08687cf10be0f2c1c49601300d002e01e81f10d82002c13b9063208d042e0858f11050a3b52085c27904fe3b9a065c4eb223101fe0ca84ed26e65812005c6c103e200f4005906324ed002e360803d03e2418c36088fb0272032c0ca84050216049411a812307be07c401e939b045657f404e816900fe118409d84ed0016043405a80b30f9e399c19e8e62827704ec05a82da827711840ca804515f2387c7158059218501fe7a88ef51e6e11bc0ca84ed0016043403f80b10f9e419c74c885f1005032e36088fb080a042c0928235024604e41ef803d222207c409d84270f9a0edc9cd92770456584499480cb063a3bd40588e7282d32fcc0b48167042e1acc138431d855a3cdc7a5846d09d6002ebce800b24810ab60c381931cfd032e09281052ea20294050809d0d6e048c01e80cb0102061c0c98d8f055a14d474140cb824a048c06580b50166397a065c463024a048c1be809d0d6e00f41028af9019603f410b92d90d660ca41388167063a38f4be994250fdd032e231803d232a2fcca9d8797019648449dd4bf381ae00a49089796960b015402d8ce295f3015c8394ab980c61c1c1cc8ea68f9b1b0401e81f120c61f3246fcf7708723482400ce8f087233ba3e6c6c111f610140858125046a048c09c8105007a44440f8939b24ee08acb0895fd013a0284052975110023d4209dc6c1080a042c09281f1007a04ec3e68df12bfa3d423e6c13b0f9a1b0447d810b024a08d40918139020a00f488881f11be249dc11596112bfa027405080a52ea220064008f57016a049415688df0a6a3aa446e8f9491bf02d40828d8f11be2ae422f8f3e957301143cb87b501a2419c72697b11c45237e02c80571c690ab609281052c960e747c38ea700521c9406580d71b1e5dcc3cb8589055920064008f1890771a5c68147cd8d8200f40f8906324e904ee360803d03e2418c09d476780be601a180c463008a015c0c680d128561e5c16dc0b31cc90ab602c80571c6504ee01e81f10272041436096112652042c092964b02464e6c11a88fb04565d4404e92770d6e10141ef9111055a1c943be8ea7073a14d43e681051b1e3bd409d8e3a855b08d408581250272041436088fb03e208acba880a501420274b08927727361adc202812307be00f4333969905b61d9c2d985351b1e1f3477a813b1ca2) (q (ReplayFast.packedGroup 6 0x6740288fe9002a04e4053845b08e611fc7ae8efb1a2635947aa8ddb015a3d6413f8055019a0654274810e8117089c004862d0c6a001c47d95750116049c0ae8fe9021704e4640408b80fe4bec00488fb000e0b8c0458d131aca376c8d08e78811755d40458138815b02b468780b519f902b605680af1de901fe97d800711f601fc045d58d0ea21d5413a407f800e0f5423f8fd3027623ec3198635001208a4085957502723fcc97d88fb000e09ac045807f04ea1d443ae85b723aa14a45a18f5482d3344c0ac8e7882bb00ec753809300a104ee00388fb0012046431a82ef057e1be431992fb1fe609ac8ad963082174becaba916525a25aec1be91210272046405f8123025a077427182ef00a23f440708015014e11e423f808f99ae365c5a180451a5a3e7a005c74f0eb60e1a004c2f700124bec00397dc8013002437b800b00ff1d843aa875f0c66474404793f480170bdc00497d700964bec003807f0eba002a03fc2fb05ee0b5497d8131023e04ac092800711f601fc0854139827257045a98657152504e65af96f9153d01fe3a892fb00fd042e37b876302161abc9fa410b8dee1d8c12a86330c6a1de40c084e32aea1c1417f83170a6616d40858fb724be528486d8b671f3246dc09c8b67027633c440c820d298d04ee7b6960b1a863c540c98045019a09f441c8797016a3a6209ccb4f169a587c7b6410b8b6a095435084e324be2d9c09c88c911ca042a09cc741169e327a085cb431b063a844f6400980120b4c3184009afae0b540258017002a4bec09581250eb61d640c08008811f3fcc8cd408b8eb61d5c03fc007001742b413a40098eb21be43ad8009052a3fccb0e85392c5e4f3a004c3151fe65872003c03d03e2002c0288097208e001c47d97f2800f002c01e8051000e025c82386211b31001e0f8803d0016014404b90470e4e181406180a901320254049912d2f7a4bec88893b30c3a022c0048169000e0124085845f00fe023c09c8dc31b42333c02a95b910de5fa411a8dde82730f9c41b831d10b2332c4398597092d023e66c831d1bf101fe22f83e711ba13ac03f83c910b221cc0478491092e2002047c4f7222207c42c5808f19da0c74745410b8e4e1814054810b1b4a3a1c6758e9f09d60e2c1f1805508da01fc15390951d360ab44608e208217024c39386050152026404a8139021604ec27597b10f9e217c0ae846d269641a20aecf7907c6057209dc6051c1a33546f9805507c620d40c481851bca23046c9410b89ee16cc08584e708d62cec4c683e320d237ca09cc58b0b22023c085ce091f4a3494275846d00aa41a2047c4f70215001e01e81f12222002c0288093001213dc04b904727661c9c30e80c301320254bde80071d22023c2c585911f16042e2c49211300e2d0c1698900811f00f400580510186001c7c797bd1d2244b47858097208e4ecc00481691bfa13dc30e80a9011e11bc2348f8b1f0604e47b283630a6a43d40688e48811f00f40058051012e411c0f893b3001205a406180071bfa5ef4748818725f6347402a80450116187439380a9225a444483488a915f21f9c724935d02165fba003c03d0016014404b9047276600240b492fb0116030c05497bd011e33446748d211a2a01140c38597209a0fb424b887310de419c45480073001023e01e800b00a2025c82393b3001205a4896808b2f7a023c6f783ed0872368c700813b00aa165c0fd8963285507ee6e28f03022a10e48a88d568277023c01e800b03e2014404b90472766085c2fc813b007a002c0288097208e024c0f893b30c3a1c9cbde91110672368a09dc08f001200f400592fb00a2030c2cb8189027637bc1718f5e82770fb421c8b291fca2d2a047c055001200f400581f1225a014404b90470e4e4ecc30e808b01525ef48888045011e3a5c742846307da10e43c783010326387c73e810b85ba1d9a047c03d00164bec028808b015204ec0478d79024a3cfa047c00b25f600f402880a9011604ec0048597030e011402a846311521e9c437808f1ade0fb424b408f824a460c79340098012023c09281271e71023e004800b25f6023c68f81311a15023e0858009011e022c01e800b00a2025c823809303e24ecc30e872701525ef4888805503f634fc74b80cd08c61e5c0c982351cf907ee0858009011e011401e800b25f6014404580a9030e04ec6bc8d6f08c610e401888f88277061c02a80cd1fc21e5c23188de82170024047803d0016014406197bd25f634747c48e91024e46846ba4009811e00f400592fb00a2025c82393b301865ef4004810b027604c474c8d23234235fa09dc03d0016014497d80c30012343c01e800b00a2025c823809303e24ecc88897bd0152030c393861d0116023c004810b00aa04ec6a08e9f019a11b43cb8235055904ee02a800b2f7a00f402880c301524bec09d846d05b504ee0c38797019a3582085c125024e4b8a004c08f011600f40058051012e411c0f893b30c0a02a489697bd25f6042c09d825707c220dc03f885b10ba3fec4688009024a049c68840098c86181410b80090cba0334083881719de064c0fd890316bd095e09d800b25f6345c0988d08827707c4005803d2f7a01440548097208e1814045808f08be024c9d9861d0e4e444402a831d0276049c09882571a7a03343cb8193046a39ea12bc45f030e) (ReplayFast.packedGroup 6 0x33d61a5832513eb1c9417b834e90a35c3c3bc44b39a0e12cc68189f513ee15244288b4a93eb27d4681935f0c8612cc3bf8cf50d822d4c5328d2b217d340e5af8b5319ea0c84681972f14c9345eba180a699eb12cc68b8b5f16a627d46838d25096627dc70e8b4b168215242808cf49a530adc9b34d259a4a12ca67ac6c127ba42846768cf51a4f159cb954d258ab61e0425c92072da615f4a4449f595ca12cc6928b531a521dfc69585171a0e13dc3608d271c3a27d45a54d2b8d4233d41908f809a532d4c69284b30e1a1b04693851916be2d045a5854927ba1a846768cf5064209242b0916f0ec5349e68389f69a4b12cc28f84f702722d4c5568b5f0e62239440e933514c91b5636286d507aa5cc2691c7230d8a1df2690c13f2cb9347e39295a69a1b347c686842f08523422686cf290872343268fcd0f1e8210cc7954d1d840a346e0738d049a2f1dfc0cb4d1586b659621ebd1db07ad333620e8ccc9a2358041784d0b81fa0572683c4b3097256d42594d05a45253fc19e4bf386522fca67dd11d04d902f697281c9014e02f48cb4ce98346558a665c55f19d12c9638a90a493eb491cac794be8d1704d4be644b3966a12cc3458b2513ea2d4c4fb8b4b199633b4678c32119f5332e07786c111b222049118b40964b4b24678468b99e21dfc38484b30d821a2c7e48b2516a633d46658b289a0342fc532468b89660c8c67895eb0d161c242af877f24be3402345c3552a7a1a2c80c4d018afa4f5cab395d299ff05e48e14cf199e233fc5af89f728762d2a67fcb41096633c45a983231a0233fc681ccfb19d934062a28b4a99ff33c45a18b5f0e2a1b048da4cfb849254f267ac6a7165133c62598cef8f0215f4a534ced8d462d6a675c57d23d933a63c095c299cb15f4b6995d10a79338e077969299af3fcc32048b5a3a62002259cb35116a155c25986e1116a335c67189f516a62d2c70e8ae513ee155c36086b501de2d0425b84f924464e2c8f18883090e1a8c3f28b5b02c21074032845493eb15342a289f499c722d42598cd98efe1c247e54cd789661c7445a85570a4a20da5a6d1810a7922d625986c116a62cd45948b4d0a9622d4665cb4b115a21f482f8b40916b1dfc29288b4896712cc5af4b558d6a400232dc07b24524cfcaf3906b02fd12ce59a865b0f062d542b3857d0b0a161c5a594551682151438a834b0272259c25981ad064a493a5aad2990cb72cd432d8b550ace15f45a084b70e2a04e45a5854528aa1b0439591bd09661a8470e832900f6475a5aad61702722cd45568b530cb6332c5a5854528aa1b048de86a10d462d6c20e91ed2f7e12d45aa8b5899ab0d9411b8cd385424b5a665cccb252e1e0457289670d821c9440093bd06560a7c1ae95b7284a06b40eb822f1faa1f349728b5b13ee1a8ca9648b58aa615f445a465b8cb62cd245ac837244a1bf4a5d465b96a61b045948b5f169a152c456887d0cb62d02370c6b529150ce62a583af06721b7c37088b5272d3346127970d052e1de2667c3270aca5b0a666c6ad2f7d332e27e8b40993f074c9144bf38d6a01ec1394b558e260adc84585eb27212d363538b52968b0924a898576967f4be427046c18e821b045b04b3b96760c44b6a4b3b8d5a10741f4869b0baa44f247cd1ed2e4e1c04595483989fa2d123f7c4830b111b063f786c109ee23e441c8b4b2b262cd257cc32326351b0641c8b3515f256943604b2b8aae10741f496f10a792be63a486e90dce27dc07792a095732cdc5958b5493db380cb5e802891f3154c3c0857d106e1bf48f696a88d1f154c2be87010df614e4347880091bf0c8c8fd48398972155441c84e091830534b634839907221d628f921090a31c742aa8517106d20e641c883b8972146490c4839a536039c41c8fa70d8212e43868725057e1c1a41cc7490e861d1c5ae8b49167e1404a0548378afa4a9440cd2551001200e0ed9424900315f491f47ef8e862d6a3e6c6c525dd1e8e1a5939e8ecf15f43c085b48e6f1abc3b146c18e8a2ab231ac7a30b3d18c6122856500f618c41cc918e8c630c8ca8d8029062258fa316d3d523ce091470145f98d623f921eec72707b9031606293fe8a3712dc8f144df9e723b2c3088f56838715ac7a941bf8d5e1a62040c1c3010206fa24bc70d0ab644aa1e5c32326b50f2622f83c2876f1acc8bc43b5828e4b0a1b8c50121410cf6194807b0d6a09d219cc6a724050c7635385bf1fed0c062ea86c528bd0b6e659870123d90ab62e3934083ab0754af042a7857e47ca14ac31f068a557c864425b852e58ea12bcaad09162ad211ad277279108a6358856126ed07eea5482cb0dd21bbc90441bb8cc6146c39b87510ea648520cbc721269905762b184e282771bec37e851b201d03862e981f10bf9023e01d8050811746542ae90ce80ff017ca044009801218b431a8633000e23ecaba92fb044e01fc06090ad00a20d849688325002e00ec09c808b024204b41ea80a308e611e423f808f067e4c540a781bb19ad023e192838105de1d4415f86971b61022e192800907aa23ec96883610c6a18cc239847908fe022c69581330b66362417183810ea6138c5a18f9f1ee63a8c6948f7d1b0a10e40cb915081174b4408c837103ba0744177880f01c2137c047407f84524bec0048633000e23ecaba807f05c6022c05f8123025a)))) (q (q (ReplayFast.packedGroup 6 0x297e388864d0c961354944864317c613f49b496cf11de28f44238d710abe074c58b8d7d15aa0c8c0a38d8b197a039c07a91d914bd195e26a8dd30d621a8439786571be22cd45a086c1257a2ca26e4c0e72645297ea8885fc8e5f382452f84d51c161cbc37d85cf1bee001c7028da08e5f13546e486a10d621cba6e4cdc909a9382e26a864327865c6c54e96b10e5f37dc3974e0989aa190c38182c12dc217fa52fc4d51be2135452f8dd29c035b3c4e74df794f613f45434ddf94ce153c4e34a9b8a96271252fc6b10d421cbc52f850914f51cbe5368aa114f6152c9f140e18e5e37bc32584d501c214740928ddf0eba5522070ca9b1bde038254dcdef09aa190c3258e090e5f2a6c1028def1bca382c095872f0c9a37dc5df96cf147a0494991472f9bde2a6c1028de51bf655643508be50e5e239440e82c9056a2a6c0038def1bca135432186c30bf6380437d832b1b41382e6f78a9b01c3038426a4caba512190c0268111195537f63268c109537135432186030d4237bc6f28dfb1bfa135432186030d424f0c6f78de51bf62a743a18a9a9aaf17fc30187011aad37d66fd8df49c1317fc30187010eba381e28e84da9c0b0cac70040e18c861acc10a80e10bf5380655090e71f6937fe115828f04d937f632693e318212a6e9f191b50e262a6a6facdf514f537ee6fc864d177e15145fb4df9951a151453d4df78c9a2b5483c8c109beb2a34a6489ce9be7025c05284ae8c97192c532864d16b1192e32b864b1531366ebfc8d9a9be3190c2e685ff0d861c9c944804d000e4c6431c83d1079e437cb008da09bdf13542e68643226137b604c910a9bd754d426a4dd39ba613526f4c0c3095d374e2e68dc98c8617ea6d4d60d2769345e00b8dd30c86593438592890bf61c0437d8d168fff49dc3ff4bafa512190c8ec85fa97032e046e485450a8e19345334b81975e36a42a5864d170137966f48de50a022eba6f4c50709fa2f443268a809bcf1d5495c4baf975e193453a4de5974619345394ac18e8a2b02070d2890c86038408891d8976b2ed42808baa941f52745074de3836e57ea6f0d4c504e1377e321964d251217ec38085d3031d038638180e09ba7190c30140e18df60bc407082ee9b9f15ac97040e181c258420f0c099014607826e6c72506ba160c3bd4dcb8a9e4f8a501c54b140537262a2854716d5371e97095712049362e6c583ca9b8b1a9cb4345419c0615026e1c5530ec5370693b904704d92da62a78b68959b1d145664dbd864e53da6ddc80f010d2eb62a58bac9b6f071c1c048e98a3207744744b49aa3e2d226dac4b90aaa36b6b0e80d70a7d36ae38085389b5315142a58a68812b0254ac14da78e1a12e43834da5acd2241a6d1c5390eb21c1a6d0d10905d9367603c84509b3729cc2808a749b330d6c0534d9786a20d4c0534d9585da0bc41a8916c9b27158426d85611b2312ecb0684e29b0f16240d2853e8c7718ec31c847f2cb5298613697df04e1297e53084fd14bd2a5e32b8a969b0b01d498a4a978ca22a5a68bd02d09c1332e1e8863a8a57102c8ea43d781fa0f5a26ac7290a5604e46c28653150e363c26a89cf1b064d8453d45e39faa345468b44d58ca6074c6c3865309fa12dc66584d526d21d2407388e50bc64c8c5284ae195c21daa6c7d2972b9913563979493256a23942f486ef09a9178e40e82b72132178c46d4d8ba38e4c8a665d36911ca21ec6654d89a532120c9e34d858e5204e46c2852b0ca62a34a1d967114f536162958653151a273c5438d850a551e8e17b87a29b0b140438a872f11ca21ec3298d851b0f552c53d4d858a021514665d0090bca17a4aac437583b60dd2295c7290272332c2958bdd26c228dc3948bb909fa1534a634d178a461e046958fb91a2d20de2a9883690270cfc4094d838a9a50526c0c2c32865332e39496fb251214ac6c08d150e52332c09c4d8197ba14ac39481391ae22a4c6048b110a56074cb1c8bb909fa4da447288ef103a211c6be8acf07964c8c19580e720fe0d926bed7b320f135c617b85230ff1348e2be9425277a0d747dc4ccb8f02157c2918ccb1a563ee2295cbf115265bf46b8928917ba1c542808d7d20ea2b3c47282b72566207416480e7040a08cc2958b11065235f4567874503a227d49148c09171646b46b7964306561adc9db8cc72d765cec12982d88a570ca483a88ef108e238c7d98acf0e8a140438a905921820d946828c09035a0cac5c596430d424edcbdf8d230a5614d40bd4d7d857e0c8c0a3953f2d06302419591ac9af30cac1e54d778da21b3c05349f5869627d26bac0f9164135ce2a3854516d135c65f88729027259c46b54acd8e862b326b7c56b0a024e226b6c56b06e135aebac8a3729922ee26b4cbb91ad635a45f84d6baeb215345154d698e52141ca634d59864259926abc75d09b53556195907c9aa72d6c2e08b3da226299259cc3431765196e2b2865a96632cf4598483990722ce26a7c55d0b75353621186969a8b0ca46a1c07b0aca05f26a0cfc71fe934fe4238d0485cf1e240ec82e69a7b08dc83e4d398f124b0269ac54b28911fe60ec92a30ff24992364c6c70d92029a699c6c7260e11e48cd4cd799ae466a698c27103ee5f7a697c2bf034a4c12696c549214934ae2c197989a4b15f494c4d0786964f1c17b801106f912ce2598d0392ce) (q (ReplayFast.packedGroup 6 0x3ea614f82229f4b176c5ae8ff90db53e8620d91689f3f11ec34d4f9dab0a14ea7cdc3af17910dee3a9837b2de53e663a28ad29c8b01740318093013e39127c9c6a315253e3e546848b14d93e2e24094689f133fcc92c91f09f0f40fcbc58fac9ecb3d945ad4f838ac2115a7bfc55b1ffd3df67be86090c163cfa7becec50c0e3b427bccf4f1e6210e46894f7780360f6234cc2230d312fa67f9861f23e12d7634c869b00c605e2319c63324b12cce5998be9178a13ec5ae4f7588ea16d27b9c6b11f013db6381839c9ed7451492c94d899cb154c6724f698e3250827b3c65d25a53d96a1e8b609ec7122c5cc4f6185261b5a7afc123250d3d062ac925a9e53171435c94ef09ce184a0e4c1470646157cae497d11c06072465e48019b9a1c942a98cef0afa20045a6847d084a3394012814e9a2b1c94400467d918a566433e48039b9a3f5468a95b71006029a792c2bf1d1e580278cd23d274e582278bc33d17e60a34bfe4f15a356567c1c6846910cd3c4e38a850123793c46b1696a120553c3e35394489e1b5e2c9ba953301ee03fc8ec4eff9dfe599a65dc72d11ca239c4578cba9e17018402e92908ecf154c3b34f09a5f609d2783c6eb09ad3c162ac81472d8d3c0e2b395f29e034dd499b8eff842a2c82246c48d20b53bee030805d04e53a462e08e9126a93bb62a390a49dcf2ef427e8be09dcb481433e91ab050a55da771ce0f0a062ca2770cba70a062cd276bc0b120b92cc62a58b9a8c97192c5984ed5861e1c1a769c57d28d53aa63a1949e9d4f1ac49a8971a9d4b0ca403d8e849d47267c8d9892e9d430cf40628bf29d3f09cca41827481f3040407c91d89d371bf49de4e998e864f82749c23717e53a461028e4c9c6f4a9471b4d2f86a634ba695c7811a5518b6962862c8673141c19c41d5864a0752548c6dd152139962a98e649cc302cc730430f8dfe0c3a474c78911d1237e2ac88de968b0c845a2413b8cc604ea747c5572b553a2e01294e296af12cc5ab4dcd8f023732744c5d12b112c1602b8b0484b70c3412d4e8789764d1a742c54528f91fd613d87f49d071d0c9464e8188ba5e8a3fec0470ff939fe3a0927a86d315241b44c5b8ca6316a658c545196139f613f942a9cf70174bae4e6b83225b1260ec74318392a463a38a908aeb062c2ba4e698aae3f72733c0b12fd10aae0c582aa9ccb1d44ba94e638d5e5a7a730c45f22ad1e5602d87949cbb557cb5b4e5b8e8a3fd2729c6af21f53946bb395609767557c5d94e4d97e6571caf345c3873e170c2f64a0f941e141ca6045fd8d6217f2725d0ef089d0c3e382830f2da539260e4817a95e327bc2a78af086e701541b94e478b823f0c2628896907320e4281850917553916258845086b31d0cadf84fd17d50d5e1ac835724a128b6a988a2d0a9e2e0a6bac78b2e3d345e94486430ac6593468b8d750051390e3a8875504d937f66fe8aa09c6f15f47ea878128d61b449724e35936248144d24e339772194c53d4e2b8a4638aa326cbe30c9a2a1a715c7892155389e3c481dd29ad20de39188369c4740245124e218a0e2fe43528b849c17039c9a44a039c165dc45014e1f9c3e28542a58a049c3f15342a78b6c9c3b03bcbc64e19939e193451e4e178a9e28da70ace15142e15245d84e158a8a15345174e139772384627e8bdc9c1f2de43528be6995732ac5b7854f142d383602184e297b33eb47034bb5976a141c5ec4541829615026b9c14b16d214f4382962e96d3052c29f4a0194022da25d6d4d328e92dfe6b98bad16fd2da65b48a109c175dc45094e09971e152c5de4e059c0a286c2a58a0a9c0b15342a78b7293cb27942a6854b13c52716a868a690a922712500c54d0a9628023dcc46f0f71377e021802896730c7c59c4a2daa6228b254dcddf0a9a2a6a421c553108537866f0826c9bff1534077929e9bf71ca45a148438df6210a6facb290a9e27da295c5670a550c3e2be830f277937c6388876a9bdf1c2c35892789a471d143a18ad6995715342a58a068dcf1b9c26841499c060524722464b8a0614245d044d581c259c426a86431c12192a421c7010afa5a9440048198652496a1c1d2771bfd03860709289103208141c1832b06960d6c4218def0c96381439288371a4613dca794bafadde0b3a22ac07308a9210e65580e107060d2c1958819040a13543218faf0d6637bc7028dfb175e210caac81ad1bea03d491486c31be137d66fa864d17c62efc6c18a3c9c131acc9b84deb94f619345df4cab807a20625c0c725106d0e0e40c803d01c21c9426a86430d66588c5d78111000e0bd20efd65d03be0c941c140df81be0bba542c0410086060240cc0e109aa190c9e18deb0c965c6c655832b06963814542835d25120d6c7dc87250a464a2432185ff0c0610242e8875d22922062542cdf11bca2e04aac91c1108e0d941198a7b153a1d0ca7891cb150932ae6f5864b09aa038432193c30bfe180c381875119561c944288779053a0bd2702ca5b0c9a2c5a6f8cdd30c9a5aca6e9cc0d0d4a2e426bec0e71641355eaf2919094bf0afc91846d98d663ffa32bc6572af22ec232bc5452af514563a08743182d038626a864301c2195c6f7864b2f0e14549578d570db21c140038115024a0bc2397d4d10ace5baa32bc0e109aa1cbc3268657177e30443a08a5f0d421ac45c892bd17c5) (ReplayFast.packedGroup 6 0x13544d9857906b2374c5168d2327c10d66295872506b25dbc15f84b91b4e553c2e88ac4974743c429549b38af20d645d18bd30af2135439888ed114e1a84295872506b20ba430087010ba617444d989731b8e58346c449b38e961a94bfb8bf9163226cc0db818f23ae167a6e3c8ef108e23b445397f715da371c5c24bd386b21a8428c961524312e8e17486a11b9e2e8a295c52b174b13dc908835897473b8c3528e0f0a062d6a295c57906b2135439888e5174614ac5e98ba505d21a846e7c60121be1c042e985d1031d2f4e1ac8ba305d215e426a873111da229c5e98dcf1ba71d0c8cb4dcf945a2fae705940a97a71a948e08b191c1e5fdc6e78bf8974b514c8c04ba386b24d84295cba317362e8c1ac857909aa1cc447288c511c63ecc5d28b9317225b2429594d0974b2e8c2bc8dd31726171435c8e0f29ce2ca25d1c57909aa1cc44728ba3182e504c5224ba397ca15e439484d50e6223ac45e8ba327c6153c51f8df5144a508451e4ba38d4252125a4cbd316912b16b069348941b2ad47888a069407039c96a49ff8b12175caf742358e4a0c841aa82352a7923863a0874317d51b9e37388e50e561b74ab746e790f61b9a1acc4d506b223842bc89fd2f6a2e8c3a18bc293fb20045b349df8e8a1d0c55e48e186b213542bc89fd13fe23844fe919927c246d43a2874313bd27fe392832106aa54f412088510f023ebc4fe919913fe280c3a191ca940746d451f49ff9d3246f24fec80113fd238627e88e117461d143a18ac491c32004710435989aa2f9439688e511d6238c45e8fb311c227f42bc97b5141a0d6470f8a031e5238124fec8e117ca135439688e509fa15e490a83590a9615344fe48e189aa15e48cc88e0941b28345b29413174946f68da8a22a34b12dcb3750bd85ea586485e826ca3331d2c8d250f18af220025d1d0a50e2a1c4c510919917450d66464944906b1238665588e1237a50143a195bf236a2902298c5310d2d4106052904085d347848c182e890ef1e0c90142e985d215e443b833f21e21acc17b86030c025b6437d85d31b0236c402e91c6a1e321dc19f857921e121de35982f705d24824b5d42e9a3c2460c8f0967110ee0d2c5f291dd16ce15e419f84d505d22d9c92650f18d660c94915826c9ec31c048784d898ea6599a43bd1e12ce247747d791e10af247ec8c18d89278e1c943c182f72e1e3d8443b51fba3c2460c8ee8b670af213548fd8ad917ca491a8fdc2f7245a49dc1c2879aa3bb47849b091dd0af20d2c8fd84d519560ba690a944905d14856bda84fd1c1d47768f0921523b947ee8f093610d6647849a9857909aa48fc19f834b15b2493c3898dd323f5493e655924d95b2491e8de91a5af6a4694920c0ef2fed48fe91f91e1242b1e2417b81dd07021d7c9a99214a47f1acc192919504e948ae3cd85d32c31489627b92109b7b158c6de51a5a34a5ed2598cb311795478639491e0a42b0e043af92098c02180cb6c8384a4071c9442851fb99564f82101c2c1040543e619382f721f121de43b829d2659479e19f9618a3c31acca424d3985ee34e28eec1dd05ee0df2112c2250d31077e3c4834b278e36246e681df0d950d3e1a58725069d476e2a39448a3af498c5fc51c9951a151c53640f98ac61e6c07c9666a38f1acc2e991d900ea36c28e0c6a5182d46d607791a5a5ce4fa4395519981de4d628cbd45327c1460e32f9574831f14740c75181919250148bfc743172d45f624191f0a2df1d8413a516d834a029a8a5c41d1966452c23b844ea2d72efc5d383bf16691b9e37388c8a2b749dc1128cfaa2af01bc03a86c91a9944f63b1818103a61e2a89cd2772b1544c62a789c29b871e246e15121832a4db24edc9db2e2944768b88537072d44263a28abea1f71c5494950f589461162877cf931539437e030805d01260274bb150d7ad5e1b2a1aec35d1b31434e2d295b721930d6c9de4cd79be645c2665c5d519ad1b3e3678cca8d9b0e3c926933a8d971b3436580a69bd337a45494cd183fe3342861cb910d4e30025f4c65f17d14306a398bba8ee310742ab96d50a7a1c043b88cb2a16f1a9c5b7431d875e0c72857c6a7156937a63538a6c944f28c450c84f9144d102620484711bd1200e9528d1510061b1440050ab982a1a8c60350a1948615245fd4dad854252ba605cdad084a55fc05192170a752e362eb95f095732e3455c4ad195a2302a84acaa7159206dc4ee4f9b9f362e6283fc6cb0d2d398e731803f195141f65f886a717092d3623e8b4c9a9b2d7403081791a9a00a283dcbeb09fa2f1a770d4571dc10ba61748bee97b71c543898bdaa0c74a6c8314e9b8dbe525a675caf709fa2c0a595cab50a962afa347c57d0d1e33ac5958e9aa0e72b2c2a28abea0d75b5c2b793888d2b11bc34a50698d4e1d325cad4b91729418e0bc8da6a0bf159c35b82daa0b7152ca7a4485882e1212343c5dd0d0d41468ec8600a09b1b74979504b818641b2807c1e128951a1e0bc868700c22d72801c4bf084614fa7d2cbcb286a2f0a7b6c7051ed92d1e7fa8c068d23025c04c86da8d0f1b4c0bc86910d0e02747d24987968e261ca014ff78e8256020e6d62f03990f361c983cd22953fd63538b989fbb4e741364b8d9fba2eec1d383ab17193f761d483ab16e13f1e3c2873a9f7300942aa84232c393eae5c2850716dd))) (q (ReplayFast.packedGroup 6 0x4e5426a892b09aa290451d909f0e4e23949138da688631c9c2ea8da687471354353952b041e153c2a382ff07520e8c2188e631086542451689230e22427c9a488e501ce23149b382bb1dc9210e9b089f68ae35d6c54d423989aa08e439285711366210c90884f71c164ada4d9c5710d4e1a5626a8a568ae308e44d989fd09aa1a9cb97823913661b7c1d789df27c220046cd423993661a9c26a82cd04721a546e4952b0a9e08244ea89f30ae224ae5148fc28ae31354520892b0e22405c19897b714464d8c46b87a1031615c414297ae93ab20ec4ed4695859a26cc11c84d50d2a153c57889e913aa1c444f98fc28d2b2b6435384d528922c1c85242398d4e13544f2972f1b92153c2a58e1f1c0a276448e891f0e22405c19897b704724d8c46b87a103161a524f2c6a713ca512455589ef15f62c6c64492ad2ca926ce353972f148e26cc54d89c514971c9418748438e1a276c25c88431da926ce52386a72e5e135436f8cad075e039c9a484d514961d149f089b316ff13545bf4a4789aa1a9c523952b04125cbc3388dc90a9e152c6e98e0f13e6308a710c5d52c11308e353972f1c1e153c35784d501ca484427b873111ca238c4578fb30bda308c69ed017066234f24f9c54f075227cca848e0b28c127ce25c921126924abc27b80e72d2227ca707c54f1381374e70289d9123a247c388901706625edc3d08279047a4d8c46b80b1210a11bc0c587b29b931a9cb9784d5195a039c9a486a709aa1b7c1d7944914fd0c3e421830f1b4d295e7058cac948f291c353972e948f295c1668a470e8a135489886a71b1348949f04a57859a279435384d50dbe0ebc52b4d858d4e35261d786de997708dc18246df99761b7c36e92949163142c35388b107524132690c0ef195b4d6436e86e926cd2e562f08b948cb712e47dc4149802e05222ecc3290cb5080e2ec82028377176c7d0413b827606ea59dc55f1c911ee614587b887cb0f946564541871a3a0204dc09b0a81052604d814893db0ca46c2463180c218c240cc81913d923e659d88f899631c649a747cb830a1f2a3cfd5a50f3d268e05d8e7a859b0b343c1834b09aa331c4d14ba38d5e5dfcb92965c96ff366c9f049a3859a03945d18de9134627145008b7f214a1c545434ba3859a4f1c0728ba314025cbc9db97750d8a083415b864521852e8e166832501ca269c4fa4b7f8e8a2942558c5c12cd929d628491b494d30924ad193cc94030c7cbbc89f49347349416642e793ba2aec56184fd23690b3626a82e7059a1234b978aa0891b1a9c5cd42e7859a039460442cd859a03942468fab05ce476c74d8a6c85cf0b3424682e715965684546448d81ca2e2c4d1848d059a0b9c84f88ed114e239440e80e517462b3a4d1c2e701ca2fc2246c2cd05ce1c443a080e5091a3eac4d18e0f196229a24d1c0e51f561c443a08eed0e82427c4728d6b1e1e5d6c53a448d85ce03945bf8bf117161c445dc850728925c1c5ee9011086e59aa166ca01059a074407e9322859b03945008ab105ce12349db909f11ca07444d18a6d041a372416649a3a76e427c47287110e8235ac4d185c12b9d268e84f88e50e8235ac5e1448d81ca2e2c0728b7f06c22ee40a8909f11da229c3888bf1134a268cb83850726c6503c2cd901120d60a2c0c4848c95631abc9d08ca91a92017403a8d2106865f843818179028647ca173ca012c72427c47288af0e820b9c6c48ab11ba635ac74c4dd394f656841069355157936260728ab1276e2e065c594490a962ee2558ca012bb203943948d8885cf280495181d90abe1e245c09323028e5c8407d81d504ca18b4173857b068529a655895a114d135ae2a58e20940303946e98d6b14023d047ba8fab8d4e3a6c6f44f41a13e23b445388e5103a542ca248b8b20fa5dd45d1d02b01ce481c28e970717462d4a6b5cdd301ca35ac7a08f75a8925cbc4e24f41abb64eda771cb670d4e3eac50391b516dd35ae388874101ca542c6b590a501ca4edc731ce63269135aea8587110e8242946b5907c9d3329b4ad0820d26aa2aca710c6a71191374e3c4832501ca07747108a012496159c9b1832b221928065008dd31d323a6ead08ab49403427c472881d14025124bba97db146d3a666f48dce9c431e240ee8dc69c1f2abcad08a669ba71a9c6e7d72f153651226e3c2f710252f4e3868bd29a4309245a297651ab211f46904d8985ee35c4609c66f19012f4e3578f7e974b2a4474d90a48beb0ebc2fa4ba38a16415a5c0c147271a1b9c2b386f926c60cacb41481980be018c29e46e7864e4c6a072d7ad01c90d661948f4085d3152c28483a70dcd03961ac91e101ca1e6c2e987030e0215e4392804d170103965d1835906521acc8f080e505d21ca43c590df070620643cd85d30df61c0c380857906521acc02691d90222304c17a816d2c3209ca5d1c35923c21e6c3809777057e013488791d897031c2c74585592c9e0fda4d9c4f7170104f694b90a481cb0d64072857903a63454be3942506b6464a07ac32b05424e1a072c35906521acc8f085790abe0ba493f80e507061e6c2e986fb0e061c0419486b3009a476407a8111027a42f21c1d15b070503962af81d301ca1e6c8ec80fb1365039619182bf028603d40888fbb01c901ae057806a93670c8c5358181028601d48ec452b9eea16ea1accba51746) (q (ReplayFast.packedGroup 6 0xc52747d35700520854b8d4e8996822d2c84d8b609b631acc00c821500f215e46d84b838d660854a424347864a5afc1be8b65068e2e0a2e9c6b30ba6084c3004e818e0250447d641ff83ee07fa73dc5570dc1037e06f87069cc7156c28c94909c3b153470e4e49a55e19b270bd1452dba0f641ca85389c1f1aacaeb4dd38b9e1a62114c2290ba65622114ce892c1a08a26e7d2cb121641621a7c327069d372678680e49adb10646b64dbba092411c14e90189b6f198c5a845fba75a17ea6d2c4b90aaa1aac2e78da70cb62cfcb004d11807a04846884d99a05e1e1c6cc83809b13362451c4d99823a5e3a6c4c0ef177935b625f8f710aae45ec29c4d55826a34a6190953e996709248dd836906563226486876c98af2fec628c5451791308ead78ade97672fcc19e828d22e24cfa5c4c20d29312e0e03980a696ff0c941a74b778ad61c643a094a3235e1e925b6cb0b0a8a2bda5b3c7210e1236ec1754b6584e209d40f991e682030404ad94b63864e0d246db43cd8d5a0f3420d839c96af2fec2a38b98863b152c18e4b458836579a58dc1d300f60e5caf9853502f92c1e15f833f18a2204a4eac32703a2275257dcb4116c2494c4fb4ac18e822b0247fc74111fd2bc66d294e895d30afc8dd4ac9857e33c4190955506aa2142557cff308ad2aae245900a94af155452b4aa58a3e40ba54dcbfb1ec62d7a0ffc1ff1fb929a68f68cb307d25b5404a81a522c1295e25c8f9c93e7161405349d78e1a12e44f989d7294a5104b064a55857e3c62525c6c92485291e12388189483018402e827094774bec88580c308b128b66e6872521a528a67e88450941b01e443148f9828a23e24fed61927ea0bb24f9c70d09723a3ca20960d268d27be2ae964f2ad2029a4f4c55f03a6441a4f2c81d1052233a038c6ad1fda1a5c8b4807122c1278e0a1831a8fdf01ec356856517e60cf4121917108b11dc63b8832313961c043f74129825e04a491447718d5a15941918771299a272a3b8c1470ee120662ac95df10310fee32083fb0c7127662c2925c879b0f3c1e649d789724d1a3dbc7b7002243841cb49d581f601da4e5c41d2b911fbe2b2841d19665c9c6b987ee938b159420e81410a7926ce0139426920757541a148f99b3e3532467d02b24e60c1a421c40109b5204635686cb18ad0d5e467905f120506ee3568321049232a403c8073037601741628bb329360d5c36584170d35087e1028810829317543568557074615b420e8e8f2eda087c1f482470052052436484a308a91e869ef8bf928762f0a1a2c34514d1160610689cc8adb01e496e43a3883a15dc5a2870111f10c3e65991ed0d6e2d8a173c2491aa908e60728239171603d607a80e504720b9ca8584d5195a039c9a4857085cf039411c8e1701ca08e426a858b01ea15b42c08715214a1d146568d8301ce0e8c39284d504720394677830f05cd0e8ea2483a32da2481a2c0c4d5195a039c07792d5174115b626a9449143e28e438a90a50e8a33bc4ee40f584720b34072856d0b022c449db82bf09aa08e40728e63274246ec5d680f48b03039411c856d059a1d2c26a8b110b0228dc3d087150e5a2394476881d114e15c4567902b01ce41f40db85012bf659e45ab47a1847203945ee4581a13e238c7d98581100242545648d6d158516065158a1f20b227722b6c56d108603949db456d81ca08e42b68acf09aa08e4072858114962f8415b87150f4115b638884d50e5a15b411c80e50b0226cc40080e504722b3a4d9c8e31f66239441489dd125758b499e813521c9200647288ef0d2b207441488471e21160607282390e9615c63948e13298d15b616680e504722c422b4c7411f310e8ea248d2117790dc63c0837086e7102c77243719b9a1c943658777260616046cc432d875e135a11cc3a30ae208e4b9789c50d2908e607293b70746398c2b883a304721354b97832d0e8a27146c4432d93b6295a11cc2390ae2281c11c82cd15da1d2c11c83a309aa0394bba907d12de2de40db871520ea14041b8942911ca3e8c0eb85670ada15a43ee820d065a4eac1b9813523611e8650193668ae320ec1d1c23909aa15c45b383a30f421d0c35194fb27c25cbc65684cd14cd1e865028b6d28762e0a1d1c57104720e8c5c48cf10ae22d9c11c84d50f4215c426a8ee28ae315c449589b3100238124d9c92b0ae208e426a89b31002282a4d9c9b32e5e32b40778a6693671a8c5b68d8316ed24ae2b8823909aa24ac3a58dce9257427c472887b103a51243518b6d0bd628122b8c239074615c4421c2bf195246ec9d089a30aa65f842bd84211b551e8636f87a1195a03bc5578745214a1c545b247a193ae27ec3a28cad099a4f822b8c4d5140e2dbc55a8b9b252e03bc69443a38ce208e426a82cd0e22427c477884707460afc2b887a1102346ec81a93a08bd703bc16785eb27cd1e8657480ef2ec229522b8c2cd13c646ec9d0832b05421e821d1c4d5213e23bc42388e51052207411c82cd07462834574946715490e8e84f88ef108e239440e89e313ae42e4b0790172b4242640588810847308e41d186a70ae2151c2a78a4b2e5e272a2b8c3a301ca1a9c26a86df075212ccb38823984720e8c2b88cef16cd15c626a86a72e5e08e41d18355057e1b7c1d791bb19de29e43a18b7e874708e415f86a71b92153c2b883a31cc6) (ReplayFast.packedGroup 6 0x45c26a8b5e83f3045c5af84d5022e07e45af41b1822e2d7c26a81b103f32cd42a681f88363045c5af84d52692039c0d841b9a03e40aa0d8c1b1022e2d7c656854910762d2a0d8c1b116a6045c5af896709aa06e49a4933701ce3a0481f84f72a4e0ab61028ea683f33b848da41b9822e2d7c3a58b3501de3b84a2741b1884e045c5af86c10bc212cc26a8b61213e239447191311f662cd42b081b1169606e46f890390d6e159c0fc82db19d907e608b8b5f0bc212cc5b084d5213e238c7d984270d8223948988b350ac206c45a581b92072159c6f8846f0e1a1ad44778847118a20a44b1952b041212e48f691d527563dfc5a08b5b081604d457285730b821a0c183836706ca06cc40541b98d82045c2f084b316be2d8426a909f11ca44c459a88c5103a22bc4718711065606e45ad8ced0b823f0c9aa80372a8659b478a88db155a08dc15a8af283730cac5e98ae9037106c636081170bc212cc5af8b6109aa427c4718fb30e2234b467681b106562ba469e41b1822e2d7c6f8905f2071045e9648b4b022e06c45a98e9316c2299410681f906662d0455690210ed907e60d88b5303f227dc532820d1d262d849648b4b022e1b0457282ad035a2d043b68907103a37141678b2901ce48a2156ce9316c24b245a5811721d60d9a0fcc1511d264b245a5811715f64b245a5811703622d4c7498b610d82147c817819715ca1d440db94bf167a33b45a08aad057e32ca08ec2fd0a4a1fe208bc32b055a2ab4749833315ca0afc39081b116a6259c36082fb25924f241778b4b1682041408b873b0e7a1d54321831503f2047459a8d9316521a9c2a38d00823b2d2c5b08b410ad61c6427c84b709e20f2c44489f7114a4b8208bce9316c215ac38c810503622d4c36084f70a3e047408b8b35096e13c482d8887165244c491489f686671c843c382f9160e40ba156c32b1d262d841988ae50f0e4b245a58cc7154a338c5a041b185f61c849648b4b03620cac5a082ad15ca1e1c663902f154a27dc5838b3501de5a4c55642ada5922d2c7498b61168215ac38c81b106561c8417d896512c61b041988333066a2ab415f93c905de041415684f70a3e2cd425b854509e256f4443888910f62324452900926621664b6b84372d110ab639d954d1bcd06e65728331155906c684d8e9316c24b245a5896512c61b045a087190eda241c40e887b03622b9419f902f246e2a9455684f716b2299459a82b7041612dc7448545201259ec46488db196210dc15641b19d262d849648b4b16821db448588a70ad61c8417d81b10e7613dc9708d5283630d847498b6125922d2c5a0876d1216229c4848889120e21ec2b58719213625943a987551dda2cd427c90931d1248742a296772cf6487c97081ad037206c4073845f0f2e27dc674827706be05ea776ce9316c24b245a58b410eda2434423896706ce06dc77689f6a1374b245a5872105f63a4c5b0915b15ca452c55682bf05de04145a0909b10ea2cd28add2c916963a4c3c38cc7154a2bee57d8b34a2974b245a58e9316c2452c40d883f2c1e5bdc0d689f71682416448388290ab20ca4467514ba5922d2c7498b611f6641645a04f418e3e3d02875c83f1f661db45a04e939d262ab48a58ae5259243aa8a5c71d05f20a52875cb4b1d262ab415f83550e3a1dfc0cb82fb166a569448082ef13ee047408b93f299c72cd467189f69d271dfc25982fb16825a5c59a92c916965a4c0778d5386b227da1a7c2f9069d0ede3bf83b6967b2d0433fd32520b10b9e2598b6116a61c4426a872d11ca0b9c5ac85bf0cfe2cf459442e7896613545b087110e5a23944b38d530baa0b9c594807b22960814aee863f155a039c57497e11f6e49849144d3d955a568453242e796a612cc5b086af09aa1c4439688e31f66239459e8d3d155a0b9c5744d3d96a61b042598d6b166a1abc5b08d3d1b8a2b945e98b4a967b1a9c59e4d5389662d843888b5319da354a33fcb5309662d8446286050b7e456c6768f6516b643ac33f82051d25456e5a984b316c213548a582052bba191431f8aad056a039c8dd83510bb1452e03d84b316c21c445a98ca9155a316c532513190f62074b8285eb8a9a17aa887c205059943c64728205255117f62fe80e4a1d71354a0050e38d4a5342551c847104a20c47884a53842a3942513c215042600a2507ca0f144d1fd652e8a5306622a8a10ec04900b611943da41e583ca08b43fa827b04392a2e3a88a8aa1c307943fa822d2e95182630482311531434e1398275217b0a349d850bb8eaa1d4485990eb04e5425632e85fea0d72c4451b81b717e12956bbc8a54a0af4ea4ad94ba589aa2e92826c4d5280d41263519499119608144618e4ca0171074af34d738aae1ab48a549cba3e61c0c2bb407186461564356841d13965c9c6b986f70e02169c0384fed9fe65c2c2274fb98e163ee2134c04124de09a42d347ff8c3e4962112d277044a1ffa7eec3e12175298e3e2885509da11ac5314fc7848609ca665c6c519953ef605290e29f774bfca584fb98d623ef27d5c7211f8d1b6e23b86da9f4315647ce4f99880e136a7bacec508d63b327b1c4d511ad3d0632e87389e1f174c74092ae840709141014eed8ba6158c07e8efe818b09cc06282749dc701ec8c64e9b8ba63a6a76ad6112bfa406274dc6b30af23a7a74cd2772c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c76480a9016e02fc6798e590b2e3b0c21c86930bbe1ebe763845d1f7d1a4e05b8cf301863b24761843900d63b2c05f8e590b2e195c05491350f5e126643c849882ab034405dc1151b6501ae00080c31d9202a40358ec5016e33cc05f8e591d8610e40188fdd10e221943d480a900d24cec3db406b8cae0ff407c400181863b2476680010b2601aa036c7a710921032000cecd00023b1405b8cf300d6015402480c31d92195c9c780bb01863b2423080c11d7e09f413c8ec11d7a2a1443888650f5201b4763838f085e1032036c0c31d9202a44fe93db1d5607cc349831102aa01b205dced10176015402480c31d92195c13f938f00d5000657d8ecd01863b2423080010f5e21e454280bb81823afa000cecd000202ec76383930126030405f8ebf1cb209fc13c8ed11d7a4aac21393db26f6155c7558d4b2e3207cc6ef415582aa389205dc0c31d92118405d887110ca030c76493a51d8502ee32b80c31d9202a4248842f19e602ecbea8ebe8003000457dc0b719e52a1632b80c32faa3b22000c00100d702fc72c400180aa030c7648ecd08c2195c54282ab00022bec0358ec695f7013c7f94a858cae030c76480a910de12444fec4391d85195e0618ec90cae259676583ed1d851ede2ef8ec68caf030c76486571d9e0fbc76146578f6e0f7c3ff8ed101863b2423187b707be02a47f98ec31d8e016c214812d018202dc0908e591d7e33cc6d9865704fe01140c390808f6f030c7648ec507c23b0a381c1211b65195e9bd81271a9518c62198ec28bbf05541bfc5351c490dde6198762868f1c243bf8fc885b718c470a87a316a6385431886570a86589c16d86f70e9e0bdc03d86b5064e2d8c1a382af2cba10545a18fa0868f2d941bf42db8a86589c5a98e150c6256bc32b807b0d6a2bec193931b05ee0b6c38087030df63c5c0fb89fd25ae0abc1bd8377168605145428f190bbd0b6e2a18e150c62195c35a807b05ee589cad78b530f6e2bec5838347014a028c20a896505b62abc39395c4868f150c70a86310cae0bdc5a996270d6a0c9c0e88d43068e0504b2e4b539c2a402c32b4b459142468c1cb4b078cae39ec318c6310cad29360bf823728fd0a9e0a382a68c6318c45838c5114992c1e583874b2e5e37e2526c63117f618c45a28a4d16d92d2e45b92e909964dba5a2ce15057e2d143c58fcd0c5d2d16ad28e14949b2c1c3a58b452e5e29325a2c631160e38545a2874b2e5e5ee4532c2b70e624adc99c8a6511dd2c1e70a8ae5160d2d1626a8c56861740ac40d908d056e0ca45f9833d046e0a84185942d026a06b46a14b299c0657e401449e589aa4d8a3e4c1ad13c918c63848e150a860ca432b8ae519b2589c594814723fa350c39082bf1d420c6c4d993c50f9218c48164b299c2a195c66c8b28967b1c84af14b358bde08145d943f7842608541fb4a478d5e0ca413a826f00ea291a594ce150652150c5b69073165215141838bfc96530ca41838bca960f2ee42a28bf08f6f2c1c14987b6960f0cf498892d68e5f150c3a5872f2d911b36024805b0d992b9658392290652350c06b805f00f62cd458392290652350c06b805f00f62ca419e828d06522c1c6a1922901ae2cf45728afb0e16051c88e97fc967b1bec59e879a968715941cb91150a712cf658392290652350c06b805f00f62ca259acb2917e52c1e57d85652ef63b8c750807b0aca0ca4b1e8a2695f7074403d8b0715f648a41948d4301ae2ca68c68a26961b1e246634b0795f60ca435981d12452350c06b89d520a12bee03195e695cb15e4b578b45144d2b8e0db88470fca0dac6d69446955b58946f04a65840a211c68d49f793ee039c815881b103a42344208cd5226d27de2b2807b065248a40bf81ad2f850c1e198807b13ee210440e8829205651bc18349f7ac1e42e40d682a11a860cf409a96c092cf128c99f496589460e5a4b1c8811e0d20563858e0e90171d0c74186ed20391b268ac86c88ff33d3c5868f4700d6344a1afc66f02150b9ead4806885b72d0c2948814836347148e6413d8356491208bc71f2a9903e616d811716be0d7c55680f9040a426441288ef2c2e1cb207cc11703622d841738ae5096604f44fb8b5f12ce039419480f91bde2cd45a58dfb297a1cc40738d3f11dd0d7e0d88b61027a56944fb42e78362340c5b041b1827a27dc08b8b5f05ce06c4572811716be427c472881d06be081484c8aad027a56bc4fb435f83622b9409e89f7022e2d7c072835f155a518407381d124510d7e08b8b5f01ca1ac409e89f70aca109c38581b115ca427c47588bd11ca2314388876519922d2c1af85bd0b9a173c5ac8f6516b6184c6b78bf321da1b0611b868486bf045c5af81f9aa6603920d8c13d13ee06c4195833103f106c609e81b10b16045c5af909f11de211c4b2896311ae4d8c854836504fe11bc0c58ed6836306c408b83610eca1e2c09e8d5283f30f2c55641b1822e2d7c09e82e713ed04f60a8811716be259c0d88b29047207e41af813d0d4e2d4c10982151cc504f61af82db02a206c46fa811716be1b04a24813d16c10d7e16d811716be05440d88239040a37d4360835f086f1d3457190a486bf045c5af8151036208e410282db03f22ca44b386a70d4a2d4c5ad835f19e21c946d2435f96521a945ad86a1022e2d7c5b095dd155a576c1908d7485b7) (ReplayFast.packedGroup 6 0x3b1476580691a963b2400780af02ae389408c8db30a6a3b342c7845f14c6431a086c0691a963b2c055818b02b2164400781bd0fd63b0c42c95650219066e08c8e58820f0f9c0cd8ec480d7122c07c400f9d9201a46a58ec3226a1eac833800f07da3b2c09681211cb2041c6d9400f9d923b0c89a87a7109201a46a5802d001e3b2c24a8ec507fa3fcc035400fa26a1eac3e080af099a423c0078692892b117c21c83e10f6d01fe02a80691a9600040668195021e586c13b87c700fe1ea49bd8e58889b000486d95ff2ce50a7e0348d4b2cbe1f1c3d4863126f505be213844502de3b0c67987ab0f5201540559067089a3894bf2829e889b01a46a580cf0f950a7e29a829e85e7597c6d9429f9d8a01240348d4b00023b347ba818b01161eccb0d82771b660684836426988e2000420184ac842301a46a58153019e3b2c8478ec282df01a46a58427088a4dec679416380d2352c06781850faa04da0aac293053e3afc06d8ec0821b5f9476240db81621ec206ccec301ab55948f4908e81770334866408b89ce13b43818eca810b021409680851cb20ff47f987031d863b24763842908ba02cc2c580691a96061c8a88cf30116054482284950fe102160348d4b1d8600d47648ecb099a0fb40428db3019a035472c85b3030e330c0a980bb1c49035606a80851b663b0c7648ecb07da01a46a584cd1fe62cb476384e908523b3459185a3219d03567618ecb00d2352c26683ff1d9e1cfc26a8bc8810b04647618ec91d960fb40348d4b099a00d42d980850abe16ec3aa817b017714d49858ec6810b16cc72c8ec31d923b2c1f680691a96133404289f107fe3b3c39f84d5143102160348d4b000205640a98cf31c4a00e403e85530a6a433a034c0bb02aa036406b8e25010a049c012802301aa3b147618ecb00d2318c0918e5901b63b242d98b43016604341ff8ecf0c52452476886052fe624147558873006e17a4833884f117e0eec98084fd0cb1043606a8ec5010a049c09185b308fe454a06dc155004a03547e98ec481b3036c06c802501aa3b1476181271d96318c1ef83ed07e204320aac12700d200ec908810281ab177c034815519e6058c06a8db282c705bc35a80850aba049c7658ec307c613ac5a084a11d92113c5a98e25024614d42dc415582de049c7658ec307c602140b18ec9094204540aa416f817605bc763800100d232dc6798ec30866049c765817587c613ac876416f800201a465b8cf302c63b241de81271d9602142c581151b6613ac0b78f750b5239641bf974f285d05be03481271d963b0c1f180850b1613ac8aa885b1ff6224c98085111c4a08e406b93ba82c7049c7658ec307c601a4042858b08be2d0c057849110e6045442c96a71b6505565428db2821b3b2476784730c4501a60868ec900d233cc0b78e5902ce38940c280850b16054405981bd0fd21f4cb7a80ba821b01a467981671c4a05d40a880850002049c765810d08e60fe408a8db3095a03442c58c63088a113476385a71d9a13a42338e6a821b01a4679816702ea02142af8c631d8a0434222844d0b4e14f2086cec30716049c765804900d233cc0b78e5902ce38940c2805702ea05440428c63021a099412f82530b4e3aac75e8ecd006e079cab2885702aa1e42086c58b0002318c75f80b1037a1fac42c87f32aca3b3413484750b4e3aac256825d006e101475e8ecf1d5a079c10840699d8601a405589fc80d301a40938eca80d301a405d408f8a6a3b32034c08f09d63b14042803102a2162c08680690f5a1fb482281d31cb1043621c84331d925f94763408f810a00c40a8810d10b61eb4047913500d23b14764842708e600041fc84ac821b0544042858b1ff61fb498090451c4a058c72c408f87160f8c018858b2d4e55941e18ec91d9a02342d4918b1cb1021604783df021a3b0c179849902a2195c213844519e600c409383f9022a3b2c7628db309d6021403487ab0f4e419c531930106fe3b32042c08f021a126432b82f3088a33cc76183f91d8a049c76581151b6613ac04280ab2626396442d81631ff62bea32bc10d160e0bca24cc0010bbe048c72c808f021a0fe476281271d9604546d984eb080a3b3c1798471095e12647d78bed24923fac39e86fb2b12195c3d78bd1036e28823d7c64920d5195e580864915fd12664e497b915023fac0db8a5885e7045417940d581aa5e92179c1271d9636cc086808f05e613ac1fc8ec485e736cc763808f07be04341fc8ec52d46216c7fd81232f623962086c10d1d85042642a87c50786003c084410d824e3b2c764808f07be0bcc76681231cb202ec0c580b308c2163c274810d1c4a03448a790b50f9e054443c8b430921043624c8b43092221cc833810c893305440b3865719e50bce4fe80bb1d92049c76585970166023c1ef8b5916860bcc71285350f5d0bce24c8ec9024e3b2c2cb942f19e602cc5ac8b43011e04141ef82f310e612442318ed1228e0baa24ccec916b22d0c04781271d96165c05983df09321fc25acc1871d92049c76581511ede1fac3f490670f5244d4679816720ca38925a9d7cf223d2d0e0008427087232dc679408f8002023a583c00108e212ba57dd3011c492a162758b4093fb048c72c47b7815e5e7c03446938872424232bc4392b5a44d22efc127242101ae9d28ec6800301ac76580010cae)) (q (ReplayFast.packedGroup 6 0x3b1c0348d4b02ba3b2476184cd0852058a0aec0491d8a3b2c0348d4b07f244cc761930d099a257a086cecd011e06b403480b3015602c47648cf31d7e017400880af835204ca006cecd000a3b44241800f1d8206240478ecb005a3b1c02d80691a9600043da87b31152213c3d487e7001a33cc02e8039015e05440a9807d1c4a109c0d280a705263afc1b181c10b16165c7648fd11d8a5d0476140af831200b4763805b0f661ea445487e7001a33cc3da884f01b63dbc75f8ec9275e3b3c0578ec2801b01a48cf8d4a800b3b0c0478ecb005a3b1c0348d4b099a003400280491d8a0554679810d02c6109c21491951d9205741fc895e82c700b4763838d00d2352c01a886682ab10cc8a0400d805a3b1c02d800f1d82062414580691a9600340868cf3015610ccba487b2821b0f7c97d400d811e3b2c0078ec100d2352c2668ecd001a02cc05580b11d9233cc75f93af04ca3b3c057884b10aa4f6476283f9225a1684755860309c65e42057c02d1d8e0e340348d4b1b7217a412f8eaa801b00b4763805b03120a2c1c680691a96133401a87b50f66469c3e0884f210a1f9c1d98427086633cc8ca815101b6423c75f800d04a61fec75e400f80d2352c0478ecb1d861334766802d1d8e00040078ed1228e4574679805f086645040678e24801f01a46a58ec3006a3b340d58001001e11d49228ebd011e06b40168ec7050a02bc880805f00ba38940bb8b1319e6243c21988f2815f00b47638ebd0cf63b0c0008ebf015e10148388eab2472203443490f7055102be75e8285005a3b1c33d8ecb1d863b3c1f880af1d8a0fe407c40afa7b2181ca7c400f801e33cc0478ecb1d9202cc766802d1d8e01a46a58965021a3b147618429015e10a4ba0410d800201748ae8ed1035600b4763847f248a3af42a08ec2811f3b34047810d026f003c06c410d9d9a023c0008182801f01a46a58159001d041e05580d9a5f633ca047c403011e3b0c0168ec71d9210a40598ec5113a3f72047c3fd08fe0f5400d800100a100b606c8cf3011e39640348d4b02b2003c016816f04d1036606c8ec5033200b206cc08f1cb203642228ec9084e3b0c09b8e2500ae06140aa8107021a018c0008277014e06ac760828304fa094c75f415587c2117c02495b0826f14d4083c0d9088a3b2476183e108be023c72c80b3084e3b342c9849110e62164083410d882a03668ca80d9011e01a429a855914d503660478e5901b23b240598ecd0316164c08682e103790436016810d03323b12086cec30fd6216476681078116447a06cc2690059023e096802c810b0f8422f807fa19a13b43e7885f22a900b6761802d02a201fc712808f1d9a06440348d4b019e3b2c847913b0f7900b606c802d19e600e40478ecd00fe389476580691a96000403e84452e123b2476183ed0b1e1334083850d0a2613a439480851b66283c08c81531cb1041e0348d4b019e223c44687bf0f8a423cb558153021903660168cf30072023c7668ecb00d2352c0008ec509ce036403e8427088a3b24761911f2e8e5d0206cc08f1d9a3b2c76280691a9601fc71280cf02a20362047c08f005a33cc76184451d92109c76580691a96041c76297411096213c42a88732d4e3984086c19b1b65041e047802d19e601e403d80691a963b2c76184cd006a111476483ed2e121124213807f1c4a033c1c981071d56043484789f10f860ffc4298ecf0bd20eea086cec31d963b241f6842700ae01a46a581531cb2067c08c8db3008a063408683ff220a4c2475f8e7d1da104360348d4b02a639647558ecb1d861334b8480011d9e180c8c485e909aa2eea083c08f005a33cc03d80691a963b2cb84844700fe38940008c6304ce23f408381531cb2067c2d591892fa5041e0168cf3011e01ec0348d4b021a3b2a047c02d19e600e476180691a9601fc71280cf005a33cc765800100fa054484787bd0fa2023c72c8137031a0232047c0691a963b2c03f8e25019e423c3e0816280ff01fc04740af909e21cc730407f80fe3b240168cf31d96163c057815502ca39640c580b3037a1fc443c810711e10556057802d19e63b2c0348d4b232a04367619709099a285a057c02d19e601fc76480391d96163c230806300d2352c0008151232a109c7618035099a0fb4057849110e62164833884f2aca5aac1d98ec51b660e2423c919107ba58046ca40af80fe3b2476580691a96163c23080b31cb204646d984e9224101fe0168cf3088a0b8429b802d19e614d4222807f1af6465203fc001005a33cc222906d232a00b467985351d9a11142388ecb00c60594aef8e59031601fc212867104ee00e4014824303c6367c75e823d100a055203fc59100d2352c1c483931d863b1426683e309ce2242016c02d1cb20434766837f005a39640348d4b02b2058c3e08210805b00b41c98fd3005a3b0c23c8ecb00d2352c764800f0872055c71281191b66023c057846109d201fa016cec31d8a3b2c01681191b6601a46a583e30932125415ccfdf1d9900b676583df092a121c2028ec31d9e00b4046c1191b6500b6762838b00d2352c2668049035a00b402a800118ca033427584991d9a067c21e9313277e02347be961b21fa45843e387cf05723af4426889503ce36e4322850e887b1334016885710b6213444983b30a1a151c21e902689335aac7fe9564892b) (q (ReplayFast.packedGroup 6 0x29d45d842f985f22dfa189cd9715d10bce3bf871d15910b96a83821685c312e49a492dd1cd2059cb6a42b986462be40a388df04ba0c62154c78725010a7e385932e850714cc189427982c615e2134d0a127da09a4a9c8b1c84d31d043a2874318362b6c6788c1484cf4844a94934884c7358439a8d7e8347158478040bd98360cc458e400f817a200c00740bd801e3b4c3688fd5254a38dc05e8705196a0b9205ec00f254a38dc41b8a2d04ce003c71b82631da61b442be87810f9a33147ea8723254a33947dd81a30eb602f2133c00f0afa38dc76986d1254a1e0466285530a7a068c7ea82e484c7003c0938836801f3454133942504d21d9c2be8523001e0284b7686d7138a098a007c72504ce50949528269001e0b92134c57d0aa611c423b88b484cf5f1c68a857d0f02529c6e692a50aa6074c5a6837484c71a3c36b423d864a1cda07ac42701e9087623f8f8a8423197c36141d78aba497a0e0d6252235069e1908a5e834303bc0fd419b874e2d020cccf7d2d6906361a18e9c830b15348da4183864209d47218079048a00a20b8c24112cd05be38c856b096e13e43a094a30a3623fc46c8ff70f4a0624059888b08c60a2cbd584f082d7135439641658e161b620b1c5cf0aee084c10a971302bb108c0144159863e09041a0831882ab1c2c2ab86b11992532c916833f029a052c12081551ada39420aac6b1003601e4b208e8f21ea1734336415386620d5a09bce2701f1043e1df9636820f4cdc7408106821b04d4084c32b262d041e28c903e81e706dc0eb873106565f0447640d9864a4ac44fa40d58aba389c6098ffe81731594194807b149a2fca057c3c10b8e184a047d68b10b902362ae947681170814b6f40898d5e41fa041c67700ff0cc47b1406d89aa2c92034c54b1a9100b62ae855f0471009617d9694801f15f48644005812e0a4c6244001800a3b2c0008ec9005a3b1c0348d4b1d8600d41f684cd26150016002812d1cb100060028e59025a001472c808d1d963b0c00783f90002442c75580d900d2352c0668045005a3b1c1c68035000a396402d806d0f221f1c012406d805a3b1c1c6843300d2352c266803500da08241dc406d80d2352c0028e5910961f14012d6ab0571003e0028e5902323b140028e591b66003c275812d1d95003e762802d1d8e003c01287c710ca4cea012cdb300d2311c6a5400f9b6600b47638ec5084e3b0c2198cf300d2352c066802d1d8e11940028e590072465405c812d02a23894765818d07c613ac84781090f7900362d495fe800b00140068136800b00140068ec90b2602cc0168ec708ce01a46a583df001e3b147618035071a10a4248887307fa213cb4e8eca801f0f7c761802d1d8e0e3c002800d1d92164c059846708521244439808310b20f22006c00f0806022403f800f001a00b47638ec3071a01a46a5800508ce062c0368cf3004a3b14083821d01162164432840d074e020cb514025805a0004631802480db0e34219806d26f500968998395004a11cc3fb925708964e143aa816b23a25ba2045c00d005a3b1c00284670316016c02481070f650226007802d1d8e3b0c1c6800500d2352c71295510faa1f6483388691982109c2198cf3024246546d992c3089a4c0203fc0691a963b0c01a807f1c4a033c0a9808901e501fe0078ec3000a062c0168ec700d2352c631807f0b16023c679808b01623afc132826324e1022e007808b0e05023e21991508117003c03f85ad0b5e162c00680691a963b0c01a802d1d8e0014233818b00b6000463180cd2aa60554087815119e613b47629133004a006c1ca96e924be01f203fc00f001a00b476380691a960014233818b00b6000425884731d8a012408387b520ce048404582f2801f3b0c0028ecb00d2352c2668591015e223400783df00fe1432007cecb015e22340348d4b005a3b1c0028ec3011e389423384cd0b220e34000800f01aa15d4286889b07c62194762840d08e643da06ac567005a318c2738ec508e644cc1ed8395294a355a057c02d1d8e3b0c0028467071a000442a88491132559420685751d8a109c03f9256811f033c0a9908f01134de4aa8400d800a0004006807f01065c0c76240838116001203fc3f908063b142738eca801b00b47638ec3071a00140348d4b001a0f7c1fc84031d8a05c4765400d801a36cc03f8ebf04ee3b0c0348d4b0106033c712805f0342440c7628b4107c60432041c00d1b6601fc75f912d1d5602240418ec3000a062c0168ec700d2352c000808f1d7a0a0c14281e71d823b443ca91292ad61fb402f805d0b16336c0de408f801a36cc03f8ebf04ee3b0c00280691a9601840478ed105163b040d391031d8a02bc06a810d82423b2a057c0691a9605641298cf2811f00b4763800508ce01a46a580112ad606842c58e2502a639aa03fc00104fa09e413f8ec11d7a3b440309128801b00b47638ec3000a0a7c67992fb00d2352c066802d1d8e119c1ef83f900fe3b12002cecd011e00b4763800508ca3b1422e8ec908d23b440068ecb00d2352c1fc8ec3099a451489987ff1fd24c3476784d5166d003e03481ad0265003676583df1d860fc400740059d860014768808f1d9600341ef83e307e23b14007c7ff1d9d00360028ed1001e3b040478ecd035a01a4000810d02ba003414180af22c105760478ecb005a) (ReplayFast.packedGroup 6 0x6dc01280e70fbe1f8c80a8845059e0dac1b3820505420cac7868275262e035cbd242a981ee04cc1d182791bd103de0458a5b00d22a344e781b7004a039c49f8a51245e2a8439282a9068e03fc07b865b2c02418a154c069151a022c4e78a5b036e009407381330a9240ac41187e302c2019449f8a9d21de5ac48c68a872d2629ec99b960c826701a4546808b139e152401280e70266518c528413394b601a4546808b139e009407385492a424fdc09a8133153a1d0c08494be8267022c4e7802501ce01a45468a5b036e1524a90816100ca4fdc09a8321049247cc6548319056a0814b09408b81160aa4ad28a5081170ae4550808b1bd22a4c3a08069239229b401280e7203a2364377888102660b62045c2b9055229449e98a9d2d621acc550874100d20c8c8e4802501ce407482688cb11ea22b415a8a9f11863ecc80a9231059e022c54c42a980d20ae48e4802501ce1d1415b82a914b640ac80e881b1bd25ac48468a9d060e2a8465d8e52860f0c1c54f82b900d2472401280e7056e1d14546901d1bd20edc1a342a980d20ae4536802501ce2a3419380fd14f652f454f82a905fa0cac54384f9243a488c550887f1202403443085270c8603e41d38f8f07e50ae60348a8d004a039c15c80fd14f60c74528434794f60c76b498a8685730094073806905720b6c53d8307153e0d1c550831d25ce2a34543856b06e90c760348a8d09f22a1a183c02501ce01a454694bd05b303f453d42b981fa0092062c751018a0b62012d34900d20b6c0128a9f14f60ae452d8a8d2876273c6cd84d50e6223bc4238d8b153e135439888e5103a29449459099040a0c1c0728de8860f2a7c26a8a5114ca296a15cc025153e01a45468a7b2876273c6cd84d50e62239440e88292b5e294484c820501720b32012c2b9004a04fe293902e804b01a40128aa114f62a3452d813f139e06dc0778388827f0ae409f92f1153104fe15c813f1b6e2a4a09fc02515421d0415c8a7b027e29b418e81718c862d4209fc32914b624fc2b2922900f60c1c0bf8a51027e05c496b950f2161009601282b8869f488c54342b994f601a45468a870572296c1a789cf01de488c441882506665954528434f8572296c3c38a7b150e12dc07c870900d20b6c546834f15421d0438c832d259629b44858ccf1f9253a454e8a5111b20adc33986f0869f0ae452d893f069d0ae653d8a87096e01a454680f90a0a0b6c22389cf057206b49918a510e8a373c550877f089229b493383591bd111265438069151a29ec07c8dcf15420b6c2238cd9139d0ae60348a8d14f60b6c07c8a87088e273c282870908962a843bf8449089a0caca4382b90ace2944998931f213111360348a8d0c6a207c7c782b7068e2942224ca7b01f201a454682db150e111c4e7844b1542141449f820508922104422887b114e55f4a0c93312c5229b45498567090e1ac4a8c95df20a1112e0348a8d150e1c6433f832d0ad629441ba8a6c889301a4546836706561c2416d8a7b0efe521c15c856714a24cc43a288a711b21a84194931a888f06dc07784472446220c42387e5104a0dac1b3944720de0b3a223c5050a92378c1d39028887b088436a4279ad5e09e2057c71b015d036e0c480da831b58cc0c644398d5e3f1a196c3a7155504ce2a5832c818f1bec099400d818e00321eec5cd2129068ebc581a284535e2c11443c98aae2762110c6c704410f06357915687671d0c72342d38e2e3ca20e6d65121e9054e0928f5e82671bd47b0410585a644e206ac5d50d0d01c62e98efe80d301a44e7855325922a7c5438d8314f612e428c84da80d301c40348523001e2a84b1c855f25922a7c388835701aa239407384d526ce013ca308a5106460ad407d887b14f624fc5438df72f1a3d542a58fe314da0f2cadd81cd06a24caa06ac06903a64b2454f84d500e2148cb1c8a7b02662a1c6fb804d020a12dc7aa90fb1fc63c0a038d2c9153e03e4b1c8a7b0a12003c55084d506ae2394457887b150e55f45368071153a4bac5728a9280e3035452d815300e22942034d63914f6157c49f832905f62a7c26a80690e162b94359912b14da0394550854b040a5124aee96b103bf29440b18a9c80d30bec54f84d52c7229ec54981df14da37a403441df85f62a7c26a963900f62a4c06a8a9f065229ec2af81d30302039c0ef8a9d0fde08146fb952683bf1d0c7c985c120922cd45a584c926dd035606a81df2c7229ea06ad2c9153e035407c81df14f614645438503076608e4786866f02720bdc7aa43b381aa03e4543850303ba1e2410283b3154241e46e38a508767077c53d88e90a32156c0ee893f1a56341a06ac1df14f6492c47484750a32156c06a89cf127e389c2538a6d0472153c1028e0d17b2009c0f98b391cb629420efc1df25922a7a0efc4c31bee38042618df71b1e2a1c06a83b30f120c9c2af81df153a135439588e5115e231495e8a6d1f723a4454941dfa592077c54f423d874e03e20efc0d5127e13540ef823d154234d4536423d89aa1e2449f8325047a077c7e086f5061e2a8206ac6a10aa60eec8778de919722a7c26a82f701a90eee2a981648773232480e88e5056e0d5c5288333153d0ece3a08d2515410e269998a8686ff2b8c44142a985fa0aa21bac79f07961dc425c832b15ca43bc16d87a486af135484f434385b6)))) (q (q (ReplayFast.packedGroup 6 0x256c4dd89b112a21a948ff844110da20ba0b3c16702da0ca43848763269213c2286d4a1241a50e2278c2db236d066e0cd89b709d3149481744d98d5e0924481432d90564f420cdc05700aa13a44db87090f0e40bc278819b0a4e147c4c6896105b62ec48db94d50dce155c492896d239a406cabe419b89e240bc3c3870903361434a6a86e70aae136449a89190a4e2484196891689b315642aa891e83370c7c81784f70f0e15248db94d52e3e155c0cd898b12d20bf44bd8b770d4a1a9c4bf827912f9066e2a4902f09ee015c02a80ef239a1f7c43e84d92446149c0cd896a89e31e1c38484f1133e254428989830aaa32e2289c54500ae01548db93d10dce20bc49787e3239914462a48547123113c6288805700b2267c4978951136215248df86a509e114463c38709064e4c6c4cf8951236e151c9e88971105a1ac44618e3489d313a44db450f8c4257f2286d1b70a8e13c673d897089d3014c17c44cb92ba003c4ab44ad948e090c037858713e512562508d4e88d3001c000446780c2018c04e809f2ef9007e00a801e889b34c4136444b8c86557221dd0c504e9007e00f96af08750b1601482c52e651126a828216888f33441aa877888771d7410b8efa87e755b49f043b99de23c6c1b18e6e876f42ac5728e5685a730ac3b14277833e3fba0edc20d0c92445a0d9c4fb01f1058607f8b7880cb4894032406d83b61294b734065836613f45e18065076e06cc27e816104ee1a8c0364065876e06cc27e816100ca09dc5db83b900d906ce0d98065076e09dc26a82d317ce0ee41f9864b1326429421b8bdb040a00b42f143f3a9f62e2465684cd14e50b4e032827709aa2f9c169944907731a8c70942d39dce2eac35194fb099a32b20d9c3b7001e23820b0c00f2b7d01961f983b704ee13547708d8f077210ec2508e2727461ac4aa28fe519d6102c032872d11ca23ac47187dd103a21ec46288bd1f660b4c5d38a2517ce2fbc5f180ef239a171435c941f230e184ca77816127ce0a040d9939885a7135427e8bcb17860b4c5df443b877214541f9827709aa08e490a8205086d0fce1f98ae524290fce77083b904ee13541f9827709aa512483d43f38e86429421b8be5040a460a1dcc00f076f3ebcb3883b901ce09dc27b84d5169232b435183b702120814167882511de1cb438a8b410a162f521c4c38909650ee627b9206876f03e41c4c50b076d09de13b83890772003c1f984d50e5258e45d387150e5a238c7d9843b16662f1c2508e272d722bd42b3933d26c635e455e443b89ee0ee41f9800f2c720e240e98543087620e425094d70eaa2c6a21dc3b907e6135413b963907122e9c38a872d11c63ecc47588bd0a060b4c07c8bbf2a8a111a13bc38907720fcc2a184c90a1213f45a084a108761ac49d195452f0640ec20a96dd03a627a4b5c87550afe14d4053817b04ee04540928dd11e5639b446e8f268877384427e84d517ce132c26488b6871310ec1c484479c265d6c034443b87720fcc0e98389001e150c26a80e5040a10ec223844909fa1c5484495f488932eac2a58b7c888f0c8c0a382bf02fa096418d443b81ca08141dc83f303a60e2426a909f11ca2074167909901ce4c8c595438987120fce1f984f724223b821f9c4f724220fcc27e83b9001e2f2c1f9843b195613f45e184471c2655145df444789aa1ae42e2871506ae503c47584e729c910ee3a5972f1bed0fce27b9211144a15345d343b9a44a0b6a1dbcbcf01f10e9e8158aca8713150ca9743758c3e44fca6c434fa16600421a3c22d1d5d0d163a685f3104a2ea218ed09915950c1e27f88fe85b3173c0df8dd30d222ab215cc3290e6d0aa628e971c83eb559c21241df81ce04cc31f41b581de06be10682cf11ee258c4114133841a01a2084d7c501c903fe3538547217d03de20e8d8723d9022e457820d12f101a654380d7064a24fc03489f5154101a60348a8d0116273c07b81b5035e152401280e7127a24ec2b5871901fe2a7c83a91ad1ade140480888e327024ad444290670dde0aec40b84f081ff03fc73d80d681ff01a4546808b01ee06b406b8325004a039c07f8a9f0f0e0bf41c0832b243a2a9453d40ff8e3208e4280951081ef035c04589cf00d22a342a4802501ce03dc81582cf0596294410286e90666576c5008a9f153a2a8482694bd1f26372453d40f7804a039c0348a8d1046220407b834f14f503de012882511de042409980ff01ed04ce41280d7064a022c4e78069151a152411c8a9f0f0e04cc6f4874d0e821d143a18aa114a20d1454e413381ae1e1c19286b32e3d042601280e70116273c0348a8d0a92208c3f1815b026a058441288ef114e035c192804301ee29b40848133087643942ce4133840a209404589cf00d22a342a4893f0e9a396c3a181de82130094021820500d22a3404589cf0a9237a410b8e5b03ea294207bc70d01ae0c9404589cf00d22a342a4802501ce15845aa8aa10e820ee407b90ef2e6e0d5c54f40f78e1a035c2b08b5515421ad4192933724363e1c8e78a9e81af022c4e78069151a00940738a5b036e03dc06b93f7026a04cc40e884102120d9a099c08b14b604cc4e7802501ce01a454681b70a92035c0b0806527ee04d407b83210d420b3c102931704ea0d449d840d781ee04cc1548321153a5ac487786a10116296c0348a8d139e) (q (ReplayFast.packedGroup 6 0x109c414816300b6057c0728239054e07d20b1c16d00ae20a43ee805b00aa4f448e6816303ea0a9c494416380b6014c0b1895082db109c414805b02be014c4be80e527a2058c4a3415590d6110c213805b02aa262c0b682db19e211020aac15f09aa21ac22186a71052016c0aa805700b247fc4a394490a9e0a9c48f416d801e262a02dc05b02be13544d8816d2409016e4d8815f09aa016c0b6c8c711ce05b202dc19702be135402d8059134a25c407286a5040a1a0c37680652671065e0af815506c2065c0cd89ad0e4e26944dd85cd06ae2394414819f057e057c5728da7132a24bc6c189828337016c02c941f1375065e02b805903362394414819706560d541848950832f26940cb89ad0336239446288290fba055402d8059065a06c42e282010d061adc352930312e21e04168432d934a065c4d6819b11ca231441487dd02aa016c02c89b1091617143418d1f06421a9424b897105a32b94751420180b6016421a41ab848a3a020cbc19b11ca20a40af805303560d540fa8197247608046e484bd065908060af835b06aa0194394800f05b646dc16882d5040214a426585d32c31132e02b805b00b23ba429b8e30840317340af84d500b6016432f95890d9e0804a2e8eea85a3057c03284d50e52016416885290cbe080476f42d180ae016c7a185371c79065e0cd88e51052057c0d5835503ea019426a872900b2065c168825b1db63b7c007865f0a5106ae0cd88e50356065c26541ab833623940d584cb90521f74245c05700aa260c8e693d1125e0f2c4a841ab82be014c0d58111134a48ec6e4832d8976289a0d5c70d00a65cf411384b9247a2b120cbc15f00ca066c472882909aa0ad415f81f51b92081499c415582be055426a81970e62256c0d595db00c9065e0af84d502aa256c0cb972d0e5a1c4c4d641ab891606ac385815f02aa0d5c26a895b0e52015c02c894112a61cc419694232f7613dc0738205064a1acc4d692071b864d4c5a7448b82be05541ab895b0996576c245815512b6057cb9694ad1359122e02b805909162502265c15f02aa065a245c953088f0834a1141ab82be055426a81ab0e2a26420d5c72d02bd05564ad88e5105223140aa81aa8887016c02a86a708850a5e41487dd00ae01549e8829683eb4f444a641ab9c6a576c0fa4155888e2394462881d0fba576ca6589b102aa08140d58147125d06ae02b805b00aa01648e682c9059e260c37680e70d06068c0d5415582be1ca402980e514020552223c95111ca20a49e844358b8a1a1216cc24907460b6214bd1cd122506c69e8894e8337057c0cbc4d502db01943984167904e42e20afc16d1376057c4db8709001e1c743bf816715960c84a9f953d06aa0afc67894a70a660a0c1208447167a18ac4284167936e1dfc0cb843502be066c0b38943128e46cc07787df10fa488c4a54167886a15248db89b70efe1c2419091d12a7e14b4a53415f886a26dc0af95230659057e0af805700aa059c00781b11761059e0b6805700aa06c44c5415f82da057c8d987db211a4f420afc9b702ce066c02b8055099624542a493d1105e1f8c8e6815f2a4625520b6c19b02da256a0d8c1b127a105b614b816d0e82015c02c84350a9246cc3ed87e5211a47fc245897120d2254413c89a48917015c02c8297086a46cc3ed908d23fe05b41d18950886b059c497441f8aa651da14bc9b72592267a0b6c16d1361067e02b805912a247fc4ad416d833e05b40fad3d112a1067e0b6805b00b220b44619205283e26b44a889a5136e015c02c86b32dbe0814a11416d833e05b44d8832103ea25c44db829702ce016c02c892f133e153c2a993e524b6269214bc785133d07d60b385110e8206ac49791eb236506ae3528970833f066c4ad416d8336256c4db855706421ad4a3b819f098212fc0b6419f8eca067c0d589b70aae0c8435a9477058e0534b178f9c835726dc2ab83210d6a51dc3b2816d0aae10645b48d6c833f26dc2ab83210d6a51dca5a8539083205b64db816700a6016c02c892f133e26c475185490fc24f9446189a5283e289c0d54167936e066c96481670652014c02b805500b215640b6814711be0a9c582817d19ba0914120819f1d1651c407d841f1ff1067e2ac8329028e05f420a947082db549416d816d02ce4b740b689b115ca016c02c949482db0ca4384816d05b6067c3bf91b72635067e2ac81670652015c02a805912b613c466e91df19c226ec198895082db15640b3832902da13c42ac817d2756067c52b416d89721c2402a80590e3a1dfc39b8cd12a7633e429a81f50ef64bfc1688cf682cf0ca4384805700b6016403d816702da1dfc14b8559263609748db8e2d05b6483471792011c52039c21a832d1289110602b805912d259fc4a343dd87c203e214bc16d02ce0ca4a9f41ab87ba26b20b6c16700f6267c4ad8971137606ac07c848b02da0cac198931712a106ae4cf89bb12b6015c02c844102ce01ec2ac89bb12e201d4029805b054e18b474589b10ace0b1435294fd097e26b429f86610a1905b603d85590a2601bc03a805700b601647278e2f1c820964129829702da18b423d81ab2f2905b60b68b2f148d144e9068cbf2c55059e0b3877f09e313c44cf40d581aa15da278c05700b2051c4ad89bb088325448ff8331132a20c4644416d8a8e015c02d805500b2) (ReplayFast.packedGroup 6 0x428c0b0450da13242ba278c239040a132e40e834da1322b3a1a5ca37030a2ee204ed65d0562160c1a6401f803e027435a80d8813b0c943d1801f04724a3c4fa401f85ee0d2c0b58325053e2dfc00f87610f061c94428809d13e912ee3918cca8813528420444998e36469221ac2312f71107e0988d1084e34bec74d425789aa10d2076c2bf04f20c84bbb86b3118a095c1388237048a09040768d29262e0cac20f8e8b1e0a12ec3178499178512ee38586fd07ee1e6a24cc1c92f6a3e942058680883f56fc24c84cb083e5ed47d284bb11923d8c70244cb95ee0b6c5d884cb0d4a2322265cb6b16e627ec38b86b9036e2b8224cd5bf1c3e12f2076c0ed01ca051c1388311048a095c13c84bb06420afc39082fb1d324f22076c147029a09c4122823704ae0afc13c97770e16081410a83f723b2380c3878725093256fc0b084d500ca23ac47188bd1f6603b45e38e1f2f6a4f8a076c8c5103a132c5338b6b16e627eca4985c5230e086c35c941f01d203b4366861289972314352941327c2286c3978a1284e30afc13c83212eee1acc57b8af3200a0cac0a3814d099608548ec849909aa01949c382a1232a09c2265caf306421acc13682731f7a268a25ed7b5119112ee5b88bc52826286224cc257118a126437e87210e4a2dc45e28c0f179a56fc35290e31192102cae494c289330afcbbb870b0ba6601a221c65d23e9095e12b82152f59095e15f84430b9a1c9cbbb870b300d062605a846104ad036e80e86ef23c502460c4827d01b61fb4048448ba5362b1223fc4bb224911e62218e8082d71c9c2e6843702d65ddc38582bf300e110e109820282d705ac572844282d70584472881d02d603941028465a1322ad20b5c16111ca20740728205213205acb47887b157e2b1cabe80f8888705ac0b088e5103a110c07282050421111e2ae816488871ac42e6945102d60584220c8e5103a084684c8bae82d71734393816111ca20740fc820505920ad46d3416182d61354398844102c201943898715252e2f8c5ee8bd50422142c5a0416188821354398806509ee05ac38987150dba1ca494b8be32fa6265c5ea86c51b3e364c0b08a868883135484f95cb02d510de10a964101c910d621b86dd0dd2422a217c50b1761014e02997aa881f014c3c6416f80a605ba206c05320b90f9e029883487cb014c3dc43d580a60f921cdc0531ccd0aae02982aa8727014cb88438d80a61ff21b4c05320c10d5e0299382865b014c3cb430980a61e3a009c05300250b9e029879085a3014c3dd409180a6024214bc0530f65095e029909c849f014c3cc420180a61e4a0fac053210d00ae0158c7a8363120c3ba85d6833f095c56541779d02136a0bac483209d05a6333813f0cd102ee6da934881734b2416d40a98172209c68240778dde3a12015c033185500361c9839b0c81000e97d800d0152030c05f8f4f005601dc0938e791eaa165c6898ff31e8e1174217800310e23f9a001c8650f521034001970080ef003401580bf1cf2030c97d8d131aca01dc8d08dda80ef3d3c0908f550b2e3fcc79883ed0ff100ae79e800d018607d200ac3e701f1003697d8d1300a200ec7988d65001a3d6400a8f3d01761eac0158f55025a467c73c402b871613341f18499173e376c08c8e78802b00347ac8051007600ac97d80151e6235947aa8d1300ee04646ed96ab0f8e21947f98f4708660e3466040779aca3d546898e7902d2062c2c8918a802b00347ac805100763594798801b00324bec689812d02d20f547e9819f1e9e429c71f400d80a2006c006913f1e79003697d8051003600ec00a800d1e6206c47a781571eaa04b4b4d81770aca01dc3af853508ad055e1f180f8802b35947988d1302d2055c09681191c7e3d546ed85351e8e10cc89f81751e790036028801b040200341ea8f3c801b014401d8d651e6200ac00a801925f6344c1c581b11e9e003473c80ab049e38fc29a8f4708ca10cc173840c849f4bec689805100320054798803b1aca06c47a7800d1cf2080488580cf049e3d54090969b1bb6109c7f0424f89ee13341f196ad228203d44fc400d825a00347aa8d932dfd080623f84751e7a07d60d88f4e8177216483395651eaa048405d8dda83630f74798419f88b602947988d1308f2120423f84731e8e3d747ac8f4f1ef20e3489a87a71066212420786712772093c18882ff21b23c8a0cdc43b2fd9065ea99866682db51341d34163a53a0b3a0afc7212b0d055623a916c80b71924a59405981ce02e202bd1bb04920cac1b4907680ab15bc35e940e80a705540af805311ca05ac38a805b00ae016402a8cf1129624e4223899080ab057c02988e500a905560af805311ca05ac38a83571332016c355815f00a623940b58713135a1754963815f00a623940b5961702be014c472816b252e057c02988e509aa1cc4285816b0e2a2632029c05300b6057c0aa8cf100ab0d5c02a816a82ab014c414815f02d61c549e8894a80ab1c544cc405390524f444a880530746016a029c05b103a01540af827906421abc4718fb300a60a9cb8f8239040a541c16486ed056a1b8c8f991bb029a0cac8318cff0ede1adc6f884d513564e4c4bb40559052016c0aa805512d24f441d1894680ab055402a805b07461074af3829680ab015c41487dd00b601549e891cd128a0a9c48c415582aa))) (q (ReplayFast.packedGroup 6 0xac14680050e1605a20d8c2f718f60b6462c402b851a046c00287590dea1bcc37c875b0e9e0a1c1c083ff080a101c3208e2b03620bc463d8c7318fe0454273802a850f0bdc14640539882314c64b8c69190a324461880b3050e117c02943798e121c34be94315975a4302149c28d02361d6c3a7829122190a36856828c851f321416a8c7a851b4ec43ad86f905220a3418a82930de61d3c3bc86f50eae589405290b30236001432187590e161c2438686f70cce4fc432083fb0b760f3c16d858905ea044414785750a82053c725428f85261bcc3a782910ef21c243ad86f9051a0c5437a87572c4a2b64150870b21562c747e78ad10266420a08dc37921620a4414786f30df2046a1bcc379000a0f4608c83ff080e048c61c8c7318f613ac01542d98e161c2438697b9150608345d68bde800b0304002421d8c7a5bea002c005054a08743ac870b0e121bdcb7d94eb05b211f4241853885b3072c002c2d907a2001216cc0c109aa0a9464083d102620b621e8c6f50eae5894159421d8dea1d5c10e962507a242cc7de97ea87a31d5c10e870b0de61c2415296fb1a66072a197c2b71a810a9617b8c80843b087403284d507fa328210ec32f07ca1c2c379870907a2087415243e5865e072e15881ca87231c2452141cb855e029c1a481cb0eb61d3c886432f818200167de90b30e161bd4379874f0e12029c1488293000a1de4152d6fb05490b6603284d519410a9638486d32352329a13ecc050d723022137c127025a4bec58940a981ce02a212bc0e70bb108d619082d880af0afc02b414380de01d457482bf1b2e47ccbf0814302f107e6bdb81ad0662233a0d0c4370e16009439281f902d6084c3368fad2c9a581a082c54d034103ce2e2849881af11ec8274025801e0b6c26a816111ca207443d80d701e6009407785eb19590096007802501ae09bc16d81050e86160412b4105801e009406b85e104de058425688e481e7003c01280d70bc209bc0b088e505b612b43a194ab04ad035e13784d508ca08d41f2826f02c223bc423800f003e1c9457b8235176206dc1b3836b04fa0cac47588bd11ca207447184d501e603a45e180d7177e26042e282a50e26041455f909904160cbcb378207045a185430b86bb07220da211ac025142e0094392816111c62394079843906aa041615f8321046a04146d04439903a10e410285150b7a278451e8499144910e684c89e087cb01940c2426f84de10e21a1c343145509be2bc820502c2239440e8025059e426467896ee81e705ac13784b308aa132c0b088ef108e23b445388e509aa003c13784b3085e181416d801f0e4a15bc5d88af7116215f40db92e1204a03cc2cf87510ea6121c2478b6f13022f0c1f2867c8afb003c01284d505b628545c489c68adf132c0b088e510f622bc26a800f04de12cc217802505b650640c294db1445132e007826f096610bc01282db09aa058447288af10f6132c2b783ab09a21bac2f88205199a08e22b7c00f09aa0b6c5d888b1199a2dba265c26f09661156012800f0e5210bc16d94c684df0584472881d001e009422a8239040a132c678826f0a1a13c2137c2db174a09ba265c02508aa08e4102800f276e058447282db0947232412bc74704ad1156012843902c2239440e84cb08aa128a265c00f004a10e40b088e508ca12b616d88c90d461e82251c7450dd21d0cb7182ca88cb003c26a80250791115622a8355057e2bcc1208d292ede119429a946488cb1ad40a584a31aee01cc673445586aa0afc57982411a525dbc23284ad294e1d4c0a58454897b0194b6744558d6a128c22a8d76895b0d5415f8af304825dbc35a8d2f094635dc039937c88cb0d5415f8af304825dbc35a9465260634bc3a984a3089d10e60b088e5103a003c00f80251ad2035c67883f3841a4cd4b77863e87932eb41a5406180c2018c8b44077959641f49454025ab4a009400f807715ee0584477884711ca207455f90991a3a40aa03bc3f3004a1ab40b088e5105220740078077040a0f245658059074d0f2600783f3004a1ab403b8205297a039c194807b2452119477d843928e212d41e4446589aa3a9203bc16111ca207418e816111ca207426a82c9065201ec03b4025804a12b4102816111ca207423244ad895a0584472881d001e0094102831d07e61354392833904de1c2c2e796af042a084c16482b5300d09be0b084cb11c90096256800f003e0fcc0b088ef108e0b6c07284bd004a15bc350907d0d4e52f458889a704de039c15094dd0af915be3a2856e804b12f43a280e502c2239440e88c920fa42640128b8a8afb0ca42ac94cf1a6e060453586cb00ea23e2012d4bd01ce083401244bd81ca2b2c55a84d506722b3a256c00f1762442425e426f865209bc256801c897b0584472881d157e426410280e516de37145dc43f382c2239400782db003e15f457283f301da277c25e43f38afa2b94072820502c2239440e84d5001e0b6cad2831d0a36141c1f9457d801e007cad28574885f142421745758a8215f426a8bb916222b3c2ba8bf08afb150426a8d230ade5b343518bc317f22b5c2bac50714c915be0b088e505b623222a0c16111ca135416d93b70a82232436f87450e86277c1d78ab28a832b34464452d8262000a28dd0992f35092e1258b5c8a2b1ca407281970bfd144e28481848a23) (q (ReplayFast.packedGroup 6 0x2f5462a812b18f5004604e80bf023e04c40928011005610141ff8c2f006606946208c97191632740668084806702740988125023e004405f802b07fe30bc202812b0e9e1d642da80910e1232646218bd6805700ac008809d0eae1d6c0928131023e1d643a783771942311461e8ca48057027401980bf002204ac098874f0eb216d400380910e121c34321803f07f25f4c015403f8c860274019870b024a00140958007017e0244384870d02365bec5e4804f007e48a41c880ef184e069421a8c28809f013c008c09d0eae1d6c019870b007a4674002843b023e02dc94780070de61be4008404f8eb21bdc29c403f813a00cc09587570eb600f48ce81250eb2001421d919502f6001c37986f50c7a1bdc05b94a10a6a35ec3644033813a04c406580bf01221c2c384870d037a014c01983ff18c232342668c348067032c0298033012224cc07380bf013a00143ac875b0e9e1d5c095811f009e30dc541827504da16ec25085b5053200fc8ca4053837a0244065893301ce02fc04e80050eb61d5c650840507fe325c6488c8b04ea09b405b812b023e0a646298c41030e03340428c9d22ba014c3108dc0837b024404e80050e12190c0de81cb18de317c015823305aa04ac17b81cd14b9072e0de80cb0122027408f803301ce30dc0e58c8709d630ea0dec0cb017e02441fc81bd044e598c10e42278e121c342668bc8843b00143a780bf01221c243868c6718da08c4bdc89e92819072e38587090e1a13342f48bba837b1c2c38481bd18bd032e04e80cb034906f664585e9180d00ae6348ca10dea1bcc3848c910c7a00aa0d2c1310379032e05f809d01961014095812502360b6461240cb8122027400287590e161d6c3a787090eae04946128c2906ee08cc54a85e9185902fe002875b0eae30fc7844091813a04acb9f8091017e039c0e5816111ca207404e82f7009e047c09886b70ace1354a0784830e1a009437986f90eb61d3c8ae82f5000e0a74053962f034a5c5c11c9173092a07340658c932be907360028c8518de0d8c62941cb817e02442b3870d004a1adc38580f9039607349c48a96839b02fc07c81cb013a00143858709026231bc650866b25f630fc30286211842317c8708c688397140c01940bf813a1d64385875b0e9e1c243ab80bf01f204c40928c310a12072c337837683971c2c3868651177102fe26a80bf013a049461880910ace1c3401286b70eb21d6c3a7875706ee503c20285bb176902fe098809c8123027405f8091026208720dec1251861024604887590eb6039c0c092fb013a04c41ef809102a202fc38680250d6e001438581cb039a089c6378c53193a325c05a818b08c231545d881bd0fce1fc443c8491075e266c5fa839b1f69072e20283f9050d024605f809d03960494048840508060fe413b828789aa32946508c9509ce00ca13bc7590e161d6c3a787090e1a1d5c6188377062a194cbdc4091813a04c404e80bf0e1a009435b8005039a08741138c6f18a6327464b80b508c231545d880ef124628cc0488fb4844f1c342668c9917610876092870d004a1c2c3848c311b360c54bb08bb4839b322c64c870d1f61072e05f870d013a03e421781730262322c386842f0e16325c62a83ef17620eac1a140bf813a1d643a781310b69027604e80bf001606c41fe8c81000a31ac38586f50de61c24b7d80690c7a08cc0038c588363002c640800518d61c243868c7b2f720b64118846918b1002e638840718f60ffc639840518ee001463587590eb61d3c384870d0eae0f44625800b0b2e2ec426682d3022a30e4bdc88dd09d60a8c57e40bf813a02fc640817303621ffc63941b198ee03e41f08c7082e7030c0b940bf813a1c2407c870d18e20fc42948c7a813b027463b80bf01f206c41f78c70836302fc3858709182502fe04e87590e9e02fc640840707a216ea05fc00518d6027463b858b0e161c2405f83fd18e631c42298001000e31642f484d5180d02fe0028c6b013a4a243ac874f0b7616c405f8277053a00041188068813b1c2c37a86f30e1206c420283f9190208740d88405190231c42018c7b000a31ac0038c59046602720d8c70b0e120d7a085c7090e16042a0aac3ed01f1046e3ac874f220d032e27e8032813b17a438587090e1a29da021c4cd0992518a01fc47502aa2cec257402b8c16303a008d15d05e9002653e83af14dd001601f80050e161c24337800500120044319973f192a0a941a7802a8023001437a86f30022010caa3801b1fb50046004973f000a1c2c379870924b219ac64a802b002211dcab590b3013a3f5a004c00501f21c2c38480090cd608bc0608051191a006c1ec8c9507c632840988c808013010c00286f50de618e4a7580c100a2006c0044043800a0f1a01fc0050e161c2409c402b81f2326c1f08c8c800b5cfc3ac870b0eb61d3c384870d000a046c146802b13ea0bdc1c082e30656458c0738043007e032c16681cb0676148c29540cb9c4e101c0d8403f851a0bdc015800502361d6c3a7838105c6458c1a48293007e046c14682f7189600ac3ad874f0702371c1718c39030e00148b1834907be1d6438586f50eae1bdc0e581690c0a18843138227190631cc88c80cb09da31ec63f840108f62e8c227839d1652302a01fc0430eb21c243868757007e073463882cd1f35010e02191108057) (ReplayFast.packedGroup 6 0x69c60440cb8e862fc42a38f12802304ec19082bf00220ab41ef80cb17625a3c5df85c51b6e2f2426a8161004a1c4c47288eb11c62f2c7d288c5117a3ecc46b90432462184c19586a521da1b0457940cb8022032c5e4816b00222efc19082bf179213540b0802511ca238c5e58fa5118a3ecc46b923106565ed457993a3046e102ca0f42ad8276004407c831306da2efc2e292c9179200947d282ac86db05ac1bc8bc8862704ec008836d0d661d0c15f83cf0626110c91d431385e61b4c7d28721057e0bec8b583131e7d0f3e16d8321179213540128dfb27c21e2c89397b486db03e40088333179205ac00f8bbf1f4a1714156d4e7174d004635983c707ae59c4005833f066619b4b268a52801708541e382ad2eee398cbbb83c7055a3a0415f855500161c84a8183cf11820db2005c6b32eee0c84b8f801100161e2a1ebd777078e0ab474086b32c420f5c0c786b306660cfcb108b831ca10f5e35996212eee0f1c1568e8106420f5c13a818f25f50f5e35983d504824ec21eac3212a1e33ea156c6b306420afc156413b86420afc6028bc30d660f1c09d82ad84260914aad922d070504eebbb8e810276068cb3883cf01ce305415683d482770f1c359832107ae04ec86a8c0d17ce03e41df82bf0e420c4c5c984a923ae0bec79b43d7aeee30540728205042a0f540738555291a58d401443d5a86205821e7c51f207d0f1ebbb82bf08f248ea12bd777078e1a8c1e7825710ea2f0a12bd777078e1a8c19086a1079e02345fc83332d9a1d2c17d924901f20eac28283d1147e4b5c19e8241040a095c9fc43d18e961a846c680ef23de0dfe102837e879f1a8c2f09777078e0c84855816111ca20741e88bc3004a0f3c19e820500f6159435082cf01ce48a40e8833a87a35ddc25c823307ae275a1e7c6a3147e0584472874722610f1e1108ae91f6e01cc6cb43bd8d6a157410e439b8c3a18940d543918af21b5a1c0c75d22dd0de6359944286ef1abc25d4059a13240ac1028058800b001422641ff800a07fa141c00505050ae600282b886db00141fb435f800a295206fc00501bd021e0028086869f00147104349800a1cda1a1c0051b850cee002913c862b001497f4313800a191a185c00526350c26002978885bf001478b42d9800a575a16ac00524f10b4e0028b5485a30014c0342a5800a0b7a14cc0052ff90a560028fc88527001492f428f800a0db2146c00519910a1e0029608850b0014a6f4277800a3f2a126c0052a2d092e00294a484670014a204231800a4742113c00524e108760028ffe83ef001481e41d7800a45da0e6c0052479072e0029000838f00140fb41bd800a169a0d8c0050ec506ae0028706834b052c44f41958d5e5ddc5748249062645747cf4193a642524a0c8caaf08e6555a0c4cbe91f11050e0c5840c826300143c48fca82571c8439c4125884245f208fc1431951046e84f88ef108e238c7d988e5105258b480b97b7267a42e403f8191050a02c4237880682170c8c0e3946c815302a41854109875603e2065c6630e42148205fd3a106420924654950f223502de26a810927fa4dd204ec00503ad02463928294810b3f049da40538d46069a027c5dd049a0fa2015c5191b26177401180190aba1ab43c08d2b00da2044365824b014d004625c83210d665c7c008855504f25b1c0a691d925762e0a008d347266e00442e8960c80230afc91d800b2b1239243c5400b800a0c8415f87252a7a06ac3834005805604ac3ac800509ee1d3c092800b0b760de4002400b801602fc00280110eb21c2c3ad874f0e121d5c20283f929d65bec64a8c452f4e0dda015c0bf00221c2c384802b080a0fe4a75804e80571d3c3ab80bf000a13dc3ac870b0eb61c2438681b118e2046c4f483d102463204169940d099a38ca005c0bf000a13dc3ac874f0056101408f81190b76002a015c011017e001427b870b0dea1bcc384811f023232040d896fb0fae046a002c70b0e12001433780050056101c08f8c7a800b00ac002812118de3284029802b02423284008870b0dea1bcc38480072f0900ae3858709005602140488139194102461e3808587be00440158ca3000a31bc13f8c410e161bd43798709010a0ffc2028c911916325c05a86670c0a19041f38193051d0216015870919421c2cb7d8011000a31bc65086f50de618e4003805398be08cc034403390f20b42015c03300560044a75870b0e1204c4027d6fb190100fe06185a522e900ce20383c6805700ac37986f907fa4514098803311f60bc2019c02b00221bcc31d8007006500ae01f8011000a1d3c0158759026204ac09281a5194631bc6208c9d18a616d4066827f08de3f441ab84ed185d00fe008803f00561c2c384804f08060fe40298ca0809f042c01fc02b080a41c4019c0050eb61d5c784402b8e161c24015804f006600fc008870b0e120ff464a8053a9d65bea027c02b002200143a786f30eb21bd437c86f7194631bc62085b1193a325c648827f08de01140ca8189016a23446d196dd1fe618141ef83ff0d7e0c243388427081100ae00883bd005653ac0278ca31882327465084ed0c0e2f8a027c02b026200440028c83187231fc63b8c8118e231ac13f8195016a0f5201fc7590e9e1c243868529025a16da015c70b0e1200ac019c4070cdd00ae3a78759188216c464e8c9709da))))) (q (q (q (ReplayFast.packedGroup 6 0x11405d910f0a1902ee0b0928b11c902ae2a1821d05b5019e3a2804902c2239440e8025008a019c24688c90a9642641068a708137009458f40678092135403c816111de211c4718fb311ca20740228aed267a583c85c807f08de02c40c5827f12de4cd40fa40538e8a01240b088e7008a17849db805300ce021c5c988ad09aa058447288af25d20e941d893550e22238c02283b303d20af4576816111de211c4718fb3267a583c85c807f08de02c40c5827f12de0da2043c1611ad62392033c045004a13540248067172e01e62a58d8480cf011426a816111ca22bc02485e1276e1d1440e92e91192133c8154053808a17849db816111ca2074be5816111ca08e401782db251501260228b6f008a00940b088ef108e238c7d988e5118a22bc26a804900ce0a9c5e18bcb26aa014c1028bbf0e4e080c15f977706521564ad7814707963c141688af7065651e465e4067808a42dc012816111ca2b04464972f149213540b088e5103a20a40248025158237145d8802f15ee011485b88c92e5e0ca42a181f914fd01260228239040a13546264045808a00940248067010e03e40b088e510f6207426a85e1013602ac03c86a307ae4f7a055c02502c2239c28495bf115a1a8c5e1409b808a077a03cd2df2b7e2322022c561008a021c04d816111ca01e41028e0b0c7d01e635a804506425ddc03c4049808a0c84bbb84d50d6a1d2ca958205009202ec03cc275224601e41228fad041202aa05dc0490a860114043809b8d6a08c419097770e52026c03c807304a605241b0844e81373e0c22c84712426089c0644049808a0b6c02484d50e9654ac10282bf06425ddc033808701f21ad404d8245048202ec13a807900e6380cab489ef1b2e069205dc241004a0c8435a82531fca089c24e84a5037a425c6cb8bc3182e14241d58f7a81371ad42a182db051a0f52024c4d50e9654ac1028543008a0afc190808701f20584477884711ca231445786b529b6012416d828d15ee026c579903504d9026e2a182db0d6a0c84bbb8237048a09048d5840b219e115c0de95b700f2026a024c16111ca23143a584d52a56081435a80450a8608c419097770e52012405d845700f205241228fad16420826093903e82930afca9e922d2a1e526cadb878a81771ad4205844529da46aa024c6b5089e116403c807306c10116033808701f20584471888511ca231440e88af09aa155c170874b0b8654ac102820f029217047268209079e4d2405d954300ca039c20582cb0dc60aec7728045009213cc4a443cf841205240b088e5115e021c07c94db157d08260a4816111ca2314170874b0b821354a958205115e393404380f929b6082410785c32eb620a440e88ef084e40ac0739349004a0b6c1de8af707c20f3c81580e9019e58b450d43e187c226221e7c2db0b16004c2a8880114fd052617084d50e9654ac0b088e52eb61d240338829103a05241f1816111ca20741e78e0b20550f3e0338ad6829301640a442e1879e0b840338be6879f058475488e485c30b840b088e510f6021c07c94190a06019c3a38beb13bd0b86033816111ca0b8446486a315ad0b860b088e5103a426410680670bc243bc94540bfa5f61d841c08e9f018248ca033c5e100ce054496e8079042d02ae2b096511641019e1e780bf05c20f3c3f783cf017e0f3c3388025010e03e40b088e510f6207426a83e5075602ac0458c4f13a6270c488806713810f9657b8abf004a0584472881d09aa426499a820914fe24dc08d43e1954624721e7c0870e52178433784d505ee04cc75a408782660f8404380790d6a17841e782492bb6013c10b83d4879f0584472863f103a42641e796712ddd021e04383e087c729e489889cc810f0f8c35a9671004a119c1e788630ada0e8c0a8808687c70f84aed9671079e0584472881d07e601a21f0c3cf2ce20584472887b103a22bc26a8069041a4d5451f83d781562f0a1e7d67103bf009439481df245207442b2832900f61ad419d41df82c2077c47243618d6a3dc472884151b2d05261068a4e810f052404342618942157420d844e82cb15b41684153a51e437a043c5571e4a380cb6a91ed14d203dc8c890330df6029404382f482a3091c657411d8f1609da055c5eb0a9a3482040c6a70be9019e104811a805f1e242af8327023a58e46b88165026200bc55c82cd1a7209840d8402f82ca35c43c4811d03b2162c193815106c204e43378e8d01021fa43d492fb2c8e34640558067005e054c75c41658abe0592004c205059a301c1068008826f13ec09b437989ee14746f180f886db396c189c20501510ab60e3821682cf059cb16413b89aa503a065c13b00222ee45ee967101f20ab460083bf0e36171406585610d6a3fb40468bf10e8612e43cf8a370626301c332822f29ce4b3435b827d0cea519469485351f090c4e600833305e60c4c369827d2e0e3a5c7ca81e1209d0c4e0d6975520d50ab615f84b90466073424540cb811a4edc5c58875180e1354065408dace203e45ee855b062630041df808d055a145c3c292ec811b0c8435a808d05aa3fb4332822f0da609f47cb431386260c8435a8f812eee12e473282331b510c4e39382bf276e2e2c0078da72422302478284f70a2e28dc6e58c068197032c5ee42ad98022e2c9db8bdd180e13540b088e511c623147d980cb19de) (ReplayFast.packedGroup 6 0x2b640b088e5103a2b9407282050a362322040c7290316002c042878b0d66020404180af016e058447288c90aae08c456c40af8d660394102816111ca4aa425185430462276a041c7290f160d62040c16111ca20740c5800b010a02bc58c80ed0d4a2aa4576808115ca020c57b40af82c2239440e800b010a062c07680af15ca0394102851a815f062c042800b01da0584477884711ca20a440e8083015e03c47888081179503c60c58085001603b407840838316021400580ed0e52130c0a4808302775b94a5e8aca81db1ca43c5802d0642032c07683590275052671c8a4482771a94394878b0276449c5c2413b898613542839127233103b65fc943b06b228fa05bc0b705b5002e076800b010a062c57280b700ca2f2cb678a4481db02140c580e5040a002c5cd80ed01f20584472887b103a00b45f790992afa032c56e40eda38203941028065137a55647878b30801702141dd800a80230c941a1400b8276002c008874b01da020cb7291e5158d020e26a909f11ca20a440e9655056e28fc04189ea81db021409d84d5213e23bc42388e51052207405780ed010a03c6078979a8023021409d800b09aa427c477884711ca20a440e87110e82429400880af0a9e03b455a80f1816e2afa076c0811e222bda057c9e10102285a008c7110e821354852909f11ca20a4b828a3f13d62784a30962d00fe405c26386790605002e042813b09aa427c4718fb311ca23143a0802d02d600440059705147e069c51e400b810a00b400880690276135484f816b0016109c47588bd0e9612f451f892d147a1ae48c3821b00ca2894a278f692cd602bc07580f1081d002ebbb84d5213e239440e87110e820394102800b01f23c3c0768149195642920a4d241059d002e07284d5005a002c0088cab0a265fdca24413b810a1354016814901ca081409d80f92bba0724008816b034a135484f88e31f66239446282e91726069c5c841c9810a039410284d52bba427c472881d0a362ad4174808d157d04ee26a80850292039410295dd034a02140a480e5040a1354aee813b094e127c3598329005e3c2c787855f213e23940c5872900ca072415f8d9703262bcc0738259067504ee04286b3065200bc7858f0f02920394102818b09aa05acaee81a50275072659593e28277019426a909f11ca1d04b5c81d30ace4d8c09d8fa50326039c9918ab5257a50720d2c4d5213e239440e979b059e065e07383b482932b94042408d811a02dc042408d810a03941028196810b07240168c0502920694042802d011a032c0168a370a9a15c2042c02d159e05240d281f9005a135484f88e5103a28dc0fa94132caa40ac3c48b8b1772039c04241f989aa427c19281bd03eb00b451b8801162107a64008aba834b05240d2802d146e50ec0d28149005a28dc26a909f11de211c39480cb17722b3cb7b8b112ce219bc17b800282930524ad781490392135401681df959e427c4728829103a577402c910e8393062c0168c08829305240b088ef108e2394414881d005a2c4402c81bd057e5a140a3832b28f235120a4c18b005a30240a493b7065205844728829103a13540168559171607e4a2481bd0a96032a0e0c02d170106f60168ace8107020c18241a5805a2fc20c5c025031602dc0728205004a065e26a8266831700b40128065098613545ee80cb0e2a2b3c7059036829300b45884081a132081404040bb832e17f205bd6710e5205ac04dc66d0451021e7db903515d1020605b80e4805b00b4353972f00d101e6357826d038209ca033c4210111014e0e6834e808b415c0d5402d808a00b40298067047213540b0820511ca22bc9aa8aed2bb62e4a033c053005a0114ad78aec80a7014c0228ab5173656840344053805a011400f8aec805b00b40228ab500ce135402285e119e24edca9582052b4a08e2016c053008a01e40168b7d0e2a316c5384079808a08e48788160805b00b435784d5008a0ca41848b79170a1c5428081331f4500b6022802d0bc2058447288e316f24edc5c987151561019e0228b9b00a7014c26a909f11c63ecc4728829005a01144958ab480a71c4402285e100a64edc5c985c1222601a2029c4d5008a00b4bbb8ae90656235c35b8d9f23861c042ed8da916f246b45c2404981ce0cea016c4d5009201e40338053009201140168ab50e8205844728045054e44c4503402d80ce0094016805300920584477884711ca1354022848d156e026c15f80812e0a0a9c5054081843e2a42033c0250092011403380810e8245fa040c049010e058447288af008a17849db84d5004a014c01680810bda131426782db0a8617bc102823906520e941d8806711c6231440e927f01761c4444b82b5156a0ca40b088ef108e23944628045028e0f2c18d832b06a208dc12289e50392159c205862d235632f4a3c8aea81770ca455b8b9712ea0afc0a383cb05960c6c1a882bb048a0dcc0e44087808a17849db85108103019c02285e1276e0584477884711ca207437286ed0b822acc5759705140a51ec6c5406782c2239445784d5164e1b94043402d8092135403c8045059a011426a816111ca22bc024802d0bc24edc029820515224d5455995af291e2812016c049008a014caed84d502c2239455a95db0d5e22bc19c808115960814016821c80a7014c357806701560bfc0b088e5103a)) (q (ReplayFast.packedGroup 6 0x67c17b8f4e80db00240168ae501ca084c00585cf086e5abc731404980aa0384024801f001200b457280e5040a577455f4055805a002457280e5040a009400f8add213220944778049005a002457280e50426002c3578025002601a4a8a97bb1a2e2f02024c16111ca2074016800915ca0394102832900161abc012872900aa157c40a8e5304b20124167405582c22394016881d003e002457280e5040a0c74283819301ce084c00585cf086e0ca401294cf103204942c4402d80aa009400f8009002600b439496fb03be302202ac0090ab200b400f80090652009400987292df630245678b112a2a0cc4bdb87c911c9009602a80091a16009202ac05500261ca433684d50a590156012954b0011007e00482a700150026009800b0012007c678807e803f01b400580090b9e5abc35787290342015411c820500da007c0b088e5103a426447688a7001603e400482130b9e10dcb578e631596276c285819f158e54dc56e406d80160024b5780771e1e007e00586af00260024012823500aa08e4102806d1c32007a036c02500262f9400586af001208d402a8239040a08440368825296e23bc27e864d0e5901de26a805504720814133805504720814004800b0d5e004c012823500da01dca8a88e5103a426409d407780161abc0098009004a08d402a8239040a37f48038de520f101b600586af00260024012823500aa08e41028deb004a545447292a9157d01560058fd90011007e22095148013002c004802500aa59c40b0802d003e01b41c488ed114e2fc451b8b111a4e4b8202ac16111ca2074005800919e20152036c00900161abc012849706421e0400f816111ca054c40e837100da015611c97cb0379002602a800b005a0584aed88e5001213c400586af005a004c39496710ac203e43358fed00ee2f7401683bf180101de26a82f71e7900260b088e5103a00b402a800b2bb615a447184d500262f6c357867100d21ca405590a500ee28e44938a351422287c4ee84992cd6505c84c820b0b8e172400480eb049e109c3ce407782c2239443d881d2bb613540168077157642641028239077a0f2203bc02d1c3a59545614055805a135402a8077011a28e45de8ee7030901de0b088e510f600b403b80b713ba387456140b782c201dc472881d005a40acb2a8d890192279a02ac16111da229c472881d09aa00b40098bdb001619c439480b70ad203140788b0f13ce25645538aff2132081411c80f52ce203b407c88d516124b3402a85490ad635bc8d686a923f25404145839281e3058401680c910022b3a076c55b00161abc00987292ce203e43358fed0a06043a064c16111ca207426a800b0ce201a4016892713ba4264103811a818b130c009802d0e52300c51c8ad3162a2f84815909901ce081411c96711d0e03e433583d90a060efc79e8f91025e5b440db8e94816f00b4604808d80162ba41958321049205844778847005a1abc7b186b71b3e298415083651621020e97d912d033501fe357823480c31574146401380c2003c030801300165dfc357807f05860b0415a870502c2239440e8553043a0b241028239057232d41e0832905920b2c10280e7018901fe009870509aa05ac00585d5005a0c3c6044077805a2ef457b81e91421018600580770442004c382816b00fe0184041856101ed020e26a802d0e52261c1a58729058209dc3c589d5042e4cfc064833c80c317540308705079a15b41a7407f82d6002c39480252ce2021203bc013057e0584472881d02d600b403b82cd040a0d3203bc013057e05ac016816111ca01dc278832900161abc394878b061501de00982bf02c223940b5802d00165dfc1608705004a2b3c2788563103a04046be902a8027002c009977f0baa1c9c0a88164802701fc009816b005a01dc709407f89aa05ac016874b00ee00940e08e088027002c2ea87270176004c03bc4310015004e0b580130016175439381ab096a058447280b70d5e058447288290baa00b42a9821d00ee06fc35b8acf00fe2c4203bc553043a00b411b8acf056e0c14588401380161754393816111ca05ac016808308620b6c5d6808d0176004c03b40bb864215dc12482848027002c2ea8727035612d40b088e510f6207447184d502d618143388069005a02dc388856b1742263c5618b7509a61344105966f01d657741d081eb002502de012816b005a15a443d881d0c0a002c338806913522ef45c78ad317c2134c26882b704161c5407590990742236c10380138b96004a046c00b010605ac0b085d50e4e06ac3578431004a0b6c0168bad0982023429b852f23e6239403b802d23e61abc47688a711c63ecc472859b035a30249a286b71b3e35342788329197902364718fb3005a466c35b93451811020e00585d50e4e05ac6d38082810b19bc21e4083a01600b46b440818baa018404b80a10486292a005c08d001501967118a16801702140b5800b010602049169277067e021417b838505d60194057c25102320df2032c729017608e2005c00b00ca02ba005c08102c2239400582db03162b6404288c92f6a36c440e8abf130a4264102816b010202dc04240af83160214005808102c2239404184d5030a2b6440e82db015e1ac44f09099040a0c946d88efb02d602de28a91d905ee044406340afafee2322041c0810316002c04282db2b5e) (q (ReplayFast.packedGroup 6 0x74c2af8427001e02dc194818101121a840e48e530b9e096430040b780aa0ca4044c1b1001e03940a980e703a6157c044817b026a051c06492d5011a4534418962c81131d0400780e480f715640c2800d01920ca418480eb00aa090c0b080892a3a0234b4980e714d605fc0e2947100f61b2c0e4842123e102262ac8141014e16142108dab011101e607b8567141e1662036c55900ee054c0368237049203242aa85530e4a1d4c07a806f06561dec2b3808d2caa208c45380eb2fa64b82037c1f503710086392802080db01dc0e4876100da173c03c406d8392085439280772286173c0c2852f08460086b0081aa801b0c8caa08147001a157c191927d001a00bc010855f064601d403780d70af602dc2bf806c816f00342af802f004201d406b806f016d035eaef853b097e0b1205bc00d0af604f4082400d8646051c00686b500f60a543c5837b148202da006c147299615640a383230f1608c40068319062e0974382817d0a7e035c29d400d801a086c06d81df0ab2051c072832306560414122825d061a05f40bf819d02164f5c29f8589097e130407d410b81e2102c829820b0e4e0c54abf84252bbe03ee07d8ff8820b051c8af40db8ab2051c191824913960ae418c8063084213643c540b78aca01ec08581471a8a05640ea8b45014e10549eb400dab4a56bc01093d301e2015419181470ab202dc92d85670f1615fc2bd85ab197a05f403780a7048208e418d8319058a1c1437f8e1b053614fc205800d041653f407240b78ab2051c9eb95df0a76018c380839904c902a63b280c9017a27dc0a94087843604e40468049010e02a405b81c9024a0ebc2a5819703f502a6024808d019202a43a2821b02725bec944808703a6157c19485e3016e04941d7854b229a0d144128831041a081c46740b783a612846a294590a6a0e5a054c1392df6086c944874b032607042f385e50baa59c404690990092208c1308a0d11020a1c25a84d701ce327c0fa4087843602a404380b70191021e10d80f52df61c9c32182bf023a44c40a98841010e523c2f48104810f0afc393821b0d42064c0e082571a662ba44d18086816f03d4077809b2caa208c44094630bca058425b84d6815304e417b81b10f12389c0ee8d711026072404d946301910126046821b01d604cc0b0804903ea058a040ce5b01910126b7d804902c21e8c072871903f2023425b821b2fa60b6c39395af01920adc05b8081065d0126be9821b2df60c3c064832101b6070412b85e501520a8402440dbadf61c9c18780c9057e047416d808d0436036c07780f5015204941d7905b068a12d410281470ab2092c29d853f023e55fa08ec74301e2175405d40a981520472187c2db011a5bec3938745056e054c05b80812bd2396c18980f481031ad410d92890c86064c2f280811a664a7c07381f528e248a2054c2db011a5becad280c902a602dc35a80a9040a396c185c193083a5efa05bc745043607240928e5b115a0ebc106887d201202da132ca270f35076e1dd81d9877a086c0e480690416076c0d8ca03036213a40fa41b181ce591c586832703b2157c3c481b106de43e20d8c38704ca06c2183c20d04350c161668068860715ac15392e085d3155c20e853c85c30f7c1e242d987be0f0a07cc48f01f10b5624480f885a30fac07c42cd8c9e03e2163c65501f10b0e1cf80f8857b0eb407c42bb87e203e2154c3bf01f10a9e27f80f8851b19841ba411faeee047a13ec4f904f904ee261813a84c31ab41304173880a05ca11cc323047105be2a2816e850b1d9487340df8586037a13ec54515e109de17b8d98846b1734393800a8277026c16c82da821b5f3408694be821f03bc99941018276046c080868b057e34a498b91f303360cac11a409b84fa09dc04d810f253612e411985191b25026e13e82770136043c00782772ce203e41058543051a385c0cf86d3050a0efc0b0428d84ee4a6c9a48fa71ae50a16332822f1f2d09f6092854f01e909de046854d01e9026eb38809a821f03d42a480ea801300240db810e801306dc07c865500125262134c3a901f1099e3808530838f071c224424f8d6a0b5211cc2c713c508d609d811b297e0402113c30701f1087e40e882900b100260048c1e8437002460340bd801202f2109c00916ad082e0048c0e840f00243fa41f98012308a0fac009281907ae0048a9a83d300247cd41df80122e520e4c009168d07060048ff4837b002456f41a580124fb20d0c0092f91067e00491a88337002460c4193801242aa0c5c0091fe1061600489b882d700244da4165801226fa0b0c00917d9054e0048b1c82a300245b8414980122dea09dc00915dd04960048b98823700245c3410f80122742080c009141103de0048a3081eb002452140f180123052076c009151d03ae0048bfa81cb002460d40e180122e72064c00915b503160048a6e816f002454440ab80122862046c009179101fe0048077088e42aa03bc0091cad01b6b2980a680ab00241db404980122f2458e8bfb04d20f44521402d8d625882012c3112901007e003841e802709f4600400b857e06aa004c02d00122b940728213040a002c35780550092004c68b95dc8027002c0048049005a2b9407282130b9e10dcb57801f0026401c03682a900161abc0049179004a1ca4016878b15ca004c00f84a90cda) (ReplayFast.packedGroup 6 0x394020800f001a0db4064402182a61d943a0808d0022003406480bd004204942a588f511b2518c72d8881040a0224038402193ee0322007c00f05b50046008808d00a6058402a80530042039438c8011007203240a9833100ee07242e7812500ce06e481582371036566c0df4067811207d202ac021007203240a980e501d659d402a401180a601dc0e486a1002209e40648067040a0adc16488231102229c02980eb024a0084072808d0e960584be990090ad655ca033c05300ee15e40e440558342008403b878b01ea15641a4405380aa1a8403380d900ce015410d86a301e2014c03381530d42023400780eb02c25a4c07381f52452087c0d681cf108201ec669836a80cf039403680c900ce01540b0821b0d4603c4805807c80db00b401c406780aa086c35180f1083a155c0b08719011a1d1c350821d00ea054c05480c9066203d403386b70ed644c448340678d421a6c11b806e80ab01e4036874b0d4202340b0805501d603d403380c9031600b40a981f524460dfc0b1406780da015403c80eb00ce058203ec0eb00cf019c046407980da03c40b0805500fe03d403a80c9001e039405e871900f21dac33b806e80f3054c4838695121901d601c8781013901b657296af0d4202341d180f50192155c2e796412caa206c20e908d0d3a08dc12391b9026a400c29f84c10051019e0fa96928083019c2c580410e8a00840928213056e4b3c45688f5040a21f40368071811a0584be986372012086c11e8579230603c4079820a80db019c2c58041042600843a282b71c164072033c00f01d5010602980c9005a003404d80210082003c69481352a4203d40d2815a8083010407880e7001a026c3a1802111b2229c092800f01ea03ac0a98379240d010600680f103ea0c84a9e82371a5204d41aa800d0042026c3a1800f0e9a209446c88a711021c94080901d0082202c37693e70d6e47dc21984290efa482c03c405399e20322010c185039201dc2e78021019215dcb89842304c900863508021039615642aa80f500fa0232010c00f01d6019c01080530119008617f807500da01dc0e485cf030a12e4a088071004246148014075810e019c036800f01d601dc0e4818500ea014c07e808c810f019c00780eb01ea014c043406780da003c03b81c9030a039c033807501ea03bc0434075865201d2033c0e700ee07242e78067030a01c404b81f480e301b40e4818500e1025e0e781c528e2435c96c407594d634dc0c081450282435c03a91f11b3e0572043c0770392025c04382b704f2032204bc0770392173c0c286a102a212e42aa8b3f004212e42aa85cf167e009cb26842308fe2f640c4408781d607240c2808d0972155414f815300e2136c07382cb1046229c1bc407d81de003c0758053ad260582024ca6103e2390a00dcff3089e06442544017802e1c84190877f05e634a4a9e8355198a4c0c14186192b19005e00b8321005a00e4a9e8245046e00341aa8d2919e21c94bbc82bf24ee0bd40888049003626cc0eb8315097e47641ce4017864200b401c953d048a08dc00683551a5233c4bbc82bf002e012425f81cc809303c43a1872501360814513821b0326170460e94970d6e021c09c877d0a66063a00bc02d007234a4392801701c608d4156402d86425de419995db00a601f401689f5009100b619983212ef200b203ec33306425de403e802d940200b203ec053078e48b412282e480e712e4224405385ee0ccc19f922d0482576c43b83212ef249dc17580af0059012601c8727245a0944102800d048a0cfc15f819b01360c8469c82f705de044402982150436064c024908280a7397425f835e805b00e4016814b299500b601c800d064200b404b80a5055e0d04120818d274209b4891826b0e0a1d7403e801b084a14e40298588805b0c8401c802d1a7200e400882552459014e3c481dd263900b615f8039001a026c19080e50e82576c07880f501d6014c10d86b3005a01dc4658c8f1186241c918820b26a605840f58226805b1acc1908557005a496c039828f2cba3a7420a8253231d01ce2ab832104ea060c039814d0982029c20a853e80a7003404d874101e21a8c3a6882500d2083485f82cf058e59c40fa404181562bdcbe68bb0807302dc01c8fb704920c84a8793b0807300e405b8041057e47cc12483212a1e1abc23380bb01c6037402980c70d3102ee15f91f304920c84a8786af08ce05e406a86990a6e014a020c0b7057e47cc3578467029a0afc1248ae905ae1abc05d817900820f5205bc0b70326066c078821b001a026c17f80f502d6054c07288cb119222b446188a3202a21f407480d703ea0234086936b27ce03ac107810903d20e9435a84a10aba0dcc22740d782a6003407a81612ce20c0c07584b90ab604cc9e540b781ae02dc07240d7801a026c13c80f10336023406b88c911ea241c45c800d01ea0394a4781a7040a5eb410540d7811a0afc13c800d01ea039406b931715e609040b080db034a043c07540db80ee0c84bbc814b01b5035e13c8153001a07d403b83212ef20cac1a9835101ae0d9c0d280dbab6e157435985f9089e01cc20a80a681af0394420883f103a3ecc16782cb040a1b8c3b597ad033d02de006874101360c8413c80f1016e232447a82bf078e241c45c9231041502de03b883b0f163dca044c1b101ce)))) (q (q (ReplayFast.packedGroup 6 0x241998325005613a409f8041205e13dc02d8061145e285cb778719096e15ac1548741056e01cc2778211110e0814bd488da80eb03bc00484e900562ec40228325027e01c4016804100b601845df916b066601cc108820504e101ce004856b205e13dc410881b117a3ecc4428fc50eda0864195827680e300b4020802b059a51145df4045805a05a4022402d80120104015930f1ece4b4c3218069005a13a416d8bb1145e2fc408481b480cb0f746af402d8012019496986431ece4c3c016802b0b160b6c034807117ba04240d7407180125a4c0b18333001d00b6004802b0b160b6c03492d30c863d9c0178bcb17721d04016406580124b4c3218f67261e00ac0d882db008201a4030874100ca2ee4016c20d21062e2485b802d17850196004805b005601a40d882db205e13dc07784b7146e0834084827d00ca4afc35b8883147e2094b46821080c300bc020802b179603bc522405b805628940778ba680b30024817812d001213a40048787064a0e1c9688009225a030c25884a900a21b8435a8db1017e0884334402f80b20184017806b00b501860308cf500ba018c228897280b701c4004802b00b603bc4c282f880e30024030900d00df40bc27b812704c50186004900d259240bc20090551c8a0be202dc009008224c417c40598012010402c92c9145d016600492c9005602445658bb105b640bc27b80ef2caa0156411888109a612dc5ea40538e2e1c645f1404183a20102027c56b17ed01169688008808300241938787070e0ac4017902f024e27b40284039a5f657da017c13f001100b62ab8cb880572a9400440219e663d441ee8f3e80370024b658f40802f13ac5f1400f80d20834567400da5920026004883b001d00260068765001e0024031976923a900260078009002e174c2aa8176802f049c9a4800e801b003400d801701d5006e004800f2f1601040b240178012003c0728107008100362c58009001e003400b978b266e068cb0684190089005e02080e0801b109c02080e4801300ac0e480090136003c25c84dd00350026004802f01d5002601080090072032400b800d0e8223d47d9905902c1006e10d801b058e00bc076821b00360b1c01580c504361a9c0358547005e0024016401b8042002401c8009037a006c04d802f0056002410d800f039207ac46c806110da09a402794fb087e082c078840b0d5e0162027c6a700a500be00480210072003cb1c8009037a00ac0e4809b0e9a211c41280f501ca005c01581c9001206f447a908d1e220322015c00f097208249a4401baa3a003a006c0e50013003cb38800d04160154006800f008259c4332822f0ac21ad47f68f3d001204a4685400982c2002410d8041001a003cb388665045e158435a8fed1e7a00ac00d80f1254e01a2015c02101d606941538e95025e3e4200dc185008200ac007400980120322006c723001e0104b38800d00360214078401b8ce201040078561001212e40e382de801b010435a830b0019005e0108152801b086c004809b02660202004c16100821ad40078561004201d4b38801b001a00bc0788193009e086c04d87431192228c94280eb054e005c10181390cde054c02d8d931e7a00240978e9480b7008404d800f2ce2086c09c815329f600241ee859e809f008410d809b0e8622b480a88cb116623d441e85c1001e59c4105822f2aba016ca4c82c3057a054c075816101ea52fc154871b01d20e3430b402f8082003c2b081bb009e01ca010c00f005e003c41d802080db00444504059897215548ea97251b0d011600785612ce21ad49429349003611fcb06402d81ca058411380ea804300b401086b300421a8402c82130089016635a8021801e016425c802080cf14746c8405980b2019c2a181c9008b01b4040402180b200840f58e07001d0086007802100b20bdc02284b904661554033844900da3ac2022c4b90aaa1c9c254926d197e210c27091d52756018c2389217230a136c93493a906fa0fd402282dd2c8901b6183806880cf008496d9485001e008496d85cd0e4e4bec896910b000e36f417b9165012a09340a793aa80b3008400785612ce2016451d926a80b3003cb3880212eae019c110805880cf026c09c821b01e22e24034406181c20524113811a80b3158425c841d1b0e5caa029c2692ab9008601081db00c21acc105866d060a17ec029805880c359c40074059895207ac7c6805585520582029c229001d00860078021005f01042b082d280430394010809b0e82076410596fb0cce0c9410d85bf001e0584075806901fe0c1ca4b81250d421584b388fed0552020c75d40218e820764b7d821b001e03ac03480ff2eae0492008c0a12061003e0c2800f00420c7c00889f501c90046010800d005e03ac16d808d00221d0446c888102c207d491140218192023401080f50e8a0044941402181921d1401782db004200443a6882510620162017c021005e003c04686b100c2032409d8161036240ac4118881096e04dc269402f804215740078789011a00bc14980c8805f04c404d8161043612dc0d8902b10462204713810909ad0086007808d024a152c008804101ca1d043a68825004200bc075816f02c10086046800f01ea595401680c8801f003c07a8153013600440fa94632a4203240c580390082093c0758d5527ed003e00881530042) (q (ReplayFast.packedGroup 6 0x182401e81f31eaa018410b40d1a3e201dc93b8eb3007a4faa050c0a9012a11ec0368b8c80ef1a6c34f87510df6016203ac0a900123d4c07b8f5700fa01a40078c7d00de015c07886b91eaa01c480980770142018407f807480fb02a404a80112ed245ec87f804f83520342004c0a900122f8c0278c10806b442c759400981e23d5401a80a90da603e407d807d00d202a4369846700821a440588eb3221600f40048d81042e0ab40bc82471f522ffa07cc5670ea21d7434491d300b1010605492770a1e0a7403d81fd04461d4402c40358ace02a47ab80f91e72137c01a8f1f0d72584417181fd00f6375c02c84ed0ea208945f3403581e23d540548041006a1d4407d4035806a03ee03d80588083018402040358eaa49dc01a9275009103e60788f552dba01ec02c87510ea603e47968f43015211cc007844f08522e145bc856b173503e61ff83da81e3190c07840f78022483a07ac1b3054e2ec2079ca2f00d6281a078c07b00b503b6aca8bd480135f8c00440eb82560022074c15f001100ae0159040804b00ac01240e7851a0022072c02b201d038e01590ba81c300ac83540dd80563ef206dc02b2165036608b800881af3b5400440d59f560022069cf41001103465b38008819f36dc00440cb80563c2a064c02b19ad03167b58008817f492400440bd96a2002205dc02b276102e6bc78008816f00ac85640b180565b6a057d729001102ae015941c8153240400440a78056580a050c02b2b2d0276a6c80088137540c0044097a01a0022048c02b0ee5023601590328113406400440879fd20022042c52700110206292800880ff1dfc004407d8e66002203dc721001101e638f800880ef00ac576407580562c42039c02b056501c60158b1880df00ac58b40678cc20022030c6630011016e39e800880b31cec004405780562c2a02ac02b163d013617d8008806f36ec0044031805a285a007c00900aa00dc33180571d62149c4808069001e0834604400f80d2015c758820d001200ac03480550a4e240401b86630cc2015c75880591ea2004c5888d9f00623bd49d0822d001e000419896111e3900c6004802b00aa00dc33180571d621abc5888661006204d415090f302ce0004007804d07a90166004802b00d201542938901006e198402b8eb10da65b6c77a822d00021abc28781fd044900de01b8f4e80af002402a96950012015401b8f4f0cc600c439080571e9a00f429982ac80af002402a85271e9600dc7a7805709ce0ffc79b4057801200ac02a80310a4e1c8439d87511e9600dc7a78663278a4b24102813518f22c0c034970717de2f54469858d01fe52645638b7917ce10746ce80d4806f00240b880548063002402a852702be00240188055249200dc76c9277000201a4026c02b1d6208b485e8ef4806f00ac0188eb100aa38ec0f38069009a0004023822d1dea0ffc9d880571e563cdc148803707163c74100880904750136004803100aa149c924804d006a1d54390873a809b00240188eb100aa198c293890124921abc3698f51041a004a01ac02b070500c6015800900aa198c94793c51366013401481f10002011c0f98ed903c60b142938f4b120238ec1ff8f2b1e6e0e2c02b803104020b9c40488570476559478e8f4d165e4b240084031801238ec02a80570502149c7a58031006a343c6b0825f022a048c77a8dd51ce602c427581ed0bee0d5c78e8f4d08da451c7a8405781a2033c6ea81151ac10136026805580aa4bec687405580aa0484093812d1baa35848d08e7280ab002401580550e3e045c39d87510eaa4bec04190d280ab015402c800100b6015c758405b80aa37b41ed4059801223ec0af4057a5f6343c02b80c103ca3bd202bc0551eee014202acf371e96055c79540458a3e0022020c2a917dd00be0338e06805b01a4004802d25922ec2016c02d0056002417d8ba7054e2bdc0db802f0e4201040228bcb0efe403402a85670ef61ddc9f794a706562afc31a82b72cfa564440f813516de08341748557177214f432e934280ab00ac00486430efe2e9c1538af7036e00bc39092e111462294455881d111222ec423836706d60cac3bc805715d21b1402a40578012190c5e18b891772032c32e8055842245ac5df822d1f890116015800905f60a9c57b81b70e4219fc9108abf06560afc09082ee80830024015858b120239d45e581e1209e070a016c009005e1c845d382fb1b6e2d4429392491772190c480873b177e2e245e587510e362f0c2b5802c805f02e4004402d80562bdc02b8abf06622a8c83b402b80120bf4034800900b6011409f833325a2190c02a806f01f20b54020802b059e081419282708057002409f802d005e40bc27b802b1042206c41188bd1f6622144409223177e45ac5e58abf0e3615aca74876d09de3f1427a8289066e034c1964041801204fc022805b00820ccc02c802b09d20b6c81784f700e2208c4408ba700c2134a037c009027e0ccc02c92d100b601ba038c00900b60ccc8158ac680c3002409f802d205e13dc3778dff047a01846b083dd16f2357c35885571fd901860048127205d01560048333005613a416d902f09ee2ec402a83a680830024199802b09d20b6c020902f09ee01845d8816d14390186004833300822894015804113c25a4c50b405b805a010403a8a3d001201d4022813f00e2) (ReplayFast.packedGroup 6 0xac00184b1000a021497d8121018e1e6c545866901d5000e0028045000e021409080c7014e014400c879b2c22000401583db06560b6c255866921960054001802103321d04304806f21863f3a003c005010a01ec01e812100a2001c063802705d6002c0534027aea2411c9e04017807e05cc04e401597fa12a4af6800e802719a404b4011810a0012004c081000b015c3a080a9009201ec06a800100b2016c004801500aa0184029803b0146116c06e80050d6e11dc24084830da6003c3388013002200cc1c780170ed23be4484827b004e1394017809105da0ad4466860f03de023c170402fafc24e842ee97ec804f0e3c16c885710ca104a00bc4e700f1004e03d8059000a00ec23e8477004d001601d8015000a159c009849b002d004e002803b01ba035403a807b002a0ffc02d400580f6005402d83ff007601ec00a80590ea21d54065875300263d6c23a847b00820014017951d097200640ff400580f6016c00a80610076026405480050056004c7ad819508ea11ec02a8041276e035402b805305b63fda020c07b00b2009e3a993fa802701ec02b801500aa014c002832b2046241c054803b0056026402d80610c86035400480272ce2126c00981950909004e14280131f4a083404584cd0c7d009e03d803b01ba116c04c805b002a018402a864301aa0024024800100ae02a401380110066003c1c7861100820b840ca8857050a004c43293a50115001603d805900760374052805b002a01843aa875101aa01249e48bff070a001414c86970816105c008403b807601c400a807b00b6101400bc017001d00ee00a8055015202c40364017802a01ec02d83ff00aa01643a980d5001201240008047018e4f04126800b1f3200ec9938f3b002e376201dc3ff00c2163c5d88acb00ce1334021807720fa00ec9b2810280cf3c9c0398f32808f005403d805b07fe015402c87530092000402380d50012046408a84e300ce2ec403b84cd01de3c9c7998e6d1e5e11ac14480b3028501de6b18d671abe01ce273861117c501c606a8049015227fa036c07b00b60054030805500b21d543a880490152432c8978bff0009005603d805901aa00d400a40678b2e163c73b404f8d6a1162024c06d0092036c06e90e8809301b4033807b00b21d543a8805b01aa013c024406780f6016c06a927704a6019c00a406d80f6035402c805b0ea21d54036927700ce02dc00a406d800e09ca02bc057015203540368bfd17de13e4b388bca80af015c036c0d50011015e06a80a917fa0a9c0548bee809f018400a40278952015406480330c22009c2738be280831adc22e840b002a01540548ef9016a09fc020800124ee01cc9bf8edd00ee028460b89af00e20cd41988297210a08fa020c6b70c123d641ff93271e5e10a45c84027802a0154054926d1be63be436d8f5b00e6000430484051eb100460548075002249b46f98cbf20963d12008c0a90012005402a803300ea01f40078057004e000413d80110082025407b8f4900da11ec027858911ba06a46ee40419eb63d14369868925ee437411140118152005402a802700223d6c7a286d30d12437462e807b05da016402d82c10eaa018453040278152009c008829d1eb5009e02a927704560064011802700f6016402d875100822d747a4957f1eb5015e00780a90012005402a803300ea01f402b8083010e000403980a180220a6c79040878c222fdc0378c110b2a1d0457380cf2185020e00a8055001e015c027800901520cac04184eb014201bc608808706622b5403d93c88143005402a800f00ae013c3088001010f005402a80a900e6004408c8dd881070cac35b8be317de02ac35c8d5917cd013e0548e771ce2004423d85d7009e162202bc6b700aa02a4004859717fa2f5402b8bf7286e014c27283630c1a18446cf8e7f00020ad415b961123762b2a03ecef31df211ec04a926d00da03dc2eb8589001e397c77e8eef03520a2c46e8dbe80eb005402a80330012139c5f18075001e01e62c78bd480eb01540548df30db601cc202819880e749dc823807b1c860162019c0150066003c20280bc80ab019c04340339de202d400a8009015200cc2cb858f1cde3cec04a904f02ea01b422d8f3f1e6a02fc02a8493172221c443284110d722e6a02acf3508523c9a019c01500d23bc405a80a917fa2e145ea8057133a0a8c02a8e6f00e611842b9803321a101ce0548c751e7602540368f35019e02fc0748429085610b45f8844b17ed015600a80691de2015c151899d134202d405481ad0772015479d809522ba023479f807b032a016c033943680ab1184155886f21a1005600480550952003c00a815525f63c9c7f98d0d16f20a9c5c24055a5f6002403a807300a901d67f98a2880e74bec00a815705a2003c79880c320e212c42388381231d015672280091e4e055415d800f00063f8c00c8d9301ea03b45d340098012015403c80590eaa1d44043806701b24bec035c08304e90156004808700ce01e402c803581ba030489692fb01c5002605480091ea6025400880f700e63d5c03480351db601ac02a80a11e8601dc33d8c1680d702a40048f53012a004403980f71eae01f403480351db6003c63e807501423d0c06894370cf603c403d8f5500b201ac3a88753089e2e4a035c06b01fe018400940359dee49dc00080351d66))) (q (ReplayFast.packedGroup 4 0x224310812105d500260328d5c800300240004003804601ec126961101bd00060008011000a049c09692fb06524c52000c005010a000400180e5000a049c01f801b00160114090803125f6042400c400bae0e038473b40018006006c00280450062009400080ef146d0006002804500620b6c005810900d2000416381b5145d0006002812d0242000c00e8069058e14b431080010172538404680a7287e442c1a34025800600140228031025a049c00d8d3b01c204246ae400b8006006c002812d024e002c02f805d00c62c4c68684511235002e0028121002a002c00ec0b701760a4405c401580f600144d9801e80174bec0568003001e0094002812d024e0484022801d00161d7c3b0832104d6013c01080f3002a466c29a826e803b354472f8cfd234236fa005c00300d24bec002812d024e0484022807b004e08b413a826b003a000435a80210c3a03cc00a800b0a6609ba013cd471b5e3adc72a80cd030e118c13f832c804b4bec07587510eaa00d4035402180f64fd4178825b05d5005600a80f3005a2c4c07780251ab500666e88d5d1a124684736400799be03ca001c007000a021403d812125f6031c00182bf0226026c1789751246a49dcbec92f480070014090808525f6001c03d800301720bbc16097a08007001c0028085014e) (q (ReplayFast.packedGroup 3 0x39c1e9835d0182002c0008003018a025c31380e7072a186c152800700fe034c4d99656800f00041aa83770041000e000800b06aa001403f812125f6007400180d3002a001c0008355012e09ac010868d060202bc36282dd04ce0e6a003c001000a048400e92fb04d6459c0104003800a04840008013018e1e6c0008003013a4bec002800d012e005c0078127001204b4090807b006e007c1788f6d083214d401c8006800700040028121018e000c009800b06b601ec00882f10582006404c804b0dae00a42118f6c8033442c3cd4011806e48d41c8400b800a000403d800b024202e440781f701ad002e0028001012e) (ReplayFast.packedGroup 1 0x268005010a0034000805d00c6024c04f8e45096234344b940018002025c0058003018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37766 : (runProg 6 (evenMask 217) (s37766,get4 s37766 0) p37766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h84 h86 h90 h91 h98 h107 h109 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s37766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),Z5006,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1861,(R (R Z5854 u56 56) u120 120),Z1861,Z1861⟩,⟨(R Z2611 u98 98),Z7277,(R Z2611 u98 98),(R Z2611 u98 98)⟩⟩,⟨⟨(R u7 Z304 7),Z3713,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6562 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2743,Z7457,Z2743,Z2743⟩⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,⟨Z1461,(R Z5620 u107 107),Z1461,Z1461⟩,⟨Z2248,(R Z6984 u98 98),Z2248,Z2248⟩,⟨(R u121 Z2961 121),Z7701,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z704,(R (R Z4577 u56 56) u120 120),Z704,Z704⟩,⟨Z1655,Z5733,Z1655,Z1655⟩,⟨Z2435,Z7166,Z2435,Z2435⟩,⟨(R u126 Z3293 126),(R Z7815 u98 98),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u27 27),(R Z5024 u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u109 Z1911 109),Z6086,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2646,Z7302,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z330 71),Z3757,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨Z2067,Z6694,Z2067,Z2067⟩,⟨Z2772,Z7483,Z2772,Z2772⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4087 u107 107),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u126 (R u86 Z1535 86) 126),Z5652,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2285,Z7021,Z2285,Z2285⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7738 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4664 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,(R Z5755 u107 107),Z1717,Z1717⟩,⟨Z2482,(R Z7194 u98 98),Z2482,Z2482⟩,⟨Z3333,Z7845,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1051 86),Z5053,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1948,Z6218,Z1948,Z1948⟩,⟨Z2665,Z7365,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3799,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5550,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6896,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2850 u56 56),(R Z7588 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4187 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1581,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1581,Z1581⟩,⟨(R (R u109 Z2347 109) u125 125),Z7077,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7754 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4907 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1779,Z5782,Z1779,Z1779⟩,⟨(R u57 Z2512 57),Z7239,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3656,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1115 86),(R (R Z5129 u84 84) u107 107),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u7 Z1986 7),Z6394,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2700,Z7435,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z430 65),Z3854,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),(R Z5589 u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2187 u98 98),Z6923,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u57 Z2940 57),Z7656,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z678 u30 30),Z4487,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1606,(R (R Z5706 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u126 Z2391 126),(R Z7132 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3209 126),(R Z7772 u98 98),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z808,(R (R Z4976 u56 56) u120 120),Z808,Z808⟩,⟨Z1819,(R Z5806 u107 107),Z1819,Z1819⟩,⟨Z2560,Z7258,Z2560,Z2560⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3521,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z873 26),Z5010,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1865 u98 98),(R (R Z5861 u56 56) u120 120),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2620,Z7284,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z312 7),Z3719,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,(R Z6610 u98 98),Z2035,Z2035⟩,⟨Z2748,(R Z7464 u98 98),Z2748,Z2748⟩⟩,⟨⟨(R Z515 u12 12),Z3883,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1471 u30 30),Z5632,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2256,(R (R Z6993 u28 28) u98 98),Z2256,Z2256⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7711 u98 98),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4585,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5737,Z1659,Z1659⟩,⟨(R Z2452 u107 107),Z7170,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R u126 Z3306 126),Z7823,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3591,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u91 Z961 91),(R Z5028 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1925,Z6126,Z1925,Z1925⟩,⟨Z2651,(R Z7335 u98 98),Z2651,Z2651⟩⟩,⟨⟨Z334,Z3763,Z334,Z334⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z5518 u56 56) u120 120),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R Z2077 u120 120),Z6884,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z2795 u22 22) u56 56),Z7487,(R (R Z2795 u22 22) u56 56),(R (R Z2795 u22 22) u56 56)⟩⟩,⟨⟨(R u76 Z588 76),Z4099,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 (R u86 Z1546 86) 126),(R (R Z5660 u56 56) u120 120),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R Z2289 u107 107),Z7032,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3071,(R (R Z7742 u28 28) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z749 71),Z4689,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R Z5759 u107 107),Z1724,Z1724⟩,⟨Z2489,Z7199,Z2489,Z2489⟩,⟨Z3373,Z7850,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z1058 86),(R Z5104 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1960,Z6302,Z1960,Z1960⟩,⟨Z2670,Z7378,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z370 71),Z3806,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5566,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2147,Z6900,Z2147,Z2147⟩,⟨Z2864,(R Z7592 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u109 Z638 109),(R Z4385 u107 107),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u91 Z1585 91),Z5689,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u62 Z2364 62),Z7091,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3182 62),(R Z7758 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z788,(R (R Z4912 u84 84) u107 107),Z788,Z788⟩,⟨Z1790,(R (R Z5786 u56 56) u120 120),Z1790,Z1790⟩,⟨(R u57 Z2522 57),Z7244,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3425⟩⟩,⟨⟨⟨Z269,Z3670,Z269,Z269⟩,⟨(R u86 Z1121 86),(R Z5141 u84 84),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u7 Z1993 7),Z6434,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7441,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u26 Z446 26),Z3861,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u91 Z1387 91),Z5598,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2196,Z6939,Z2196,Z2196⟩,⟨(R u57 Z2944 57),Z7674,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z684,Z4515,Z684,Z684⟩,⟨(R (R Z1630 u30 30) u64 64),Z5711,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2406,Z7140,Z2406,Z2406⟩,⟨(R Z3232 u64 64),Z7781,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4987,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1824,(R Z5812 u107 107),Z1824,Z1824⟩,⟨Z2576,Z7262,Z2576,Z2576⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u22 22),Z5015,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1895 u45 45),(R (R Z5867 u56 56) u120 120),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2632,Z7288,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z3727,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5177 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z6638,Z2052,Z2052⟩,⟨Z2758,Z7469,Z2758,Z2758⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4049 u84 84),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1487,(R (R Z5640 u56 56) u120 120),Z1487,Z1487⟩,⟨(R Z2267 u12 12),(R Z6997 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u57 Z3019 57),Z7717,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4599 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R (R Z5744 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2461,Z7179,Z2461,Z2461⟩,⟨Z3319,Z7828,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,Z5040,Z977,Z977⟩,⟨Z1929,Z6154,Z1929,Z1929⟩,⟨Z2657,Z7339,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z3778,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u86 Z1222 86),Z5535,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R Z2081 u120 120),Z6888,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z2815 126),(R Z7526 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z4112 u56 56) u120 120),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1557,Z5666,Z1557,Z1557⟩,⟨(R u109 Z2332 109),(R Z7043 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7746 u28 28) u98 98),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z768,(R (R Z4711 u56 56) u120 120),Z768,Z768⟩,⟨Z1732,(R (R Z5771 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2501,Z7211,Z2501,Z2501⟩,Z3382⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3637,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u86 Z1103 86),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1972 u98 98),Z6330,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2680,Z7388,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z398 1),Z3823,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1368 91),Z5575,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2157 u58 58),Z6910,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z2869,(R Z7596 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z652,(R (R Z4411 u56 56) u120 120),Z652,Z652⟩,⟨(R u91 Z1590 91),Z5693,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2370 u45 45),(R Z7118 u28 28),(R Z2370 u45 45),(R Z2370 u45 45)⟩,⟨(R u126 Z3201 126),(R Z7762 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4919 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1797,(R Z5797 u107 107),Z1797,Z1797⟩,⟨(R u121 Z2541 121),(R (R Z7249 u28 28) u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3441⟩⟩,⟨⟨⟨Z288,Z3690,Z288,Z288⟩,⟨(R u86 Z1126 86),(R Z5147 u84 84),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u71 Z2007 71),(R (R Z6538 u28 28) u98 98),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2719,(R Z7447 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u26 Z460 26),Z3866,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u91 Z1391 91),Z5607,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2212,Z6955,Z2212,Z2212⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7690 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z692,(R (R Z4543 u56 56) u120 120),Z692,Z692⟩,⟨Z1640,Z5715,Z1640,Z1640⟩,⟨Z2418,(R Z7148 u98 98),Z2418,Z2418⟩,⟨Z3245,Z7791,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z840 65),Z4992,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,(R (R Z5840 u56 56) u120 120),Z1832,Z1832⟩,⟨(R Z2584 u58 58),(R Z7266 u98 98),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5019,Z917,Z917⟩,⟨(R u109 Z1902 109),Z5871,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2640,Z7296,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z322 71),Z3750,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2056 u56 56),Z6678,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2767 u125 125),Z7479,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z4079,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R Z1497 u125 125),(R (R Z5647 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u76 Z2281 76),(R Z7014 u98 98),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u57 Z3030 57),Z7729,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4619 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R (R Z5750 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2475 u64 64),Z7186,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3325,Z7836,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3610,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1038,Z5046,Z1038,Z1038⟩,⟨Z1937,(R Z6194 u28 28),Z1937,Z1937⟩,⟨Z2661,Z7349,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z362 71),Z3784,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5542 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6892,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2836,(R Z7544 u98 98),Z2836,Z2836⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4155 u84 84) u107 107),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1574 u27 27),Z5671,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7064,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3119,(R Z7750 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z778,(R (R Z4724 u56 56) u120 120),Z778,Z778⟩,⟨Z1737,(R (R Z5776 u56 56) u120 120),Z1737,Z1737⟩,⟨Z2505,Z7233,Z2505,Z2505⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3645,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1108 86),(R (R Z5118 u84 84) u107 107),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z1976 u98 98),(R Z6362 u28 28),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2687 u56 56),(R Z7413 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),Z3833,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),Z5583,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2162 u58 58),Z6916,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z2875 u120 120),(R Z7647 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z663,Z4445,Z663,Z663⟩,⟨Z1595,(R (R Z5699 u56 56) u120 120),Z1595,Z1595⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7127,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨(R u126 Z3205 126),(R Z7766 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z800,Z4969,Z800,Z800⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5801 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2548 121),(R Z7254 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3449⟩⟩,⟨⟨⟨(R u86 Z292 86),Z3696,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u7 Z1132 7),(R Z5153 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z6551 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2732,(R Z7451 u28 28),Z2732,Z2732⟩⟩,⟨⟨Z473,Z3875,Z473,Z473⟩,⟨(R u91 Z1427 91),Z5615,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2243,Z6976,Z2243,Z2243⟩,⟨(R u121 Z2953 121),(R Z7694 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z700,(R Z4553 u107 107),Z700,Z700⟩,⟨Z1649,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1649,Z1649⟩,⟨Z2426,Z7157,Z2426,Z2426⟩,⟨(R Z3259 u125 125),(R Z7811 u98 98),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z849 65),Z5000,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),(R (R Z5847 u56 56) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2599,(R Z7271 u98 98),Z2599,Z2599⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3512,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,Z5007,Z859,Z859⟩,⟨(R u68 Z1862 68),Z5856,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2612 u98 98),Z7278,(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨(R u7 Z305 7),Z3715,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z6566 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2744,Z7458,Z2744,Z2744⟩⟩,⟨⟨(R Z491 u90 90),Z3880,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1464,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1464,Z1464⟩,⟨Z2250,Z6985,Z2250,Z2250⟩,⟨(R u121 Z2962 121),(R Z7705 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z705,(R (R Z4579 u56 56) u120 120),Z705,Z705⟩,⟨Z1656,Z5734,Z1656,Z1656⟩,⟨Z2437,Z7167,Z2437,Z2437⟩,⟨(R u126 Z3294 126),Z7818,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u27 27),(R Z5025 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u109 Z1914 109),Z6094,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2647,Z7306,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z331 71),Z3759,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1187,(R Z5192 u84 84),Z1187,Z1187⟩,⟨Z2069,Z6698,Z2069,Z2069⟩,⟨(R u62 Z2777 62),Z7484,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z4093,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u126 Z1536 126),Z5653,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u76 Z2286 76),Z7027,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u121 Z3055 121),(R Z7739 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4681 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,(R Z5756 u107 107),Z1718,Z1718⟩,⟨Z2484,Z7195,Z2484,Z2484⟩,⟨Z3337,Z7846,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1053 86),(R (R Z5054 u56 56) u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1949,Z6222,Z1949,Z1949⟩,⟨Z2666,Z7366,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3801,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5553 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2136,Z6897,Z2136,Z2136⟩,⟨Z2851,(R (R Z7589 u28 28) u98 98),Z2851,Z2851⟩⟩,⟨⟨Z631,Z4371,Z631,Z631⟩,⟨Z1582,(R Z5678 u107 107),Z1582,Z1582⟩,⟨Z2348,Z7078,Z2348,Z2348⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7755 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z784 u12 12),(R Z4908 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1787,(R (R Z5783 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u57 Z2515 57),(R Z7240 u98 98),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3661,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1116 86),(R Z5133 u84 84),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u7 Z1987 7),(R Z6410 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2706,(R Z7436 u98 98),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z431 65),Z3858,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),Z5591,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2188 u98 98),Z6926,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u57 Z2941 57),(R Z7666 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z679,(R (R Z4501 u56 56) u120 120),Z679,Z679⟩,⟨Z1614,Z5707,Z1614,Z1614⟩,⟨(R u126 Z2393 126),(R Z7134 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7775 u98 98),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z811,Z4980,Z811,Z811⟩,⟨Z1820,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1820,Z1820⟩,⟨Z2564,Z7259,Z2564,Z2564⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z878 26),Z5011,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨Z2623,Z7285,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z314 7),Z3722,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R Z5172 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,(R Z6614 u98 98),Z2041,Z2041⟩,⟨Z2749,(R Z7465 u98 98),Z2749,Z2749⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z3885,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1472 u30 30),(R (R Z5635 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2259,(R Z6994 u28 28),Z2259,Z2259⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7713,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4587,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R (R Z5740 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z7171,Z2454,Z2454⟩,⟨(R Z3315 u120 120),Z7824,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨(R (R Z966 u67 67) u84 84),Z5036,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1926,(R Z6130 u28 28),Z1926,Z1926⟩,⟨Z2652,Z7336,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z336 7),Z3764,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1206 u22 22) u56 56),Z5520,(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2078,Z6885,Z2078,Z2078⟩,⟨(R u126 Z2803 126),(R Z7491 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z4105,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1553,Z5661,Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z7034,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7743 u28 28) u98 98),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4691,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z5760 u107 107),Z1726,Z1726⟩,⟨Z2490,Z7200,Z2490,Z2490⟩,⟨Z3375,Z7851,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3632,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1062,(R Z5105 u84 84),Z1062,Z1062⟩,⟨Z1965,(R Z6310 u28 28),Z1965,Z1965⟩,⟨Z2674,Z7379,Z2674,Z2674⟩⟩,⟨⟨Z387,Z3816,Z387,Z387⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5569 u56 56) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2149,Z6902,Z2149,Z2149⟩,⟨Z2865,(R Z7593 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u109 Z641 109),(R Z4387 u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u91 Z1586 91),(R (R Z5690 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u62 Z2365 62),(R Z7097 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 Z3191 62),(R Z7759 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z790 76),(R Z4914 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1791,(R (R Z5787 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2530,Z7246,Z2530,Z2530⟩,Z3427⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3672,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1123 86),(R Z5142 u84 84),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u7 Z1995 7),(R Z6494 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2716 u84 84),Z7443,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u26 Z450 26),Z3862,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u91 Z1388 91),Z5604,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2198,Z6941,Z2198,Z2198⟩,⟨(R u57 Z2945 57),Z7676,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z686,(R Z4519 u107 107),Z686,Z686⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5712,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2407,Z7141,Z2407,Z2407⟩,⟨(R Z3233 u64 64),Z7783,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4988 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1826,(R Z5813 u107 107),Z1826,Z1826⟩,⟨Z2579,Z7263,Z2579,Z2579⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z897 86),Z5016,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1897 u45 45),Z5868,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2634,Z7289,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z318 71),Z3729,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u56 56),Z6642,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2761,Z7470,Z2761,Z2761⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4067,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1490,Z5641,Z1490,Z1490⟩,⟨(R Z2268 u12 12),(R Z6999 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u57 Z3020 57),Z7719,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4600 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R (R Z5747 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z7183,Z2463,Z2463⟩,⟨Z3321,Z7829,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3606,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,Z5041,Z983,Z983⟩,⟨Z1931,Z6162,Z1931,Z1931⟩,⟨Z2658,Z7340,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),Z3780,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5538,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),Z6889,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u86 Z2816 86) 126),(R Z7527 u28 28),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4116,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1562,Z5668,Z1562,Z1562⟩,⟨(R u109 Z2334 109),Z7044,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3102,(R (R Z7747 u28 28) u98 98),Z3102,Z3102⟩⟩,⟨⟨Z772,(R (R Z4712 u56 56) u120 120),Z772,Z772⟩,⟨Z1734,Z5772,Z1734,Z1734⟩,⟨Z2502,(R Z7217 u28 28),Z2502,Z2502⟩,Z3384⟩⟩,⟨⟨⟨Z194,Z3641,Z194,Z194⟩,⟨(R u86 Z1105 86),(R Z5113 u84 84),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1973 u98 98),Z6334,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2681,Z7392,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z402 1),Z3824,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1369 91),Z5576,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2159 u58 58),Z6911,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z2872 u120 120),Z7634,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z653,Z4419,Z653,Z653⟩,⟨(R u91 Z1591 91),(R (R Z5695 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7119,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R u126 Z3202 126),(R Z7763 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4920 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1803,(R Z5798 u107 107),Z1803,Z1803⟩,⟨(R u121 Z2542 121),(R Z7250 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u86 Z289 86),Z3691,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1127 86),(R (R Z5148 u84 84) u107 107),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u71 Z2010 71),(R Z6542 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2720,(R Z7448 u28 28),Z2720,Z2720⟩⟩,⟨⟨(R Z462 u12 12),Z3868,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1392 91),(R Z5608 u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2213,(R Z6961 u28 28),Z2213,Z2213⟩,⟨(R u121 Z2949 121),(R Z7691 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z693,(R (R Z4544 u56 56) u120 120),Z693,Z693⟩,⟨Z1641,Z5716,Z1641,Z1641⟩,⟨Z2420,(R Z7151 u98 98),Z2420,Z2420⟩,⟨Z3246,Z7792,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z843 65),(R Z4993 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u4 4),Z5841,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R Z2585 u58 58),(R Z7267 u98 98),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z5020,Z921,Z921⟩,⟨Z1903,(R (R Z5872 u56 56) u120 120),Z1903,Z1903⟩,⟨Z2642,(R Z7297 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z324 71),Z3752,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5186 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,Z6682,Z2057,Z2057⟩,⟨(R Z2769 u125 125),Z7480,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z578 76),Z4080,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1498 u125 125),Z5649,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2282,(R Z7015 u98 98),Z2282,Z2282⟩,⟨(R u57 Z3032 57),(R Z7734 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4649,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R (R Z5751 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2477 u64 64),Z7191,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3326,Z7838,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3611,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1044 u22 22),Z5047,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1940,(R Z6202 u98 98),Z1940,Z1940⟩,⟨Z2662,(R Z7357 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z363 71),Z3787,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5545,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2117 121),(R Z6893 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2837,Z7550,Z2837,Z2837⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1578 u27 27),(R Z5673 u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7072 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3120,(R Z7751 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4727 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1738,Z5777,Z1738,Z1738⟩,⟨Z2506,Z7234,Z2506,Z2506⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3647,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1109 86),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z1977,Z6374,Z1977,Z1977⟩,⟨(R Z2689 u56 56),Z7423,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),Z3835,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),(R (R Z5584 u56 56) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2183 u98 98),Z6919,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2876 u120 120),(R Z7648 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4459 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u91 Z1597 91),(R (R Z5702 u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u126 Z2386 126),(R Z7128 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3206 126),(R Z7767 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z802 76),Z4972,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5802 u107 107),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u121 Z2550 121),(R Z7255 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3451⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3708,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u7 Z1135 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z6554 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2735,(R Z7453 u98 98),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z477 76),Z3876,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5616,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2244,Z6981,Z2244,Z2244⟩,⟨(R u121 Z2955 121),(R Z7695 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z701,(R Z4555 u107 107),Z701,Z701⟩,⟨Z1652,(R Z5723 u107 107),Z1652,Z1652⟩,⟨(R u109 Z2429 109),Z7158,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R Z3260 u125 125),(R Z7812 u98 98),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z851 65),Z5002,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1852,(R (R Z5850 u56 56) u120 120),Z1852,Z1852⟩,⟨(R Z2607 u98 98),Z7272,(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z864,Z5008,Z864,Z864⟩,⟨(R u68 Z1863 68),(R (R Z5857 u56 56) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2613,Z7282,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),Z3716,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,Z6586,Z2024,Z2024⟩,⟨Z2745,(R Z7461 u98 98),Z2745,Z2745⟩⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,⟨(R Z1469 u30 30),(R Z5623 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2253,Z6988,Z2253,Z2253⟩,⟨(R u121 Z2963 121),(R Z7707 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4580 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1657,(R (R Z5735 u56 56) u120 120),Z1657,Z1657⟩,⟨(R u109 Z2441 109),Z7168,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R u126 Z3302 126),Z7821,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z954 91),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1920,Z6114,Z1920,Z1920⟩,⟨Z2648,(R Z7322 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z332 71),Z3760,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1199,Z5510,Z1199,Z1199⟩,⟨Z2071,Z6702,Z2071,Z2071⟩,⟨(R u62 Z2780 62),Z7485,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z4095,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z5656,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u76 Z2287 76),Z7028,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7740 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4683 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,(R Z5757 u107 107),Z1720,Z1720⟩,⟨Z2485,Z7197,Z2485,Z2485⟩,⟨Z3341,Z7847,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3618,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1054 86),(R (R Z5055 u56 56) u120 120),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1954,Z6226,Z1954,Z1954⟩,⟨Z2668,Z7367,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z368 71),Z3803,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R Z5555 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2141,Z6898,Z2141,Z2141⟩,⟨Z2862,(R Z7590 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u109 Z632 109),Z4379,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1583,(R Z5679 u107 107),Z1583,Z1583⟩,⟨(R u62 Z2360 62),Z7081,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7756 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4910 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1788,Z5784,Z1788,Z1788⟩,⟨(R u57 Z2518 57),Z7241,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3422⟩⟩,⟨⟨⟨Z247,Z3663,Z247,Z247⟩,⟨(R u86 Z1118 86),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u7 Z1990 7),(R Z6411 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2713 u120 120),Z7437,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z436,Z3859,Z436,Z436⟩,⟨(R u91 Z1385 91),(R (R Z5595 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2191,Z6935,Z2191,Z2191⟩,⟨(R u57 Z2942 57),Z7668,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z680,(R (R Z4503 u56 56) u120 120),Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5708 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2394 126),(R Z7135 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3211,Z7777,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),Z4981,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,(R Z5810 u107 107),Z1821,Z1821⟩,⟨Z2572,Z7260,Z2572,Z2572⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z879 26),(R Z5012 u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1893 u45 45),(R (R Z5863 u56 56) u120 120),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2625,Z7286,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z315 7),Z3725,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2045,(R Z6622 u98 98),Z2045,Z2045⟩,⟨Z2755,(R Z7466 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z3886,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1484,Z5636,Z1484,Z1484⟩,⟨(R Z2264 u12 12),(R Z6995 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7714,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4595 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5741,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2455,Z7172,Z2455,Z2455⟩,⟨Z3317,Z7825,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,Z5038,Z971,Z971⟩,⟨Z1927,(R Z6138 u98 98),Z1927,Z1927⟩,⟨Z2655,Z7337,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),Z3774,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),(R (R Z5529 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2079 u120 120),Z6886,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z2806 126),(R Z7512 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R Z4109 u56 56) u120 120),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1555,(R Z5663 u107 107),Z1555,Z1555⟩,⟨(R u109 Z2325 109),Z7038,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7744 u28 28) u98 98),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z758,(R (R Z4699 u56 56) u120 120),Z758,Z758⟩,⟨Z1728,Z5768,Z1728,Z1728⟩,⟨Z2491,Z7201,Z2491,Z2491⟩,Z3376⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3633,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1067,(R Z5108 u84 84),Z1067,Z1067⟩,⟨Z1966,(R Z6318 u98 98),Z1966,Z1966⟩,⟨Z2675,Z7382,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z389 1),Z3817,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5573,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2151,Z6906,Z2151,Z2151⟩,⟨Z2866,(R Z7594 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u109 Z644 109),Z4399,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1588,Z5691,Z1588,Z1588⟩,⟨(R u62 Z2367 62),Z7107,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7760 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u76 Z791 76),(R Z4917 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1792,Z5788,Z1792,Z1792⟩,⟨(R u121 Z2535 121),Z7247,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3428⟩⟩,⟨⟨⟨(R Z271 u22 22),Z3677,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u86 Z1124 86),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u7 Z1996 7),(R Z6502 u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7445 u28 28) u98 98),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u26 Z457 26),Z3863,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u91 Z1389 91),(R (R Z5605 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2207,Z6943,Z2207,Z2207⟩,⟨(R u57 Z2946 57),Z7684,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z687,Z4527,Z687,Z687⟩,⟨Z1634,Z5713,Z1634,Z1634⟩,⟨Z2408,Z7144,Z2408,Z2408⟩,⟨(R Z3234 u64 64),Z7787,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1829,Z1829⟩,⟨(R Z2581 u58 58),Z7264,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z909 86),Z5017,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u109 Z1899 109),(R (R Z5869 u56 56) u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2635,Z7290,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z320 71),Z3732,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5181 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2054 u56 56),Z6646,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2764,Z7472,Z2764,Z2764⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z4071,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R Z1495 u125 125),Z5642,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2279,(R Z7009 u98 98),Z2279,Z2279⟩,⟨(R u57 Z3021 57),Z7723,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5748,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2465,Z7184,Z2465,Z2465⟩,⟨Z3323,Z7831,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3608,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z994 u4 4) u28 28),Z5042,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1935,Z6174,Z1935,Z1935⟩,⟨Z2659,Z7342,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),Z3782,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R (R Z5539 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2083,Z6890,Z2083,Z2083⟩,⟨(R u126 (R u86 Z2818 86) 126),(R Z7529 u28 28),(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,⟨Z1563,(R (R Z5669 u56 56) u120 120),Z1563,Z1563⟩,⟨(R u109 Z2336 109),Z7051,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3117,(R Z7748 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z773,(R (R Z4721 u56 56) u120 120),Z773,Z773⟩,⟨Z1735,Z5773,Z1735,Z1735⟩,⟨Z2503,Z7227,Z2503,Z2503⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3642,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1106 86),(R Z5116 u84 84),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1974,Z6338,Z1974,Z1974⟩,⟨Z2682,(R Z7401 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z415 65),Z3825,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1372 91),(R (R Z5578 u56 56) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2160 u58 58),Z6912,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z2873 u120 120),Z7636,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z654,Z4431,Z654,Z654⟩,⟨(R u91 Z1592 91),Z5696,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7120 u98 98),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨(R u126 Z3203 126),(R Z7764 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z798,Z4966,Z798,Z798⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u121 Z2544 121),(R Z7252 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u86 Z290 86),Z3692,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1128 86),(R Z5150 u84 84),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u71 Z2012 71),(R Z6543 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2722,(R Z7449 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u76 Z467 76),Z3873,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 Z1393 91),Z5613,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2214,Z6971,Z2214,Z2214⟩,⟨(R u121 Z2951 121),(R Z7692 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z695,Z4549,Z695,Z695⟩,⟨Z1643,(R Z5719 u107 107),Z1643,Z1643⟩,⟨(R Z2423 u45 45),Z7153,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3257,Z7793,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z845 65),Z4995,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1849,Z5842,Z1849,Z1849⟩,⟨(R Z2586 u58 58),(R Z7268 u98 98),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u27 27),(R Z5022 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u109 Z1905 109),Z6030,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2643,Z7298,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z325 71),Z3754,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z6690,Z2058,Z2058⟩,⟨(R Z2770 u125 125),Z7481,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z579 76),Z4081,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1499 u125 125),(R (R Z5650 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2283 76),Z7017,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z3045 121),(R Z7736 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4661 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1706 u98 98),Z5752,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2478 u64 64),(R Z7192 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3327,Z7843,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3613,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1046 u22 22),(R (R Z5048 u56 56) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1943,Z6206,Z1943,Z1943⟩,⟨Z2663,(R Z7358 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z364 71),Z3789,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1254 57),Z5547,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),Z6894,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2842,(R Z7568 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z626,(R (R (R Z4179 u56 56) u84 84) u120 120),Z626,Z626⟩,⟨(R Z1579 u27 27),(R Z5674 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7074 u98 98),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3121,(R Z7752 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4728 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,Z5778,Z1765,Z1765⟩,⟨Z2507,Z7237,Z2507,Z2507⟩,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3649,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1112 86),(R Z5125 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u7 Z1981 7),Z6382,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2694,Z7433,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z424 65),Z3837,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1378 91),(R (R Z5585 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2185,Z6920,Z2185,Z2185⟩,⟨(R u57 Z2938 57),(R Z7649 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z676 u30 30),Z4467,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u91 Z1598 91),Z5703,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u126 Z2388 126),(R (R Z7129 u28 28) u98 98),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3207 126),(R Z7768 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z803 76),Z4973,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u121 Z2551 121),(R Z7256 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3452⟩⟩,⟨⟨⟨Z295,Z3710,Z295,Z295⟩,⟨(R u7 Z1137 7),(R Z5155 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z6555 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2740,Z7454,Z2740,Z2740⟩⟩,⟨⟨(R u76 Z479 76),Z3877,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1439 76),(R Z5618 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2245,(R Z6982 u28 28),Z2245,Z2245⟩,⟨(R u121 Z2956 121),(R Z7696 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z702,Z4567,Z702,Z702⟩,⟨Z1653,(R Z5724 u107 107),Z1653,Z1653⟩,⟨(R u109 Z2430 109),Z7162,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R Z3263 u125 125),(R Z7813 u98 98),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5003 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1853 68),(R (R Z5851 u56 56) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2608,Z7273,Z2608,Z2608⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z866 26),(R (R Z5009 u56 56) u120 120),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u68 Z1864 68),(R (R Z5860 u56 56) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2619,Z7283,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z309 7),Z3718,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z6602 u98 98),Z2030,Z2030⟩,⟨Z2746,(R Z7463 u98 98),Z2746,Z2746⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z3882,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1470 u30 30),(R Z5624 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2254,Z6991,Z2254,Z2254⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7708 u98 98),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z4584,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,Z5736,Z1658,Z1658⟩,⟨(R u109 Z2443 109),Z7169,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨(R u126 Z3303 126),Z7822,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z958 91),(R Z5027 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,Z6118,Z1924,Z1924⟩,⟨Z2649,(R Z7333 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3762,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1203 u22 22),Z5515,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2074,Z6710,Z2074,Z2074⟩,⟨(R u62 Z2789 62),Z7486,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z4097,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u126 Z1542 126),Z5657,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u76 Z2288 76),Z7030,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z7741 u28 28) u98 98),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4684 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1723,Z1723⟩,⟨Z2488,Z7198,Z2488,Z2488⟩,⟨Z3372,Z7849,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3619,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1056 86),(R Z5102 u84 84),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z1959,Z6294,Z1959,Z1959⟩,⟨Z2669,(R Z7372 u98 98),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z369 71),Z3805,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2143,Z6899,Z2143,Z2143⟩,⟨Z2863,(R Z7591 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u109 Z635 109),Z4383,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u91 Z1584 91),Z5687,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u62 Z2362 62),(R Z7085 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 Z3181 62),(R Z7757 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z787,(R Z4911 u84 84),Z787,Z787⟩,⟨Z1789,Z5785,Z1789,Z1789⟩,⟨(R u57 Z2521 57),Z7243,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3424⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3665,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1119 86),(R Z5138 u84 84),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u7 Z1992 7),(R Z6418 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7440,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z440,Z3860,Z440,Z440⟩,⟨(R u91 Z1386 91),Z5596,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2194,(R Z6936 u28 28),Z2194,Z2194⟩,⟨(R u57 Z2943 57),Z7672,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z683,(R (R Z4504 u56 56) u120 120),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5710,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R Z7136 u28 28),Z2401,Z2401⟩,⟨Z3231,Z7778,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z817 1),Z4985,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1823,Z1823⟩,⟨Z2573,Z7261,Z2573,Z2573⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z884 26),Z5014,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1894,(R (R Z5866 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2629,Z7287,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),Z3726,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5176 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2048,Z6634,Z2048,Z2048⟩,⟨Z2757,(R Z7467 u98 98),Z2757,Z2757⟩⟩,⟨⟨(R Z519 u27 27),Z3898,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1485,Z5638,Z1485,Z1485⟩,⟨(R Z2266 u12 12),(R Z6996 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3018,Z7715,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z719 7),(R Z4597 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5742,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z7173,Z2459,Z2459⟩,⟨Z3318,Z7826,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R Z5039 u56 56) u120 120),Z974,Z974⟩,⟨Z1928,Z6142,Z1928,Z1928⟩,⟨Z2656,Z7338,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z338 7),Z3776,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u86 Z1210 86),Z5532,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R Z2080 u120 120),Z6887,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u86 Z2807 86) 126),(R (R Z7523 u28 28) u98 98),(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4111 u56 56) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1556,Z5665,Z1556,Z1556⟩,⟨(R u109 Z2326 109),Z7042,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7745 u28 28) u98 98),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z762,(R (R Z4709 u56 56) u120 120),Z762,Z762⟩,⟨Z1729,Z5769,Z1729,Z1729⟩,⟨Z2497,(R Z7205 u28 28),Z2497,Z2497⟩,Z3380⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3635,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1075,(R Z5111 u84 84),Z1075,Z1075⟩,⟨(R Z1971 u98 98),Z6322,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2676,Z7383,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z392 1),Z3818,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5574 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2154,(R Z6909 u98 98),Z2154,Z2154⟩,⟨Z2868,(R Z7595 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z646,Z4407,Z646,Z646⟩,⟨Z1589,Z5692,Z1589,Z1589⟩,⟨(R u62 Z2368 62),Z7117,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3200 126),(R Z7761 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1794,(R Z5796 u107 107),Z1794,Z1794⟩,⟨(R u121 Z2538 121),(R Z7248 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3689,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1125 86),(R Z5146 u84 84),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u7 Z1997 7),Z6518,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7446 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u26 Z459 26),Z3864,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u91 Z1390 91),Z5606,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2210,Z6945,Z2210,Z2210⟩,⟨(R u57 Z2947 57),(R Z7688 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z689,(R (R Z4541 u56 56) u120 120),Z689,Z689⟩,⟨Z1637,(R (R Z5714 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2409,(R Z7145 u98 98),Z2409,Z2409⟩,⟨Z3242,Z7788,Z3242,Z3242⟩⟩,⟨⟨(R u1 Z827 1),Z4990,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1830,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1830,Z1830⟩,⟨(R Z2582 u58 58),(R Z7265 u98 98),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5018 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1900,(R (R Z5870 u56 56) u120 120),Z1900,Z1900⟩,⟨Z2637,Z7291,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z321 71),Z3749,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5182 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2055 u56 56),Z6674,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2766 u125 125),Z7473,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u76 Z576 76),Z4075,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1496 u125 125),(R (R Z5644 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2280,(R Z7012 u98 98),Z2280,Z2280⟩,⟨(R u57 Z3029 57),Z7727,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z5749,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,Z7185,Z2472,Z2472⟩,⟨Z3324,Z7832,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3609,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5044 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1936,Z6178,Z1936,Z1936⟩,⟨Z2660,Z7346,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3783,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5541,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u57 Z2086 57),(R Z6891 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,(R Z7530 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z621 u45 45),(R Z4149 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1569,Z5670,Z1569,Z1569⟩,⟨(R u109 Z2339 109),(R Z7058 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3118,(R Z7749 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z774,(R (R Z4723 u56 56) u120 120),Z774,Z774⟩,⟨Z1736,Z5775,Z1736,Z1736⟩,⟨Z2504,Z7229,Z2504,Z2504⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1107 86),(R Z5117 u84 84),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1975 u98 98),Z6342,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2686,Z7407,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z418 65),Z3830,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1374 91),(R (R Z5581 u56 56) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2161 u58 58),Z6915,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z2874 u120 120),Z7639,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z657,Z4443,Z657,Z657⟩,⟨Z1594,Z5697,Z1594,Z1594⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7121,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨(R u126 Z3204 126),(R Z7765 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z799,Z4968,Z799,Z799⟩,⟨(R Z1814 u67 67),(R Z5800 u107 107),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u121 Z2547 121),(R Z7253 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3446⟩⟩,⟨⟨⟨Z291,Z3694,Z291,Z291⟩,⟨Z1129,(R Z5151 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R Z6550 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2723,(R Z7450 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u76 Z470 76),Z3874,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z5614 u56 56) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2242,(R Z6972 u28 28),Z2242,Z2242⟩,⟨(R u121 Z2952 121),(R Z7693 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z699,Z4551,Z699,Z699⟩,⟨Z1646,(R Z5721 u107 107),Z1646,Z1646⟩,⟨(R Z2425 u45 45),Z7154,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R Z3258 u125 125),(R Z7802 u98 98),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4999 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1850,(R (R Z5844 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2590,(R Z7270 u98 98),Z2590,Z2590⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R Z5023 u107 107),Z940,Z940⟩,⟨(R u109 Z1908 109),Z6046,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2645,Z7300,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z326 71),Z3756,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,Z6691,Z2061,Z2061⟩,⟨(R Z2771 u125 125),Z7482,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z4083,(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u126 Z1530 126),(R (R Z5651 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u76 Z2284 76),Z7018,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3046 121),(R Z7737 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4663 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1715,(R Z5754 u107 107),Z1715,Z1715⟩,⟨(R Z2480 u64 64),Z7193,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3328,Z7844,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1047 u22 22),(R (R Z5051 u56 56) u120 120),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1945,Z6214,Z1945,Z1945⟩,⟨Z2664,(R Z7360 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3795,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5548 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6895,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2848 u56 56),(R Z7578 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z628,(R (R (R Z4180 u56 56) u84 84) u120 120),Z628,Z628⟩,⟨(R u91 Z1580 91),(R Z5676 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7075,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3123,(R Z7753 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R Z781 u12 12),Z4732,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1773,(R (R Z5780 u56 56) u120 120),Z1773,Z1773⟩,⟨(R u57 Z2509 57),(R Z7238 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3651,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1114 86),(R Z5128 u84 84),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u7 Z1984 7),Z6386,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2695,(R Z7434 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z428 65),Z3840,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),Z5586,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2186 u98 98),(R Z6922 u28 28),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u57 Z2939 57),(R Z7650 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z677 u30 30),Z4473,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1603,(R (R Z5705 u56 56) u120 120),Z1603,Z1603⟩,⟨(R u126 Z2390 126),(R Z7130 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3208 126),(R Z7769 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z804,Z4975,Z804,Z804⟩,⟨Z1818,(R Z5805 u107 107),Z1818,Z1818⟩,⟨Z2556,(R Z7257 u98 98),Z2556,Z2556⟩,Z3454⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3712,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z5156 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6558 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2741,Z7456,Z2741,Z2741⟩⟩,⟨⟨(R u76 Z481 76),Z3878,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1447,(R Z5619 u107 107),Z1447,Z1447⟩,⟨Z2247,Z6983,Z2247,Z2247⟩,⟨(R u121 Z2957 121),Z7700,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z703,Z4575,Z703,Z703⟩,⟨Z1654,Z5732,Z1654,Z1654⟩,⟨(R u109 Z2431 109),Z7163,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R u126 Z3291 126),(R Z7814 u98 98),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z854 65),Z5005,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),Z5852,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2610 u98 98),Z7274,(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37766 ok37766)
