import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s36845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 105559827677208) (lf 12013854883) (lf 12013854883)) (node (lf 15772278987) (lf 8265042165009354391606) (lf 15772278987) (lf 15772278987)) (node (lf 66527500738633) (lf 828750301761896460) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 9371765730346996776988) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 128656283091016) (lf 5704933395) (lf 5704933395)) (node (lf 1007733) (lf 7674737328758622568468) (lf 1007733) (lf 1007733))) (node (node (lf 12013707411) (lf 128652189450280) (lf 12013707411) (lf 12013707411)) (node (lf 1499315) (lf 116554944118824) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 1103464381473275916) (lf 122610245001371) (lf 122610245001371)) (node (lf 893021) (lf 8560289137286418513952) (lf 893021) (lf 893021))) (node (node (lf 88521223397517) (lf 1117012563415990362) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1008900881242652716) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 1103492970520854566) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293463) (lf 909835988728627270) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 11074289796) (lf 119853479051288) (lf 11074289796) (lf 11074289796)) (node (lf 14832771213) (lf 123157516910646) (lf 14832771213) (lf 14832771213)) (node (lf 61030076604459) (lf 7674737324360576057356) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 3506559) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 119857237147676) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262509879316) (lf 14227898452) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007251) (lf 8560036930209727168534) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670547) (lf 116553870114827) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 819240) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 134700107022356) (lf 14832853149) (lf 14832853149)) (node (lf 1153061708850118878) (lf 8560181053094384680996) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6375612447) (lf 16643981323) (lf 6375612447) (lf 6375612447)) (node (lf 11953940559313576148996) (lf 9372062976718496792620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772442787) (lf 134703463465030) (lf 15772442787) (lf 15772442787)) (node (lf 3211553) (lf 8560226106682844512324) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 819740897712603164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 8043735284817523802176) (lf 6375989323) (lf 6375989323)) (node (lf 1071985919098699946) (lf 828750302298767380) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 119852807421963) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 900814488306286632) (lf 7449468967) (lf 7449468967)) (node (lf 1826967) (lf 1144034160576069722) (lf 1826967) (lf 1826967)) (node (lf 8523817079) (lf 8560181045397803286550) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985488019) (lf 981884783385329718) (lf 100615985488019) (lf 100615985488019)) (node (lf 136352328261814) (lf 11543150636) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 134702523695130) (lf 123710025195727) (lf 123710025195727)) (node (lf 3252619) (lf 1044926379994890278) (lf 3252619) (lf 3252619))) (node (node (lf 35736342732825) (lf 94560953106456) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503777987) (lf 1008922871206674484) (lf 15503777987) (lf 15503777987)) (node (lf 61029808365639) (lf 1103496271203270726) (lf 61029808365639) (lf 61029808365639)) (lf 3391789))) (node (node (node (lf 4899282961) (lf 3506539) (lf 4899282961) (lf 4899282961)) (node (lf 1400875) (lf 8633850931400998748188) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 8634031099575349706824) (lf 1712209) (lf 1712209)) (node (lf 13503584176538449985582) (lf 8191102047635353419796) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805715085) (lf 1116978478555529244) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 136347495333928) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101239497) (lf 15435874404) (lf 15101239497) (lf 15101239497)) (node (lf 2039929) (lf 8560036935707285307424) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 13422878792) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 53332690051105) (lf 134702523777060) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195149) (lf 891809487940730928) (lf 3195149) (lf 3195149))) (node (node (lf 864779649745649808) (lf 11543085080) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490512069) (lf 1144037459110920244) (lf 13490512069) (lf 13490512069)) (node (lf 135805726941351) (lf 6493920523659648335884) (lf 135805726941351) (lf 135805726941351)) (lf 3408183)))) (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 1008916274136809496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 8265096208204882935862) (lf 129207314768067) (lf 129207314768067)) (node (lf 136904835915977) (lf 7305658327697637818380) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068262641749675245580) (lf 8265042150715703230492) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698586323) (lf 8265123246295321624660) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 7305604289999667413014) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 981879282806915083) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 1144030862041055272) (lf 1466515) (lf 1466515)) (node (lf 990912328639266970) (lf 101164466003980) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105565) (lf 7674593222366639472676) (lf 2105565) (lf 2105565))) (node (node (lf 88521223348365) (lf 15033171979) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 9150593961442522431532) (lf 15235326147) (lf 15235326147)) (node (lf 141302345375905) (lf 1103478677137915946) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162395) (lf 1071965575314260038) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 30239321546787) (lf 1144034160575987736) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472298791108) (lf 1053942375477182518) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 131407546245347) (lf 5903633724897170210836) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647215) (lf 9060122635) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 9150593952646429409308) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916741) (lf 9371999948313946046548) (lf 14295916741) (lf 14295916741)) (node (lf 2023603) (lf 101165136592918) (lf 2023603) (lf 2023603))) (node (node (lf 116558702747794) (lf 126452897726516) (lf 116558702747794) (lf 116558702747794)) (node (lf 135801968320663) (lf 15435874344) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810645) (lf 1103512760522489876) (lf 1810645) (lf 1810645)) (node (lf 140204243271902) (lf 828759099599880230) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228112407) (lf 85764591550488) (lf 4228112407) (lf 4228112407)) (node (lf 13490495621) (lf 100062269456436) (lf 13490495621) (lf 13490495621)) (node (lf 55531981545509) (lf 134705074077790) (lf 55531981545509) (lf 55531981545509)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1008892084880736284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 981890278594658368) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 7453205263087864905748) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574581133446) (lf 9328951320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 1053936877918584872) (lf 16040468655) (lf 16040468655)) (node (lf 14967005383) (lf 9371999951612480929882) (lf 14967005383) (lf 14967005383)) (node (lf 8523800631) (lf 7453223280784909303834) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619768341) (lf 12214255627) (lf 18143619768341) (lf 18143619768341)) (node (lf 1458330) (lf 8043600165833586163756) (lf 1458330) (lf 1458330)) (node (lf 17114603743) (lf 101165808132128) (lf 17114603743) (lf 17114603743)) (node (lf 3416479) (lf 7674737338654227218470) (lf 3416479) (lf 3416479))) (node (node (lf 53328528744465) (lf 123151745089560) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535120453701) (lf 1117009263874179124) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777123) (lf 1103509465611436106) (lf 131407277777123) (lf 131407277777123)) (lf 3178801))) (node (node (node (lf 1188989886728896516) (lf 3285391) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 10994736874783047434250) (lf 819740897712701468) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1513254010252492816) (lf 119860189937736) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 131407411994831) (lf 101165002375188) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027071633) (lf 3489988619) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 1008906378532012072) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354475966664) (lf 1144042956669141092) (lf 136354475966664) (lf 136354475966664)) (node (lf 206716307144808) (lf 882806692772347936) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 8043492070650799079562) (lf 116554944118795) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 8265096202707324796972) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738600452128) (lf 1103492970386636836) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326221) (lf 7453376415266868084784) (lf 3326221) (lf 3326221))) (node (node (lf 1008911880453079184) (lf 123151745187864) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638012103) (lf 136347495727156) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 7305577262904345001996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211583)))) (node (node (node (node (lf 548883) (lf 3457353) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 1144024264971190296) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906513099) (lf 9150539923744552026166) (lf 15906513099) (lf 15906513099)) (node (lf 136355080093896) (lf 891813890684928012) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10537279629) (lf 3441021) (lf 10537279629) (lf 10537279629)) (node (lf 97318390292645) (lf 8043735265026314502172) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 9150566961834990714964) (lf 1728707) (lf 1728707)) (node (lf 1007699) (lf 8560009908611962896406) (lf 1007699) (lf 1007699))) (node (node (lf 29139004465171) (lf 11543830572) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461588500) (lf 14630469672) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869909) (lf 1103512759985618956) (lf 6241869909) (lf 6241869909)) (node (lf 140753864851676) (lf 8560081973902582349860) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 990879889489084564) (lf 819211) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161633475) (lf 1116987273641754668) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 1103489672657010736) (lf 7181475939) (lf 7181475939)) (node (lf 3293467) (lf 1071984267011932264) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 10846928735012546469922) (lf 819224) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1062970471896088716) (lf 126456051843126) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 131407411962059) (lf 7305586274501646270484) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 85763786211339) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 1144000075715608604) (lf 3288719403) (lf 3288719403)) (node (lf 14832803989) (lf 1008926170010091610) (lf 14832803989) (lf 14832803989)) (node (lf 1108019663920054450) (lf 1044936278686892054) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1237015) (lf 1105972) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1144050653250650152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 1103478675795738646) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249018081) (lf 882806693175001126) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829783) (lf 900805692213133336) (lf 10805829783) (lf 10805829783)) (node (lf 1468216364308684866) (lf 981890277923356724) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 107598678076773038304280612) (lf 134703328297022) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 1116978477548240924) (lf 3288670247) (lf 3288670247)) (node (lf 16040730831) (lf 123158187999296) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 828752501322055700) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 139647037456408) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 100059182432296) (lf 1450033) (lf 1450033)) (node (lf 14966907031) (lf 1053965465221365856) (lf 14966907031) (lf 14966907031)) (node (lf 2040055) (lf 7453277323980437848090) (lf 2040055) (lf 2040055))) (node (node (lf 1261025489527685140) (lf 954868679756480523) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823350956087) (lf 100067101294636) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587355) (lf 1103489671583268896) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 891813892698193962) (lf 3383707) (lf 3383707))) (node (node (lf 87046200935750735069642768) (lf 94561490010136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436416071) (lf 1035947767908483124) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 1103509466953613406) (lf 131407277777095) (lf 131407277777095)) (lf 3326257))) (node (node (node (lf 106507) (lf 3359091) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 85768618278940) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206735) (lf 8634085142770878251080) (lf 15101206735) (lf 15101206735)) (node (lf 140203773452495) (lf 936849887495585812) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1543675923) (lf 116557292929064) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 1008911876090232872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961290) (lf 136354877866086) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712016057) (lf 1044936279357980704) (lf 16712016057) (lf 16712016057))) (node (node (lf 15944730714125) (lf 1144030862645379156) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 9371900847131911159852) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321425) (lf 1044925281758674980) (lf 15101321425) (lf 15101321425)) (node (lf 3260687) (lf 108863999754302) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 139646432870424) (lf 2885984291) (lf 2885984291)) (node (lf 15638077641) (lf 1117021358502264884) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 8559955859918876213260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 14227767320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15906463885) (lf 8634058111277509328950) (lf 15906463885) (lf 15906463885)) (node (lf 61030211084363) (lf 909804095509348364) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 11610988677) (lf 3359103) (lf 11610988677) (lf 11610988677)) (node (lf 130303739125925) (lf 116558702215196) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 8560027923010472411158) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 100064618266676) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578662) (lf 15033172008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820701) (lf 1103473178103300116) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902529086) (lf 936849888569327652) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302559) (lf 15704342539) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 9150638997438796218412) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772475619) (lf 1103509463866605616) (lf 15772475619) (lf 15772475619)) (node (lf 3440925) (lf 1044943972181000254) (lf 3440925) (lf 3440925)))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 10847144912193109418018) (lf 17046683672) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436465223) (lf 139650191573046) (lf 5436465223) (lf 5436465223)) (node (lf 1071986469458690250) (lf 828747003763834900) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 109960223064088) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 139648446742556) (lf 3154468903) (lf 3154468903)) (node (lf 1728711) (lf 9371954915616207143002) (lf 1728711) (lf 1728711)) (node (lf 958517) (lf 8191237156723686408214) (lf 958517) (lf 958517))) (node (node (lf 1252017190694215698) (lf 139647037456436) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12886417590) (lf 981879282806980652) (lf 12886417590) (lf 12886417590)) (node (lf 69825364451407) (lf 1103490770423824406) (lf 69825364451407) (lf 69825364451407)) (node (lf 3187075) (lf 999900283486847014) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 1035913683047514136) (lf 14966579351) (lf 14966579351)) (node (lf 1468229558850871362) (lf 13422362676) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1892455) (lf 1103490773510832196) (lf 1892455) (lf 1892455)) (lf 3162411))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 7822194192156302082076) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 1144019866924908608) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324271) (lf 6494001592850987663380) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 663569) (lf 954848891969896476) (lf 663569) (lf 663569)) (node (lf 35737416605737) (lf 123151745187880) (lf 35737416605737) (lf 35737416605737)) (node (lf 2040021) (lf 9150639026026098540640) (lf 2040021) (lf 2040021)) (node (lf 17114783927) (lf 828752502127362080) (lf 17114783927) (lf 17114783927))) (node (node (lf 10404368998033136959498) (lf 1144019866924613643) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732417495893667069982) (lf 864785693166534700) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17114587343) (lf 1103509462792863776) (lf 17114587343) (lf 17114587343)) (node (lf 3260681) (lf 882806693846089776) (lf 3260681) (lf 3260681))) (node (node (lf 123708011454623) (lf 981879282806915096) (lf 123708011454623) (lf 123708011454623)) (node (lf 7047028805) (lf 123152013983796) (lf 7047028805) (lf 7047028805)) (node (lf 128108608413863) (lf 5903624713299868942348) (lf 128108608413863) (lf 128108608413863)) (lf 3473717))) (node (node (node (lf 1155211) (lf 3375481) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 7822239228152575868956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229322158224) (lf 1053952271081832520) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1076488969238724782) (lf 1044916484390240276) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1812127763) (lf 123151745089547) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 1053952271081603112) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350171) (lf 9372063010803357253738) (lf 122610379350171) (lf 122610379350171)) (node (lf 1007707) (lf 7674728328156437577760) (lf 1007707) (lf 1007707))) (node (node (lf 10478164982626875817996) (lf 119856096378970) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140750441808032) (lf 8634058105779951190060) (lf 140750441808032) (lf 140750441808032)) (node (lf 123710025113761) (lf 134702523793446) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 891820490707484740) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 1053942375476805656) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 1144050653250650164) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 57731273498665) (lf 6272586616372495335436) (lf 57731273498665) (lf 57731273498665)) (lf 3506497))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1053947873035026456) (lf 15235080355) (lf 15235080355)) (node (lf 14698504387) (lf 109963377180726) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738601) (lf 7305631306099873546252) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 7379562406379015110684) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107586627) (lf 9150639012831959007304) (lf 6107586627) (lf 6107586627)) (node (lf 958563) (lf 8191246162823429537812) (lf 958563) (lf 958563))) (node (node (lf 14161191059) (lf 1105960) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1053958868151468072) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 1103473177566429196) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1711434936395595868) (lf 6494001601647080685604) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 121506840682651) (lf 1144034161180262490) (lf 121506840682651) (lf 121506840682651)) (node (lf 13356277955) (lf 8486511174787770613804) (lf 13356277955) (lf 13356277955)) (node (lf 17248821457) (lf 1103496269055787046) (lf 17248821457) (lf 17248821457)) (node (lf 3326231) (lf 936857586492899398) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 1053962166686400536) (lf 94569074278532) (lf 94569074278532)) (node (lf 15906513037) (lf 9150593966940080570422) (lf 15906513037) (lf 15906513037)) (node (lf 109412288176133265261609034) (lf 8560181039900245147660) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 647185) (lf 3539327) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 9150566931048665137180) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308434414017740820) (lf 1144030862041186388) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 828759098526138390) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 119855827861556) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 136347495727144) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 1103490770289606676) (lf 15101305045) (lf 15101305045)) (node (lf 140754603131118) (lf 8560226089090658467876) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 2080595991) (lf 16644137080) (lf 2080595991) (lf 2080595991)) (node (lf 13490495683) (lf 954863182198259764) (lf 13490495683) (lf 13490495683)) (node (lf 1053968771877191842) (lf 108864000188486) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3244321) (lf 8191264204709729747014) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 864776894657396764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 954868680830386240) (lf 7449731147) (lf 7449731147)) (node (lf 1941613) (lf 720657308400746516) (lf 1941613) (lf 1941613))) (node (node (lf 1433759) (lf 123154362794008) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 954857684640038952) (lf 7449600047) (lf 7449600047)) (node (lf 2023623) (lf 126458467762266) (lf 2023623) (lf 2023623)) (node (lf 8121147495) (lf 8560226081394077073430) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 981884780365135883) (lf 12282159251) (lf 12282159251)) (node (lf 16644571321) (lf 1116987273641361452) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862875) (lf 1103490770692259866) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260675) (lf 7305793449980110340134) (lf 3260675) (lf 3260675))) (node (node (lf 53328528777241) (lf 3489988632) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503843527) (lf 116554944118836) (lf 15503843527) (lf 15503843527)) (node (lf 56631493189671) (lf 1103509465343000646) (lf 56631493189671) (lf 56631493189671)) (lf 3440941))) (node (node (node (lf 4899282969) (lf 3539307) (lf 4899282969) (lf 4899282969)) (node (lf 10994466657705893576714) (lf 94568469331996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750412361) (lf 116561655005256) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538181550126) (lf 8560036929110215540756) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456909) (lf 1116978478823964700) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681310224) (lf 139646432870440) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711950549) (lf 1144040757645852772) (lf 16711950549) (lf 16711950549)) (node (lf 1693419988264583272) (lf 7305676353091263610912) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14698127515) (lf 1117002667811340360) (lf 14698127515) (lf 14698127515)) (node (lf 35738356162593) (lf 109962706092076) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 134701180764196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 1044931877553029168) (lf 3244301) (lf 3244301))) (node (node (lf 1008894837821505680) (lf 1116987273641295896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128106595147973) (lf 126450683117620) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143297191) (lf 828743704692031500) (lf 131407143297191) (lf 131407143297191)) (lf 3424567)))) (node (node (node (node (lf 286731) (lf 3260743) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 1053952271081603096) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 954863183272247350) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080093896) (lf 8560036924712169029644) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532859376786292772) (lf 8633977032190565351452) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 981901273710936148) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 828750302432985110) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1008900883591462956) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703204) (lf 1008926169741606952) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999919527894007962) (lf 134699570151436) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2007277) (lf 8560036937906308562980) (lf 2007277) (lf 2007277))) (node (node (lf 121506840682645) (lf 1117015860944044043) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624729795) (lf 9371954890327439704108) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005126304) (lf 1103509463463952426) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195163) (lf 1044946176573243466) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 56628540153895) (lf 123152013983768) (lf 56628540153895) (lf 56628540153895)) (node (lf 990906280788394124) (lf 12214632502) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 131407546245291) (lf 6124994653782087483412) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 9961593105864873607178) (lf 100064618266635) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1062944631225090188) (lf 1035913683048103964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916693) (lf 136353669906516) (lf 14295916693) (lf 14295916693)) (node (lf 1859795) (lf 882806692101259286) (lf 1859795) (lf 1859795))) (node (node (lf 116558232961156) (lf 128651921014836) (lf 116558232961156) (lf 116558232961156)) (node (lf 828762948696850582) (lf 15704342568) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832803997) (lf 1103469879702585366) (lf 14832803997) (lf 14832803997)) (node (lf 17249067257) (lf 7305703377987562766374) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375596055) (lf 774704900767711256) (lf 6375596055) (lf 6375596055)) (node (lf 14295801989) (lf 1053942375476805684) (lf 14295801989) (lf 14295801989)) (node (lf 57731139018789) (lf 134705745166440) (lf 57731139018789) (lf 57731139018789)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 85768618180636) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 8634058116775067467840) (lf 14027448523) (lf 14027448523)) (node (lf 1941739) (lf 8560009907512451268628) (lf 1941739) (lf 1941739))) (node (node (lf 1187857) (lf 1105944) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 11543085096) (lf 11745452199) (lf 11745452199)) (node (lf 14967005335) (lf 136354072559706) (lf 14967005335) (lf 14967005335)) (node (lf 7986798647) (lf 828753601236353050) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910037) (lf 1116992772206690358) (lf 1677910037) (lf 1677910037)) (node (lf 1392794) (lf 8264961094718503436332) (lf 1392794) (lf 1392794)) (node (lf 140202833862863) (lf 134702523744288) (lf 140202833862863) (lf 140202833862863)) (node (lf 3449251) (lf 8560181054193896308774) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293657) (lf 6711214104) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259987013) (lf 1144030862041055284) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643271) (lf 1103512764146368586) (lf 128108608643271) (lf 128108608643271)) (lf 3211569))) (node (node (node (lf 1188989886728962052) (lf 3309935) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 11745468587) (lf 954848888547082268) (lf 11745468587) (lf 11745468587)) (node (lf 1513262256791076880) (lf 9150566955237920948296) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 131407411994799) (lf 882806691967041556) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027202705) (lf 100064618266664) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 100062269456424) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 16643981412) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 891813892027105312) (lf 16712130793) (lf 16712130793))) (node (node (lf 1286173) (lf 14228185172) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 954857685714108460) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 1103496268921569316) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162383) (lf 7674737344151785357360) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453062800) (lf 6711312408) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027399365) (lf 139646433263668) (lf 14027399365) (lf 14027399365)) (node (lf 8781695141208057757862) (lf 7453151215494289850380) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 981901273039798296) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027415693) (lf 9371900852629469298742) (lf 14027415693) (lf 14027415693)) (node (lf 136355080093896) (lf 909828289194442764) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11611021453) (lf 3473789) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292621) (lf 8265096193911231774748) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 9371927890719907987540) (lf 1728659) (lf 1728659)) (node (lf 1007667) (lf 828752501456273430) (lf 1007667) (lf 1007667))) (node (node (lf 46732801122323) (lf 11543085067) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 1117012562409111592) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 1103464382010146836) (lf 6241869853) (lf 6241869853)) (node (lf 2089087) (lf 8781442902787499622436) (lf 2089087) (lf 2089087))) (node (node (lf 990879889489084556) (lf 15435874315) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 1144008871808630828) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 1103490772168654896) (lf 6778806339) (lf 6778806339)) (node (lf 3326235) (lf 891820483057057854) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794660253730) (lf 139646433263640) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1062970472298741900) (lf 128655075131446) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 131407411962027) (lf 8191029990041315360788) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 9060024344) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 126454307012636) (lf 3288719399) (lf 3288719399)) (node (lf 14295802005) (lf 8634085152666482901082) (lf 14295802005) (lf 14295802005)) (node (lf 991349) (lf 891795194289569814) (lf 991349) (lf 991349))) (node (node (lf 30238247673875) (lf 425995) (lf 30238247673875) (lf 30238247673875)) (node (lf 1107986675685179542) (lf 819749693805723692) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332690034719) (lf 134702523662358) (lf 53332690034719) (lf 53332690034719)) (node (lf 17249018049) (lf 891813892429758502) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966595743) (lf 981870486713761816) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347394) (lf 105559827677236) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 107598678058756990325784612) (lf 134703462531134) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 1144000075715117084) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 9150593972437638709312) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 7231862348601457147924) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957261) (lf 85770967089180) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365801) (lf 105557411659816) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568218308758) (lf 15033204832) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16712130743) (lf 891813891624452122) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 981890277923356683) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 9150404810258172526636) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070879) (lf 1103490771094913056) (lf 14967070879) (lf 14967070879)) (node (lf 3178761) (lf 1044936280029069354) (lf 3178761) (lf 3178761))) (node (node (lf 87046201075363972919820304) (lf 864785690750451736) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047028807) (lf 1053962166686400564) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 1103512766159634536) (lf 131407277777063) (lf 131407277777063)) (lf 3375413))) (node (node (node (lf 221195) (lf 3391859) (lf 221195) (lf 221195)) (node (lf 15772000427) (lf 10469408796) (lf 15772000427) (lf 15772000427)) (node (lf 15101206729) (lf 123158724870216) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452463) (lf 999900282278887444) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812111379) (lf 116557561364520) (lf 1812111379) (lf 1812111379)) (node (lf 105564995960976) (lf 105559827677224) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584825608357357961242) (lf 139653412798566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 891800691847708704) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143888187405) (lf 1144030862041055243) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115221553312) (lf 8265123224305089069100) (lf 106115221553312) (lf 106115221553312)) (node (lf 17248821471) (lf 1103512761596231716) (lf 17248821471) (lf 17248821471)) (node (lf 3293455) (lf 111063023042622) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 954863182198259736) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249747652) (lf 1144042956669141044) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908841) (lf 8781316788803793485836) (lf 1908841) (lf 1908841)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 1117009263874179096) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832771269) (lf 119858981978166) (lf 14832771269) (lf 14832771269)) (node (lf 61030211084331) (lf 1044912086343729164) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 11611119757) (lf 3383707) (lf 11611119757) (lf 11611119757)) (node (lf 130303739125901) (lf 9150539909450900865052) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995625029) (lf 9371954912317672259668) (lf 51132995625029) (lf 51132995625029)) (node (lf 111830139851395718072385586) (lf 828753600967917590) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801187861) (lf 105557411659787) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 1117015860944044072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 1103478675661520916) (lf 15101305051) (lf 15101305051)) (node (lf 14093884496544902398014) (lf 1044936279626416164) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214846491) (lf 1117021359509012586) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 9371999926323713490988) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 1103512762401538096) (lf 15504007363) (lf 15504007363)) (node (lf 3490077) (lf 1044949469739221054) (lf 3490077) (lf 3490077)))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 1144050653250650136) (lf 127005338427555) (lf 127005338427555)) (node (lf 6376005711) (lf 8633977051981774651456) (lf 6376005711) (lf 6376005711)) (node (lf 1071986469458690218) (lf 6125039689778361270292) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 116557292929048) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 9372062967922403770396) (lf 4228243499) (lf 4228243499)) (node (lf 1728663) (lf 1035947767908565082) (lf 1728663) (lf 1728663)) (node (lf 2040053) (lf 7453376400973216923670) (lf 2040053) (lf 2040053))) (node (node (lf 1252030384833749010) (lf 139647305891892) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 136352328261814) (lf 1008900880973856812) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913153249393756454942) (lf 1103496267982045206) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195139) (lf 1044936279760633894) (lf 3195139) (lf 3195139))) (node (node (lf 999887088878043286) (lf 10469212184) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13490512067) (lf 1117002666804314164) (lf 13490512067) (lf 13490512067)) (node (lf 61029942616135) (lf 1103496271069052996) (lf 61029942616135) (lf 61029942616135)) (lf 3195179))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 8043555121041219354652) (lf 7046766629) (lf 7046766629)) (node (lf 16040714439) (lf 128655746220096) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291535) (lf 828753600833699860) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288604689) (lf 954848888546885643) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605713) (lf 6711312424) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843401) (lf 9371999954911015813216) (lf 1843401) (lf 1843401)) (node (lf 2023655) (lf 7305649331493499338784) (lf 2023655) (lf 2023655))) (node (node (lf 10671595675) (lf 954873081225707592) (lf 10671595675) (lf 10671595675)) (node (lf 11732696719620923899950) (lf 105564659515436) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 17114587295) (lf 1103512761327796256) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 891813893100847152) (lf 3293449) (lf 3293449))) (node (node (lf 106113677893777) (lf 1008900880973791256) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047094345) (lf 1053965465221333044) (lf 7047094345) (lf 7047094345)) (node (lf 131407143526599) (lf 6051198665889813790732) (lf 131407143526599) (lf 131407143526599)) (lf 3506485))) (node (node (node (lf 1269899) (lf 3408249) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 8264961085922410414108) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 13422592072) (lf 1728595) (lf 1728595)) (node (lf 1144045712696787118) (lf 7674728321559367811092) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5570224147) (lf 6711214091) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 13422362664) (lf 3557187619) (lf 3557187619)) (node (lf 121510733373595) (lf 139654620758136) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007725) (lf 7674737335355692335136) (lf 1007725) (lf 1007725))) (node (node (lf 10478164980977407000588) (lf 14630838362) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 119858310889516) (lf 1597507) (lf 1597507)) (node (lf 141302345490593) (lf 134701314981926) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211543) (lf 936856486981271620) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 12214255640) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094792527882) (lf 864791190724673590) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66527500755017) (lf 828747003226963980) (lf 66527500755017) (lf 66527500755017)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 12885426200) (lf 12013887651) (lf 12013887651)) (node (lf 15772246211) (lf 9371846809433940754486) (lf 15772246211) (lf 15772246211)) (node (lf 57731139051561) (lf 7453205258689818394636) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9887580933094851559428) (lf 3539321) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926672416781) (lf 864776897073512476) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107586579) (lf 136352864600136) (lf 6107586579) (lf 6107586579)) (node (lf 958547) (lf 8560181044298291658772) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 1138728) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 14227767336) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 1103478675124649996) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105589) (lf 828753601907441700) (lf 2105589) (lf 2105589))) (node (node (lf 86322065875085) (lf 1144034160575987723) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 8634085127377715462188) (lf 13624713411) (lf 13624713411)) (node (lf 15101206689) (lf 1103503965637296166) (lf 15101206689) (lf 15101206689)) (node (lf 3408153) (lf 999907981276201030) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 11544076420) (lf 14630469656) (lf 11544076420) (lf 11544076420)) (node (lf 14832672909) (lf 9371954895824997842998) (lf 14832672909) (lf 14832672909)) (node (lf 109412288176133265261609002) (lf 8191264172823892541452) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385055) (lf 9059893259) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 1008892085149630492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726246480931749908) (lf 126458065109076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023651) (lf 7305703369191469744150) (lf 2023651) (lf 2023651))) (node (node (lf 85771907383428) (lf 119852807651339) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 139646433263656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843421) (lf 1103503964429336596) (lf 1843421) (lf 1843421)) (node (lf 140754603131102) (lf 8781695104366632828964) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 4228112411) (lf 17046683659) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 981884780365135924) (lf 14295802051) (lf 14295802051)) (node (lf 59930162520133) (lf 134704134553680) (lf 59930162520133) (lf 59930162520133)) (node (lf 3277089) (lf 8560226107782356140102) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 954848888546983964) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 116561118134336) (lf 6375989319) (lf 6375989319)) (node (lf 7315742821) (lf 7231844334202947633172) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695903) (lf 123151744958475) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 981879282806915112) (lf 11879702699) (lf 11879702699)) (node (lf 1630359) (lf 128657491050586) (lf 1630359) (lf 1630359)) (node (lf 8121147447) (lf 828750302701420570) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282224791) (lf 1008906378532012043) (lf 12282224791) (lf 12282224791)) (node (lf 12013887643) (lf 1144008871808237612) (lf 12013887643) (lf 12013887643)) (node (lf 123710025195679) (lf 1103472079396962336) (lf 123710025195679) (lf 123710025195679)) (node (lf 3318163) (lf 7674728331454972461094) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732817) (lf 105557411561496) (lf 35736342732817) (lf 35736342732817)) (node (lf 8486430125394151096454) (lf 1053958868151468084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 1103512763877933126) (lf 61029808136231) (lf 61029808136231)) (lf 3457325))) (node (node (node (lf 1188972293469110276) (lf 3162479) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 90068884478223274941366282) (lf 9150359765465805717532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 8265123239698251857992) (lf 53331750363153) (lf 53331750363153)) (node (lf 110621361574202983892762670) (lf 828759098391920660) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940557) (lf 94560953106443) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132547092496) (lf 954863182198259752) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16711852233) (lf 15704342628) (lf 16711852233) (lf 16711852233)) (node (lf 1693419988264583272) (lf 7305703374689027883040) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14698143899) (lf 981901276059746388) (lf 14698143899) (lf 14698143899)) (node (lf 175926223028272) (lf 9371846803936382615596) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 1103489671851704356) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260685) (lf 7305793455477668479024) (lf 3260685) (lf 3260685))) (node (node (lf 1008911880453079196) (lf 100059182432280) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14027399367) (lf 128649974808628) (lf 14027399367) (lf 14027399367)) (node (lf 135805189808295) (lf 666609714825691148) (lf 135805189808295) (lf 135805189808295)) (lf 3522871)))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 13422362648) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027415749) (lf 8634031089679745056822) (lf 14027415749) (lf 14027415749)) (node (lf 16644907238) (lf 7453250294686092181516) (lf 16644907238) (lf 16644907238))) (node (node (lf 9731940485) (lf 3391869) (lf 9731940485) (lf 9731940485)) (node (lf 11068532857727317475340) (lf 109961632350236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 8634058127770183745620) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 7231844335302459260950) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1008900880973791243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703188) (lf 1035947767908483112) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810525) (lf 1103490769752735756) (lf 1810525) (lf 1810525)) (node (lf 2007261) (lf 828759099465662500) (lf 2007261) (lf 2007261))) (node (node (lf 121506840682637) (lf 1144037459110920203) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 1053936877919043628) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 134702523875376) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 1044949475108126800) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 15033171992) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062963874826322060) (lf 1116992771199893558) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 130307900334251) (lf 828744804740546580) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1187979) (lf 116557292929035) (lf 1187979) (lf 1187979)) (node (lf 1062946280693858444) (lf 1053928081826021404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 139652204838996) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 891813891356016662) (lf 1859763) (lf 1859763))) (node (node (lf 954848892909928580) (lf 128649974415371) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675685277862) (lf 16643981352) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810589) (lf 1103472078725873686) (lf 1810589) (lf 1810589)) (node (lf 17249067233) (lf 8560081975002093977638) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375858207) (lf 85765396856856) (lf 6375858207) (lf 6375858207)) (node (lf 954873085387358340) (lf 12214255668) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 59930162274341) (lf 127555697860712) (lf 59930162274341) (lf 59930162274341)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 1053928081825529884) (lf 2751782949) (lf 2751782949)) (node (lf 14027448519) (lf 119859653066816) (lf 14027448519) (lf 14027448519)) (node (lf 15906726061) (lf 6125057704176870785044) (lf 15906726061) (lf 15906726061))) (node (node (lf 139277) (lf 196619) (lf 139277) (lf 139277)) (node (lf 16040452267) (lf 1116987273641295912) (lf 16040452267) (lf 16040452267)) (node (lf 14161600663) (lf 139652607492186) (lf 14161600663) (lf 14161600663)) (node (lf 17114800375) (lf 7305658335394219212826) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797335) (lf 1144014369970962486) (lf 2214797335) (lf 2214797335)) (node (lf 11946770586) (lf 819749696892747820) (lf 11946770586) (lf 11946770586)) (node (lf 140202833862815) (lf 101165808181280) (lf 140202833862815) (lf 140202833862815)) (node (lf 3514795) (lf 8560226090190170095654) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293649) (lf 128649974317080) (lf 53330676293649) (lf 53330676293649)) (node (lf 4899528773) (lf 1008926169741606964) (lf 4899528773) (lf 4899528773)) (node (lf 128108608643239) (lf 1103509466014089296) (lf 128108608643239) (lf 128108608643239)) (lf 3244337))) (node (node (node (lf 1188989886728962064) (lf 3342703) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 129204361732267) (lf 981870486713958428) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396644407632502259728) (lf 9371927884122838220872) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140203773485263) (lf 891813891221798932) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 936845490254913676) (lf 100059182333963) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105564995961004) (lf 12214255656) (lf 105564995961004) (lf 105564995961004)) (node (lf 52233044189259) (lf 17046683748) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018089) (lf 909828290536620064) (lf 17249018089) (lf 17249018089))) (node (node (lf 18143888236565) (lf 14227767307) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 8634031084182186917932) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401323032608) (lf 1103503965503078436) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211535) (lf 8560181059691454447664) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 426008) (lf 1335331) (lf 1335331)) (node (lf 128107132035269) (lf 15435874356) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076843046387410583718) (lf 7674512144379207122956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277119)))) (node (node (node (node (lf 9518817198302440800260) (lf 3195211) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 55528894341157) (lf 116554944118808) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713357) (lf 8265123229802647207990) (lf 13624713357) (lf 13624713357)) (node (lf 16644907208) (lf 936849886958714892) (lf 16644907208) (lf 16644907208))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 954848889621086236) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569923) (lf 1008922871475208276) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 7231862349700968775702) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 11543863340) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 123152013983784) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321749) (lf 720657312494387220) (lf 6510321749) (lf 6510321749)) (node (lf 69826438225983) (lf 882806693040783396) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990878240020267148) (lf 1117019160485757030) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 126455380754476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806307) (lf 1103492971191943216) (lf 6778806307) (lf 6778806307)) (node (lf 3375389) (lf 909835981346619454) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 10847144912192706764834) (lf 15704342552) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1695823) (lf 9371999931821271629878) (lf 1695823) (lf 1695823)) (node (lf 131407411765419) (lf 8559964871516177481748) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 9060122648) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 128653330300956) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 123159932829786) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958565) (lf 7305793441184017317910) (lf 958565) (lf 958565))) (node (node (lf 30238650343447) (lf 1138740) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107986125593821334) (lf 864785690750517292) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701903) (lf 134700241240086) (lf 69825498701903) (lf 69825498701903)) (node (lf 17248821441) (lf 909828290939273254) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671579287) (lf 1008892084880637976) (lf 10671579287) (lf 10671579287)) (node (lf 1468229558448218178) (lf 12885426228) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 107598678076771388835266596) (lf 134704133701694) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (node (lf 7046766631) (lf 774704901304713244) (lf 7046766631) (lf 7046766631)) (node (lf 14966972619) (lf 1035933474257403968) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833839) (lf 7674584206371291693076) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 270353) (lf 85765396856843) (lf 270353) (lf 270353)) (node (lf 35737416622125) (lf 116553870114856) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843413) (lf 126458870415456) (lf 1843413) (lf 1843413)) (node (lf 17114783975) (lf 7305793443383040573466) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404098780955983101962) (lf 12886007872) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823216672815) (lf 9371765739143089799212) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612367) (lf 1103496268653133856) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211529) (lf 7674737340853250474026) (lf 3211529) (lf 3211529))) (node (node (lf 87046201075363972919787536) (lf 900814488306286616) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729796874309) (lf 14630469684) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805324288199) (lf 5534689831825006821388) (lf 135805324288199) (lf 135805324288199)) (lf 3391797))) (node (node (node (lf 352267) (lf 3424627) (lf 352267) (lf 352267)) (node (lf 15772016811) (lf 1116978477548339228) (lf 15772016811) (lf 15772016811)) (node (lf 14027399313) (lf 9371954905720602493000) (lf 14027399313) (lf 14027399313)) (node (lf 1144045712696983758) (lf 1044936278552674324) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3422724115) (lf 119852807553035) (lf 3422724115) (lf 3422724115)) (node (lf 105564995944592) (lf 12885426216) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825608357357895706) (lf 136355146301546) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1040507) (lf 1044923081460006944) (lf 1040507) (lf 1040507))) (node (node (lf 10477894764999764770828) (lf 1008926169741606923) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140750441873584) (lf 981879283478380588) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101321377) (lf 1103475378334548006) (lf 15101321377) (lf 15101321377)) (node (lf 3326223) (lf 114361557975102) (lf 3326223) (lf 3326223))) (node (node (lf 3422871587) (lf 981884780365135896) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 16643981364) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 7231799293808627335180) (lf 66527500755045) (lf 66527500755045)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 11544076450) (lf 1144030862041055256) (lf 11544076450) (lf 11544076450)) (node (lf 15906513093) (lf 1008906378800791606) (lf 15906513093) (lf 15906513093)) (node (lf 61030076801099) (lf 7305793435686459179020) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 9371900838335818137628) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995510293) (lf 1035944469373681748) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023669) (lf 7231871356900223533078) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122309) (lf 109960223064116) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503480342) (lf 126450683117608) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853205) (lf 134702523645972) (lf 14832853205) (lf 14832853205)) (node (lf 141304358887647) (lf 7674728330355460833316) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2214846487) (lf 1117021359777448042) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 136350985551916) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007331) (lf 16443179070) (lf 15504007331) (lf 15504007331)) (node (lf 3522845) (lf 7674737355146901635140) (lf 3522845) (lf 3522845)))) (node (node (node (lf 565253) (lf 3162463) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 774704900767809564) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 109964048269376) (lf 7449747535) (lf 7449747535)) (node (lf 1071986469458493610) (lf 6272613642368306118676) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 116553869885451) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 819749693805658152) (lf 7449468971) (lf 7449468971)) (node (lf 1827015) (lf 1053962166686482522) (lf 1827015) (lf 1827015)) (node (lf 2007253) (lf 7674737329858134196246) (lf 2007253) (lf 2007253))) (node (node (lf 1252030385236410391) (lf 900819990092513334) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 136352328261814) (lf 94564711301164) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357932668928030) (lf 1103509462121775126) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3219847) (lf 1071957877524906022) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 1116978477548142616) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1144024264971190324) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616103) (lf 1103509465208782916) (lf 61029942616103) (lf 61029942616103)) (lf 3244331))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 8264916049926136627228) (lf 7046832169) (lf 7046832169)) (node (lf 16040845519) (lf 136352327729216) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 7305658332095684329492) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436088337) (lf 981870486713761803) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 128649974415400) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2040033) (lf 136354475212896) (lf 2040033) (lf 2040033)) (node (lf 16577781943) (lf 828753601639006240) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194837147) (lf 1008916276754251848) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251527134608588390430) (lf 7822320301741961707564) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9371954918371161129118) (lf 1103473179177041956) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326217) (lf 909828291610361904) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454621) (lf 94564711235608) (lf 123708011454621) (lf 123708011454621)) (node (lf 12101532530700077023300) (lf 15033172020) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407143526567) (lf 6124985642184786214924) (lf 131407143526567) (lf 131407143526567)) (lf 3522869))) (node (node (node (lf 1400971) (lf 3424633) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 819740900799725596) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1117002666804543560) (lf 6107603027) (lf 6107603027)) (node (lf 1144045712428351662) (lf 8191237155624174780436) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10134659219) (lf 126452897726504) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 981901273039798312) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066955) (lf 134705744666728) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007709) (lf 8560181050895361425440) (lf 1007709) (lf 1007709))) (node (node (lf 10478164982626875768844) (lf 14630469643) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4765294659) (lf 9150566939844758159404) (lf 4765294659) (lf 4765294659)) (node (lf 15101305041) (lf 1103489671985922086) (lf 15101305041) (lf 15101305041)) (node (lf 3227927) (lf 1044942878038360132) (lf 3227927) (lf 3227927))) (node (node (lf 15235063971) (lf 1144014369366392856) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 105565330604086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 7305604284502109274124) (lf 66527500754985) (lf 66527500754985)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 981894675969933336) (lf 15235113123) (lf 15235113123)) (node (lf 15772377291) (lf 8043735279319965663286) (lf 15772377291) (lf 15772377291)) (node (lf 66527500509225) (lf 828753600296828940) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 139651399532616) (lf 1745107) (lf 1745107)) (node (lf 1007735) (lf 8560226080294565445652) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 981879285827190828) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 1117009263874179112) (lf 1466531) (lf 1466531)) (node (lf 999920078253801626) (lf 134702523580428) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105581) (lf 7305658340891777351716) (lf 2105581) (lf 2105581))) (node (node (lf 121506572230797) (lf 15033491552) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 123156845821996) (lf 14161584323) (lf 14161584323)) (node (lf 17248821409) (lf 1103509463195516966) (lf 17248821409) (lf 17248821409)) (node (lf 3490073) (lf 1044943977549987910) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1117012562409111576) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 1035927976699265078) (lf 15906414733) (lf 15906414733)) (node (lf 109412288167125515646877738) (lf 8781559983183671934988) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647199) (lf 9060024331) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 123155772080156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308438262509764628) (lf 128657088397396) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023635) (lf 8560081966206000955414) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 9060515892) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 1053968763756265512) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 1103509461987557396) (lf 15101304989) (lf 15101304989)) (node (lf 140754603065566) (lf 828755801064947750) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 6375596059) (lf 1144050653854679160) (lf 6375596059) (lf 6375596059)) (node (lf 14295834821) (lf 1008906378532012084) (lf 14295834821) (lf 14295834821)) (node (lf 59930162520101) (lf 114361558327376) (lf 59930162520101) (lf 59930162520101)) (lf 3326241))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 981870486713860124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 9150539929242110165056) (lf 7449731143) (lf 7449731143)) (node (lf 7315742765) (lf 7305631310497920057364) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695919) (lf 9060515864) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 1008900880973791272) (lf 11879702695) (lf 11879702695)) (node (lf 2023575) (lf 9150639022727563657306) (lf 2023575) (lf 2023575)) (node (lf 8523800679) (lf 7305631313796454940698) (lf 8523800679) (lf 8523800679))) (node (node (lf 819742003734659206) (lf 12214919222) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1458346) (lf 7822239236948668891180) (lf 1458346) (lf 1458346)) (node (lf 15101321423) (lf 1103473178908606496) (lf 15101321423) (lf 15101321423)) (node (lf 3350935) (lf 7453376409769309945894) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 116553870016536) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 14227767348) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 1103496271471706186) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522861))) (node (node (node (lf 1188989885655154692) (lf 3244399) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 10994736874783114616842) (lf 9371720694350722990108) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12396644407632502259728) (lf 8634058121173113978952) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140203773485287) (lf 8560081965106489327636) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879587985) (lf 9060122664) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 981884780365135912) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950537) (lf 1117021358502264932) (lf 16711950537) (lf 16711950537)) (node (lf 206716307161204) (lf 101165807681568) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14698111123) (lf 981901273039798283) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028256) (lf 8043735273822407524396) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457348640) (lf 1103490771363348516) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293453) (lf 7674728336952530599984) (lf 3293453) (lf 3293453))) (node (node (lf 8265006124671624773776) (lf 116553870114840) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107132035271) (lf 819252) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266394310) (lf 7231790286609372577804) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162431)))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 1117002666804314136) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832771275) (lf 116560447045686) (lf 14832771275) (lf 14832771275)) (node (lf 15638249672) (lf 7453277316283856453644) (lf 15638249672) (lf 15638249672))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532859376786243596) (lf 9150485866255372320796) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794259) (lf 119860995244116) (lf 1794259) (lf 1794259)) (node (lf 1007715) (lf 7305631311597431685142) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 1053936877918584843) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 1053962166686400552) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321755) (lf 1103509461450686476) (lf 6510321755) (lf 6510321755)) (node (lf 1941725) (lf 7305703376888051138596) (lf 1941725) (lf 1941725))) (node (node (lf 720662262378037388) (lf 1106020) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 11543543852) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 134701986070576) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 1044957171689521246) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 128649974808600) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472298791052) (lf 1144014369366769718) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 130307900137643) (lf 7231799298206673846292) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187975) (lf 85770966892568) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 10469802012) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 9372062998708729348180) (lf 14832804037) (lf 14832804037)) (node (lf 1728691) (lf 936849887629803542) (lf 1728691) (lf 1728691))) (node (node (lf 116558702747780) (lf 128652189450292) (lf 116558702747780) (lf 116558702747780)) (node (lf 1107986675685277846) (lf 17046683688) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826911) (lf 1103473178237517846) (lf 1826911) (lf 1826911)) (node (lf 17249067201) (lf 101166210334758) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805829787) (lf 819740897712504856) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 1144014369366392884) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 134706147819630) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 10469310492) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966989007) (lf 1008911876358930496) (lf 14966989007) (lf 14966989007)) (node (lf 1941677) (lf 6493992585651732906004) (lf 1941677) (lf 1941677))) (node (node (lf 2214731789) (lf 136348502523928) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1144008871808172072) (lf 16040452263) (lf 16040452263)) (node (lf 16577716423) (lf 9372063002007264231514) (lf 16577716423) (lf 16577716423)) (node (lf 16712130791) (lf 7305703371390492999706) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797333) (lf 900825487650652224) (lf 2214797333) (lf 2214797333)) (node (lf 11946770586) (lf 8633895976193365557292) (lf 11946770586) (lf 11946770586)) (node (lf 14967070927) (lf 134700912328736) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 7305703380186586021930) (lf 3547567) (lf 3547567))) (node (node (lf 87045020344130017658339344) (lf 327704) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729796874311) (lf 119853479051316) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726957799) (lf 1103512764549021776) (lf 135805726957799) (lf 135805726957799)) (lf 3309873))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 1008892084880834588) (lf 11611234467) (lf 11611234467)) (node (lf 14027448521) (lf 8486511190180933402696) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485231) (lf 909828289731313684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 109960223064104) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 1116992771199516712) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 128658296356966) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018041) (lf 936849888300892192) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143888236557) (lf 1117009264881107028) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 116559775957036) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212113) (lf 1103509463061299236) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244303) (lf 8781695110963702595632) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 136347495333912) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 15704342580) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266164902) (lf 8191020978444014092300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 1035944469373550616) (lf 55528894275589) (lf 55528894275589)) (node (lf 14832722061) (lf 981884781036519478) (lf 14832722061) (lf 14832722061)) (node (lf 1925227) (lf 1044936278015803404) (lf 1925227) (lf 1925227))) (node (node (lf 10537246853) (lf 3539325) (lf 10537246853) (lf 10537246853)) (node (lf 95119232770189) (lf 8634031075386093895708) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 123159530176596) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 7305649325995941199894) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 1144008872412823596) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437260579116744491030) (lf 1053965465221333032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321693) (lf 1103472078591655956) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529118) (lf 891813892295540772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 990879889489035404) (lf 15704580202) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 128654404042796) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1103496269726875696) (lf 7181492323) (lf 7181492323)) (node (lf 3391773) (lf 936857579513495614) (lf 3391773) (lf 3391773)))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 10847144912193109426215) (lf 16643981336) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5436465227) (lf 136351656640566) (lf 5436465227) (lf 5436465227)) (node (lf 129207851638955) (lf 5903651739295679725588) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 100064618266648) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 136349911810076) (lf 7449485359) (lf 7449485359)) (node (lf 1827027) (lf 9150593986731289870426) (lf 1827027) (lf 1827027)) (node (lf 958549) (lf 7674728322658879438870) (lf 958549) (lf 958549))) (node (node (lf 10256632915856673923090) (lf 136348502523956) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 136902151184567) (lf 954857684640104492) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701855) (lf 1103489670912180246) (lf 69825498701855) (lf 69825498701855)) (node (lf 1157564758855778496) (lf 936849888703545382) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 14966579355) (lf 85768618082328) (lf 14966579355) (lf 14966579355)) (node (lf 1468229558850879559) (lf 981894675969933364) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 107598678076773038304034852) (lf 134705744511038) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457321))) (node (node (node (lf 882795696851353733) (lf 3457383) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3288670245) (lf 6715389547731715719196) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 12885721152) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324303) (lf 8560027921910960783380) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 401425) (lf 864776894657298443) (lf 401425) (lf 401425)) (node (lf 35737416622121) (lf 119852807651368) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745097) (lf 128657893703776) (lf 1745097) (lf 1745097)) (node (lf 2089207) (lf 7453376403172240179226) (lf 2089207) (lf 2089207))) (node (node (lf 85232590831888008332066826) (lf 12885426187) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216672799) (lf 8043645201829859950636) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612319) (lf 1103503965234642976) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227913) (lf 101166881423408) (lf 3227913) (lf 3227913))) (node (node (lf 106113677910173) (lf 954857684640038936) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436416069) (lf 1144034160575987764) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 5682263784414951669772) (lf 135805324288167) (lf 135805324288167)) (lf 3424565))) (node (node (node (lf 614411) (lf 3252619) (lf 614411) (lf 614411)) (node (lf 15771984035) (lf 1144000075715215388) (lf 15771984035) (lf 15771984035)) (node (lf 15101206673) (lf 1035937872303915080) (lf 15101206673) (lf 15101206673)) (node (lf 1144045712696983726) (lf 1071957876316946452) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5570207763) (lf 123154362794024) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 981894675969933352) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 139653681234026) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007723) (lf 7305793446681575456800) (lf 1007723) (lf 1007723))) (node (node (lf 10478164982626875818004) (lf 119855827943514) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 140750441873568) (lf 8486484153190006341676) (lf 140750441873568) (lf 140750441873568)) (node (lf 141302345490641) (lf 1103478676869480486) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227925) (lf 127555697705022) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 100062269456408) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 17046683700) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731273498697) (lf 7305586270103599759372) (lf 57731273498697) (lf 57731273498697)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 1008926169741606936) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027366541) (lf 8634085132875273601078) (lf 14027366541) (lf 14027366541)) (node (lf 61030076801067) (lf 7674728317161321299980) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (node (lf 130304007577765) (lf 8265123215508996046876) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262509879364) (lf 1053958868151599188) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007267) (lf 7305658333195195957270) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 116557292929076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 128649974808616) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810651) (lf 101165002874900) (lf 1810651) (lf 1810651)) (node (lf 140204310388959) (lf 7674737337554715590692) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228128799) (lf 16644104312) (lf 4228128799) (lf 4228128799)) (node (lf 11953868501719538221060) (lf 139649520484396) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772442819) (lf 134703329247300) (lf 15772442819) (lf 15772442819)) (node (lf 3178785) (lf 8560181070686570725444) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 85765396955164) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 9150485886046581620800) (lf 5302214727) (lf 5302214727)) (node (lf 1062978719843958954) (lf 6493974571253223391252) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 119855827861528) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 864785690750451752) (lf 4228243495) (lf 4228243495)) (node (lf 2023647) (lf 14630551642) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 8191246163922941165590) (lf 2023543) (lf 2023543))) (node (node (lf 1252030385236402194) (lf 954863185621057590) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 16644513974) (lf 1053936877918650412) (lf 16644513974) (lf 16644513974)) (node (lf 15101321435) (lf 1103512760656707606) (lf 15101321435) (lf 15101321435)) (node (lf 3227907) (lf 891803990382592038) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293663) (lf 1144000075715018776) (lf 53330676293663) (lf 53330676293663)) (node (lf 15503794375) (lf 981901273039798324) (lf 15503794375) (lf 15503794375)) (node (lf 57731273252903) (lf 1103512763743715396) (lf 57731273252903) (lf 57731273252903)) (lf 3309867))) (node (node (node (lf 4899151889) (lf 3457387) (lf 4899151889) (lf 4899151889)) (node (lf 10920940892388331929636) (lf 774704904525938716) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8781650092566125297862) (lf 8043735289215570313288) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503516619794991923246) (lf 7674593213570546450452) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 10469212171) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 426024) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2040009) (lf 9372063005305799114848) (lf 2040009) (lf 2040009)) (node (lf 2023607) (lf 7305658338692754096160) (lf 2023607) (lf 2023607))) (node (node (lf 10537361555) (lf 109960223293512) (lf 10537361555) (lf 10537361555)) (node (lf 11732696719070564040734) (lf 8043681230626878980140) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 1103478676735262756) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 1044936280431722544) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454609) (lf 1053936877918584856) (lf 123708011454609) (lf 123708011454609)) (node (lf 114912455614661) (lf 1117015860944044084) (lf 114912455614661) (lf 114912455614661)) (node (lf 127008828350631) (lf 6272559594774731063308) (lf 127008828350631) (lf 127008828350631)) (lf 3359031))) (node (node (node (lf 1663115) (lf 3449251) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 100066027552796) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 126457259802696) (lf 5704933443) (lf 5704933443)) (node (lf 9372022478413690945710) (lf 8560172037099036901396) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403094675) (lf 126453166161960) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 1008922871206674472) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066907) (lf 1103463281961631756) (lf 122610245066907) (lf 122610245066907)) (node (lf 958573) (lf 8560226086891635212320) (lf 958573) (lf 958573))) (node (node (lf 88521223397525) (lf 14630871130) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 9371927868729675431980) (lf 5033730115) (lf 5033730115)) (node (lf 15101304993) (lf 1103490771497566246) (lf 15101304993) (lf 15101304993)) (node (lf 3277079) (lf 1071964475802632260) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 981890277923356696) (lf 11476983971) (lf 11476983971)) (node (lf 14698537163) (lf 8043681236124437119030) (lf 14698537163) (lf 14698537163)) (node (lf 57731273269289) (lf 7453178237092054122508) (lf 57731273269289) (lf 57731273269289)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p36845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5483f461d8c3a1d4288cd1190815449e01b80868ee702ac3b9884110d6198a892c0b505e5448e3ab87bca1f7035c21f90faa24310dc1c0911f87a20eca889d1130155447640d8468a2370f441db5119804a032288bc4570cf54456166867aa2271dbc888c75700d143ce06280b121e5443e2c284788eeb1dd4055510d8e2a0d7a885c27b05dd44260a68138a20f02c4882c0c305dd440e31083fca2030c4c12050ff8ac6162287ec757103d43ee12e83d30e8143360a690cca1f31dac05550f784f60b7a112c225046543d6061867a90e7223c439869aa1e716141f28478a1e3093401d8064a1df1d5c3e650ed829a035412882b30f6543ae01e83d900cd43a61b182e2a1cf158c2365057833202c4061871506ba0d8417947b3a11e21043d98231001e001482b508f8eb61e048475083a10608da872c14d0279438e38a835c8fdb21a43f65061815641840ea50e1a10e1e32833c0150156419c39d47bf90821efa400c8771001437e0fc82a8901f1fc44075079a0f202aa86ec04d21b70a5c86cc1f9043541a6055906902a91626055846d0b121daa86bd0c506d1435607182eaa1a71d5c3b1504380b6410a131c07504c5434612f87b7110142f635990bca19f0b641b450cd81aa06740e78137210e1e8a865c0e705e5432641187f10ed1431e3df88410ecd0a76071829d05d5428603c80e3053a4282862c87d0fed1d163a28822a1870b1c12046e58dca4306381887b111e22323dbc86f0f6d1b9e359847d0a221b9a821c2c7208542fe8018566a17b1b0437250bb913a20ce4478832a173421c3de487d90fe21f27fac7730155209e44788268f731ee47fa82dc8e931d24381504581c2411285bc4510cf5226644d8899206d42d622880c8a16711742ae50b18ee21ec4055865b04711eee05590670f7542be44387b8a15b0d8417150ab83e6171411c47af90ee1eba854c7a30eaf21dc3ab50a384a2428a853c14d039d4296074858503d11f2e3dd87cb05bd428e01c80648ec322243b04fc3a0920b7a3a8c69b0e063f0c438471b8ea21c6a850c04d0139427e44487baa107420c3d750798ed6221c3af47ab81a20a0416f4747901e1d1605587470ee91ce63d587b30e721d143a9880d20f142763b780aa8e8302ac3b5876f0e721d043a9880920f341e4034509b86fa426605583b30ede425e43b8808a12b1ecc420880ca12707cc119509187020ee2847c065000604da846c08305ba422e3b087cb91121f2a844c07f08960322842d0850155420684080aaa10f21dc3be50858efa420e43b876ea1031dc47f58136a0ff02ac3b7907d8e821df409f507b81561dcc17087cf8e8a1f3a83cc0070765411603c818920891de64438778a0ef084c5a05075807603540a6907380ca411e05590470ea51e3e434878ea0a7414c3d55071834604da837c8870f551e2e444878a900b221c402506d81561dbc835c74110120ec2834c78b20cf22243b6473d82ae1e2c39e90658eda02aa831c79f03a14186823879ea0bf03e482ec0ab0ede416e3a0877d0271416607e81468eff1dfc43487b0a0af04dc03290558ef2414e44387529fc301fc7f050518e8a1eca42dc88f10b5413e07182ee844b1ecc05587450ee5087610e801d044941360f98230a0970b74824c0ab0f92411e443876aa08b012c04e504383ee0902820c4b3025540fe3608719207b3ecc371488b803e00c410d475191321d443f2c88b0e051d3e3a787e4a01b080410186b08e9b14b480646e7894220b4373874d110540ee28b81c30acd40e60488432a06f1b04813502990f61f5644787d48e9721f43a587f706c915a638185692052223281ac8490e9a1fe41b3503383fa00ca818c6c90e3540be0e58366a05b1fcc3efc89b0fbd40ae4139029911e2112813c6f50e351f5e3eb83670e961fda812c89911361f4a7f1c30d0e063f8c3eb502387820e52810c6b30dcd407e17c822b063121d643a869a905321fc41448319062226c3ca501d8d9a1c8a3c3c74d0f0d406e4129019913620c280bc34906960c1c13c50158f32404e43f87d6a02300b401785a2a01f081c1668278a01b076c0488192a0171a7c7e45009859609e2803c64b0a3e101c21450058aca400e43e887f108d4006364835106313ffe26884c902193ff608081249ff701fc229838b08153fe6092802d04413fde16f87ab1feb221c3e447e7910e1f9a7f9c72f0e213fc605a80c503c53fbe02e86db07893fb64058feb90d21dfa2eac3c50b9617543584fe9817603040194fe78d6a16dc7f2c70310a23f8e43f889083fb07ec0fe86b09fc311542054fdf8a4a10ba7eec43708d520f6443883c9fb703f409341eb8a4a10ca0f2c1eb016207927ecc5791faf113c23c4fd581ce0bc27e9c0e71fa30dac1794589910e206a2c0c2c90cf915de2c485810e2115be2bb856f0e213f3e2278479016215727e6c44d00ba0f7c1c183c49f9706cc2bc844f0ab93ea63818365111a223c3fa474991221d2c3eb888d0e9221ec7d44fc98a5a1c427e3c4f11f8b1c0c4188fc39136222a7e0c6b30dca16c47dfc87b109f223c4274fbd8d423eee32785250e213ee635786a7036a0cba7dbc5e31f4d3ed628784f29f6721e47d8c89b11313ebe08581689f5b1acc36286e6891b122c24680329f571acc7d4c6e70d1a0c2a7d3c1ff05960922371c6b30dc5) (ReplayFast.packedGroup 6 0x487615a836324373fd43f78358a433034402190b0a42f149c0cb5215807a0f341d99213a292019a908c2c908a219e2907c07b0a96150c064802102d148362a7920b891e140a904c64f0861481e27f8faea40b06a418a8136a407123c28d853f0a05431e15c81f3218d48060698043010d1f2e13e87caa3ff1bbc3884333857207cc18a8332a3fb47d4822818900960a840f2812f0d7a15da8fdc0eb05dd47e601d8068a2ff16848bf51f78b461ac28fad0450312012c150812f0a521af48f651f38a561c421c6c38f071a1ac28f8c80f076141a603a82bb20d11eee03a82bb0f7547be8298232a3d706348f591ed86e21c428f5c09b05e947a622683c4a3cf04ac8f2c52b032542e685c8268a3c712cc1d651e181e605528efc1ef21e247768298230a12b425411a51db81d60bca8ecc3e30789475e21d884aa3ab1b5c39685490e49474e01b83d723a3019c8e7d0d3010947363ae882308d9472e325863ea393143c3a151c785920baa8e2c2c905dd470e2758158a38315e40f351bf8e5e1c8a8dec5290e2146ee0d28154a3730c041a6467b8cfa19ec8dbc5990c7d46d61be83b0a367193415551b183a246be04287a18ec21e828d6d1270759425684a83b6a35742a40e8519786c2465a8d4c0310441469e18587d50fea0d928d2c1391fd600528d1c6f10c290a8e1518710a2ab45543a9513990961dd43a9880f227201a2831c84b20c54686425911ca33f15c423c519d908219828cdc1fd0445466603490532099465e1898338a32b0df41d95193834603e409c519188b603228c7c38307c60eb28c6c64b0e21462e0168222a313157c27451558ef2221a8a7c3830759451e3df8264a263193415450c78106431c13247b980ea09f40f887b88f970ac40f887cb04c944a638187fb06cd449e1c483870d61447e032905520e144263bc8138a11b034402082812119440e3d88feb027d44060a69070a1f71bc430950f98dbe0cd23d6c6df06590cce82687ad213e09a2195c32b0d520cca876c237212a0eca874c0f9027d1dbe02d876e8e7b01dc39e47b985621ee2846c071211942c603891008e371bd438d5091858242c22eac05d0ba941d606f914ea07f01dc87d5031887e451a7fcc19d20e93ed606c9130913710ec8734897856a43a244ac0772205224e15f9128911f1104848488d80a23fe2444c05d22a9221e0ce910890ff067487648778872447a43ac071224d086e028821a90df1bd481f486d8dea40c2313c6f70c4d189637b86248c471bdc31144f58df213d2278c6f909e116ce35a85b28b6b1ad42da415580e60552043c071010d099603a826482af01cc0ab415980e60562041c07101050fee03b83fa87f301dc1fc408580e20212187c6b9061d0c3635c830c86231ae418844a38d6e128a253c6b7094d129635b84a489431adc250430b8d720c2a134c07504d10ff603b83fc8e2f1bd438b44f78df213da279c6f909e521ae37c8fb48dd31acc374449f8d6e127a38cc6f50e31099e03a82668b6f1ad42db45af8d6a16ba2d8c6b50b6121a643f88748fc721fc3f1485190fe2142432c88f11191f0644787c08f2f223c3cb473f90ee1cfa3d4c8770f511dde43b87769097221c87c4813910e21923fec88710251fee3fe87fa8fbb1ff43ee47c78ffa1f1a3cec7fd0f39212642588489073212c41c482d909620b23cdc84b0f35217e437885e90af21bc42b481190de2042429c86f10a51a6e44d869a90b3226c42c47f18fe221b2421c7f11085208e3f8882290071fc44014841908221aa41fc869107d1e9643487a48e77222439d47ff91121ffa381c8970e05224644a8702911b2234381487191261c0a3a1c8910e051a6e438869a802b1d0c00a473f8e7e005239dc73b0029461e0d282bb06b141c607c9070a303066c8c050c380b6430a807c07d201d402603e90089fb303a47ec4fb780b63eda120c05b0481092602d8248848b016c122424380b6090a123c05b048d09e603e8278878b01741e2414780b2051a04ec079013912d635e84b48de71aec3794faf80f63eba0b4c07b02d13e9e02d8fa6a30b1cb438847b98f7209928c1c1b120b3016482c518180e603cc0b68154a2ff167c01947c590de1f12851c0d7214545f602c81b1028d45ee32782a6a2f30ad406d836305b945de3278428a2eb1fbc1af5173878e443a8b8c1b30aea078a8b7c4b1025d45b62ae916b891e14228b4d08f0fdf21043f751678e120dd240cc7f1103145963af8789910e1e228b1c07101a20a040208082a2c30aac8afc0e305e5457603d81b722a5456e1098fc0a2b3016c0d88323028d1dc60fb8220815702ac3b88869107e14ea3ddc7bb04d143d606290f4a2af1dc4055515581d61134064515381d6454622780c8a20341e4043477d85920bca3b7c0ab0ede21dc3be9101026d453e1e88468a29b0d8c0e7514b80ea41fa404c0ab0ede21dc404911aa29320143a9514780ee1d1c890476d815620543b6514588ba134a841d0830155413615c904ca287201c40ac8891029450603e82c501911dae055876b110e1d4c0348005044944fe07381e2a27b02ac3b5876f110e21dc3a988092277019c89cc0070761102e03f840aa26f206c236513596522cac3298b2ea267016c16380c8a2630f5c2335129834a01cc894512f816a44b606382eea2570c543d9512981f2)) (q (ReplayFast.packedGroup 6 0x46474083d31d0d4f0626f93a691d70cdc47588b30de2008400b814b062a13640958e789e134ebc37884df1e114efe29681e29e13005c01193a704423c229dec05d00b60f4c12a8f48a6f702fc05782f2a6f34de49bd53bb8a421c429dcc05b1c96095471d53b79cce095472c53b580b601647a6c30106693c2602d8f4d04b609547844f4d80b63d341268f22a75f137c02d805906564eba9d9c05b1e52095c78253b184a2093478653af818202bc02d805908f23abc79b8f75062a22dc475806312794eb612888b29e2f01741268f16a75701741288f5aa753005c0118220a74f03040578478a2771d6440583d122754e9631a86370bcd488e0cf9222a747415409e53a1856608929cfc73904654e761808348a2cb034c0d3817109de02148b29390a7370b04119511188ce444440f539988b60f129cbc5d925f54e5606280b503d14e4e165829505dd4e46079817102ad4e3e36c8722a71b0adc068909ca7174034120510d835a0b0c88650e9834643a29c4c49107261ac29c3c0af015a0e140298032a70b0ae411c5383835204fa906c51f07fe48329c0d0c50dd14df60ef84770b1520de42f8836952b4df49bf89b702322a529bfc115023628529bec9eb14e2045c5e1537b915e22ec08d88b4a6f34de4469811911b14de608b8115123d4dde02d8243005203229bac87b109e16ba0bcc83102f14dce36a8720a6e3121c94fc6df0d6120ae1cd882b09461a5434c85b5266e0c32415c82b105e214c3ee929ea6df0e6c9b6c5910b5d4dae345868d26514da6293858aa6cf1b649905365891e140c95084d2a6c70e6c9475361880e10c29afc7090e0e1004217535d8a1e14c4278535b8c9e026c154535986a20d9a8dbc07f00fa46da9abcf31079a3cca9aacf271e6a188479e535384563cea9a8c3bf0bd91b3e367934f8e661bca9a6c7432697404c18551efa3de01a27abcea31e520c547ab5349805209029a3d2cd0acd4cf603f807900560064325933ca68b01e4013801900f604ac0ca53438a5a10ba9a0c67d0c814cfe7208e3902de378a99ec431085e11cc1d6533b861a1f744429020a67316c499bc8530fb14cd617c811506194cce17c830ca663043c0ca532f8b2216c2996c07f00f614749924e439c7638a418a8e42a65711f4250532989424c9e18691e78fba20ba0c7c079004e006403d91e7031d4c962448508a64700dc03253218e5e1c922e4c5c90d614c7e03c801900fa00a411082aaa63b21c442985aea637217c312522d887e48b298cc0190052088298bc29f05dd4c263ee9308a62b11e421753138a6213ca988c07f00f645aa936d26d0e854a6694c849ea61f1be4432530d8d661b8c43d930b909e219434785b0a61322143715307859607fc1215305a1d64c0e82a8136a6030b1c97d42878d721f54432828706214bfe10282070d614bf603a82b11fe94bee0fb8242a3b30e0c8ec52f981ce0dac17552f78b8a0eda97ac40b0a3e4962979c0770882212a978c25d1e754bbe15f81ad2139086612681ef04314bb63638718a5d7039c974c1b301914b9e16282ee98ff180463f52e58bf617d463d4899913221e2971cfbf0dc54b8624884cf071e1ac296fc5910b694b768608faca427484c1d852db81d203846f6522988720f4418ed229076d0c5e18b868d06394b6631087caa5af00dc04252d589de0fe2969c05102554b462f18248a59f02cc0f450fda1fa11a2966c84911214b2e3108660a5933fec963c64b0c754b162068deaa58703c407c8dd6a247448c13152c180aa088295fc05500654af62cd86dd0d614aee174864f01260aa295cc2b103e209f413252b7888e16ec1d952a188a64a82719ce33097a38c2842c19d210a04f295ac62505eb09841a342ed85ea02cc17652b3a0261fda958c37703161c42957c301068d14e629c86570e2d4ab6296809b032d4aae5fa92a995be180c5f352a78b1e16c2450c56710922282952c7330e214a8e36086e6825304bc00d8128a5430e2c1e2529f861e4a7634b85b4a5370be43ee830aa53320b444852978a624a562878566a52721ec93552918c8a4922947c827109e16bc34a849ea51b147c04d928b82c60652944c2cf0cfd4a1e36f84d2a50b1b7c197431b85f20d4418d528390e2217c3135281880e480a93fc273069949f62978504a4f707741bb52798a3e101c28152758a4249d293bc79b112149d60b18504a4e714c427a5271905a220c810526f80e601dc91e847d106a49b641484a0a4d71b04810526990f64082933c845108e209c43e84a124cb1a2c8105263824612d2922c517248949862308564a4bf128424f810f072e065c21981bd08c215b292ec4890a05496e0b19259891e141291ec511247943168628366a4af046c0bd52558f8e0a32929c2730c7549463cc879d10fa493e3818687204149361398346a49707e413c524980ee01d49205247a1824082922c07300e2071c0bc5243906a21f481052418b22189a91fc7350e2148f623e84f6a4771b5c3945239901a425c828909d001608ca91bc0770886212a91ac07901c20322919c51f0a111e860e787a1010548c60288220a38303a48e0522f8ec2201a916c38107a648ae1d99229a29201a28a8c1b301d24542447c88f1fda04fa913c7790ebd48960b98082a4470ad41b18358a44300f406b825d07b201a290fc5990c71) (q (ReplayFast.packedGroup 6 0x3ada29dd3ed017a02bc9d38e1f1df23c749fd81e906de4f0a251c3c700ba4f7a111c3d307a20f342a48e39078e0304057805d044614ec7638479088a128a73dd3e11cf53a569d38e7a8a7715241e38e39079a0f441e98223088a030405784a308f239ec71c83cd07a20f4c06080af078e15242228223094611e47d0852f1d2a4102251c1ab0abe137426a88cf11761ba443d88270946120423e81390a76210c3c14e9580ba016436d84d309564f1a111c0c1015e016c02c8021002e34dc75b8e2f1d3a11e42af85250b0a160c74680d5034204940b581d10f461d5c38890f104463a52820c6f1275538e6010801720824f8c1e3802528124fa42928e3907a64ffc7434e39a80e38e29f4d40927c638e41e383d3280e4fa2a06d37b28170db438853e9818202bc9f4540987a24f8a3a2c74508d54f8e71c805d28024f8c740805d07b63a14a03c6f11cf950160f78230a8030f1c719857d004a4ffe20e93b38b061c42737c7dd062138e671c9401278d38e69ff83c7081a152406080af1cde11e42c288eb24064ecc45f84ef1c7150069ff83c72801500e2c293a6a803030405784d508f14ffe9ff93e31ce14ffe1e8805d27c639b29fec6af0d52134a9fdc0bd015e062c0f153f98dc640a6814830ca7ef0dac8ed53f59b820f5c6dc51df83e60892849c2b921253c1e12691de9c134fcc06b805d00b63c1c704803b050221d48698064a7e70b4412893cca7e306a48954899913242f29d0c24b27414c269849332804b009400b86bd07594fb6010801727d94fbe05f80af05dd4fb635e812aa7d7058c9ce532b8db24ed22f7c511265515262a493e10bdd4f8e25993c6a7c313549e353ab878e184a7a6c6df1e9939f61e386149cbf1a341864e3190f61f5499948f7862a3e5a2a4c5ef11ee017472f8e8107b60f5c02e80591c623a0c2ba8e47029a3a1473686f1119e135445d85490a7e234445f90bd0a2221ec41384a69cbf017447b8e831cab15c471948f7a7560f1c73e93a707a223dc9d48e5491ef016c72f824d11ed39f61e383cd07a239f29d9c0bd004205a420f92169cfb13549d98e2b1cf94ece26a857127c14eae2af85ee9ecf202c84b8feb213a002409c4f458b2219142d845ef931e0f1c09a805b00b24ecc2f793ab27d64fbc1e68f67274e3d149f68eb69ecf04d49d58f669c3f02f4057805b1df23d149f181e306d6387a7b3c0c1017e02f4057805b08f23be47a28fd327c6078c70fc189049a3d9c1b0816b27e2387a9f7c0c1017e02f4057805d00b64fbc23c8f491df609347e993e303c606247b5836102d638849f8c2b321194fbe06080af00ba016c02c84791e923af49f6c24d029a22ca9f5c5ef078e263c01193eb079a48c406080af00ba11e478f53eb8bde0f1c09a93ab131e030405793eb0bde008c91853eb88f23c729f2c2bf225517be4c783c7018202bc9f285ef07a64fa623c8e86a7cf1f5418845ef931e0f1c06080af00ba4f9a2f5c5ef0d4a17aa9f3c4791d014f961e381350c294f8e05e80af03d14f867158e7aa767263c1e380c1015e4ecc23c8e70a7bf4e9c76353b3931e0f1c09a80c1015e017427484b308f23b1e7c183cd1ef538ce1e393a69bfb4ec49d9498f878e04d402e83d1131e4d3c6fe93ab1cd937f61e8805d131e01649e48eac932f265c76381711c05265e0b9816d1bf9263e1eb83db07a20f1c09a805d00b2232c4cb898f27563ad40a68ef6931f04d405e80af03c607a40c5836f09d21af44c7499787a2232c02c8e3327ba0f5c1ed83c7026a265c2744e33829e053471953dd80ba0164747814b1c8d265e35e8135017a02bc0f181e90a560dbc4c7c7110c86265c4cf898f0b224dd437453db8d821c5a9eac4070c714f4e327809b08654eae25984e8a0bf0e041fc4e8b8346417a4adc87b11cf1f5418545b7842a19242db46eb817a02bc0f488ea826b239c09a895b0de21bac05f80af00ba016c1e88f3312060bcc9d546eb92b61bac378805b00b23a2c18083309d17137c05e8135015e07a44ad86f100b60164478893d1dba3a2c18a8ee692b704d447388cb09be136405e80af03d24f4c0108017025602f405781e911e2256c48e93d511dd4f6628a8566a7af004c002922aa7ab04649dc53d380ba01641ed83d11d82053477e49978c96265a9e8c3a10ffe1d52833c3d71d6904d609a88ca91d70164716413589b2239c47586f1004a005c26f83ad27a22582099c1350266419a9e8c05d269f0f441eb8f78a45f1d4c40283b09c8748bc0424e2b804a005c1d648eb92be137c475495f8da60cdc9a748eb8e66239c4af8e2b07a2017402d805907b6018c7a588eb1d8138ae36886f292bf24f4721805b00b2008400b84d912b62474095811912be38aa721c05b00b2008400b86d109b24d3c4ad88ef123a04ac08c895f1cc609740a68e5906d6390a4afc91d11de005c011895f0442084c12a8e56a79f046425351a785f2469a90ac37d24294f3602e805b1e0e095c79553cba66e0c2a9e4c14b119538b69e4814d029e38b29e4ce4102963a2a881d10304714f1e010801702554f160a58eaea787088c38853c186c24dea9d7c35110da0d94451c7fb1145088e00b80230c9e088a784c52102c606424a7c7d5061923c64ae88b90396253a473d3af0de2137c78488ef2782136447388b300ba008400b88f10256) (ReplayFast.packedGroup 6 0x15d4114421980be088c02c805d1d5a052c07883c70046500c7c180d9043208a67c281ab0876016402e8ead00b63ccc1958f71057e0c5445590808433017402f83c70046500c7c1852f131d017e1e38425004a088c011822900ba0164a0184630de24ea470e85730296017c75e8ea51d2e3acc10c8df7114a1ddc0c080f31d11086602c805d00b6052c74f8039015e01c4140876702d604548b882191d7e1ea421d92ee8ecf07bc159908d0ece0d843b187af04620c4c19e477780b2017402d8e9f05660f1c01294031d7a22940c087771d121e3c03981a522ae10dc20a8eba914b02f405781e103c615fc213923e8eef016402e816b030246ec74447678502020a2b9c223004608a402e84252752387401c80590ae6036403287530ef21d9c9d68ea501e248147b0476780ba4ea4114803900b63cac02c805d00b63a7c06c88a51c3a01943a98f3f056a06a442584371c1210547a3457380460f1c02e94030452016c7a493ad1ed5118e11484630296118c02e805b0ae63d2c7d28f6d1f320acc06c825127e115ce02e805b07b64ef47a48f6b1f2e0acc06b93f088c7017402c8ebd07b63b02208c52b08211096011822305d64f2402e805920ce3af2175c3c728050a7614e83d707b23e9214ecf9d07b63e7a114c36b26f5047e1ec8db88047088c02e80231dd6047c772822927de0a8402e8d53281a10842128ef707ae3bea114c05d1c06033402c8e8f01e2016c76f810f27ba02fc0578ef303520afc18a920522561e0412687ef1db60d641b082eb04f60a44771805b00ba3b7c0f982b9019a098c3df876710e9047e111805d00b2008c74780f100b63b7c08793dd21461d4c3bc92051de5008e111805d00b6016406a814f004608a414e811f014e067474f8ebd1d4a265c851875d104611aa08fc223029e017402d8059023e3d2475e8f6b01e2118a08fc223029e035401c83c700ba016c02c83d7132e07443d187570eee15cc8518e9f023e3d0a2b9c05d00b23d94752811f9c5603c424c811e853b08a406a82230072017408780bf00b601646a188f7132e15cc6d08f331d5a230c9a7819d1c3e149c90b8f17084e48fc14e49978abe3a022b9c3c7044608a447b83d707b615cc4cb80f1278238422b9c05d078e016c2b9499780ba01644cb4e11829e035401c805d033a43340e783150f463e4c3bb811f093238aa47bc2290046088c02e805b00b23d2475e80f126f60d8447b90cc9a8708a4111814f115d08a60118223029e0354057805d00b6016400b816b02e608a47a48ebd1c42067404e827b1a8642841498f1f1eaa43c40f782b92245350e02c805d1d7a016c7a48f6b1a8609448958f96845301741e3805907b608a47568997a3463b02114c3db00ba0f1c02d82291e6615ce8d18f4a8453088c0b583d707b6265c0b9805d078e08a47118e1088c745548514229817a00840b4802300ba088c0578017013a147c327822908c63684461934f0e224de42b984150952140a231c51f078e118c012940c88c701749fa940c845308a46a1819d07ae053c06a805d082a3d94128912b1f2508a66a180af002e027432780bd004205a428f819d029e035402e83c7085200943888e55045210ec23184371f4615cc4c34e5580ee3da4128912b1f29350e02e82b3057e3d82114c0af002e027413d819d01e2053c06a803900ba212c83290810ea6427c03290a31c3a08a473d82631e9d265e0b6814f01aa017402d80591a86265c7668ed31d123b540ce8425082a109c76b940d00ee10dc76790a30566411a461c0230446053c02e8f831d02230a011c023033a016402e81a11caa3afa011c3c7018202bc01184789c3b4fcc02e93cd049a3c3a011c2231d2a1e8c70e8757029e017402d805900463a7c74ec0f120b5008e0a780d521e2008c1eec57d07b9008e02e8017004608846b34e1d8446053c08792171c3a22ba74ac55f0446053c06a81d11c3b02f40b5802100ba088c74a899702d2146c0b98e11078e3a7420e8e1d07b2388e8d18e229d3b017468693b29d2b05b40b580bd004214942098e95240605a274ac05d1a860f72740c563131d39760b98e5c9cf702bc00b829701391cee03a81f30e75397606780849c8b011c8b24e3982e646c22a4c4e9095714a4208c48709690f762c184230e21088e2a4852f078e017402d822307ba0f642088f331cba12ac7a544118446104471c8e450b0615f402e8e7b1a461c4273dd3ed0e2139167198e3987ba0f641eb82230a9214bc1e3805d1f063a042558fa49c5f0c5443f4e1f829a46ac03244ab8de2017402c8021002e04ac255861310231b6c269441190220f7401e83d7044638e42a483c7017e02bc02e805900463b1c7568411280606ac7c08eeb0c9e192c211844101aa09e47088f51057242c413f82ef1eb520461ee83d907ae088c1e3805d00b2501c7608fa528063bf40a680bf015e01744598251049a3db498b8f208a770a0404343dd844638e41e3805d1ef20f747ce83db23463e7a1eec3c7018202bc23c805d1c72088c02d8f4300b23ad42c28ef7029a0f7412a88b287bb38e4111805d00b23ad42c28ef7029a11847bc8f9f07ba1bc440888cf09472204374422389460f441e68e391cf6128c11183cd1c7201642c2853b1c5e0534722453ba7c2128e11183d1079a38e41e3805909463a5429d814d274e)))) (q (q (ReplayFast.packedGroup 6 0x4d4c81053f58c022ee29f9c40b089610ca8d5d1ab15094fc636b86b0a4c714a41d59262a7df1acc35a8be8a7db1cac88849638046258a9f4c351241d4f8e35986b9126d4f86017801f02554f7e087830ca7bb0be418753d388ea03229e6c11906191cc635d87310e214f261688368a1af435c81046e782321b9a920c64524814f1e34c830aa78b1b241a88718a787056c0c9525f8726102a77bc52d10f6220c413884924bd1c86397872090ab1b6c2f848378db21ca2342c82d10a91a0e77b86830d0a189c41b84f69def1f9490190191ded4f0636a85f0a77b0cbc9d9c1b5020a05a29d6d021215721ec3ea882721554eae34c84a0a75303a423c53a792b61ba29d0c7d726653b563608ed510b94e7e43d86e89cbf21943a1887b2026397c371539b88ae4e24205538f838e05f29c6c2f706914e168098310a6e31f4c185536f8ca632929b4c11b023226fa9b0c391005e1aec36884d327120c040a35353a7ce21ea9a7c47d26b94cf624986b0a62f4a3c43d52f782864b96249810ca5bf037c8d052d18b22456e301915aa59b045c37352a5803e0882941c69d0e2149ce0d78378a4df0ba415651238e5e448a92dc6bb2549495606181e8a007400c374525180aa10ca924c47524530ea42194e319c623eb2912c82f0fba4cca814d0291f59483e8628fac9ce739a473b87151ce534a655b811b19553496809830c9a43349469087151a51481e0d780c8a4071bdc94151d38dea219443d90bc923b008c48e51c1858a0bca8d5c1c3140145e67388e410ac639ca8b2c11b22ab129c8f38310a27b1ad4846513b838e05da895c1cb1359448e39387250daa3a52888c6cd0e4943c60e38c5ca1c307e411050cd889242c2860c6451941423637b8645211942ae25090a38d320c32846c591250541d637a90698d82491a833d0c10dd1416e36086c5175d411e85e90419f5a2eba81ec6f50dee2fca818c6f7248d40765f3864517dd403e06c9110a0131acc9284fa3834a41a23ddc1a50f753e7e06c913a9f3b01c49c64f958bfa4d4a7c9c0df05c53e2e06c9228911f06ac4474f8585760d7a7c0c1b7241d3de621e90749eeb03648184c7d88c231f26fec64d1bf914ee020853a9ee319149b74f6d8a3e4d827b5c6bd26e13da622392f698ff17d463f4f6581a602127b0c03f24493d6e28792729eb3034c8e94f558576098a44dc0dd1135225e06d8896912b110c44a4f51857a42aa779c5211de53b3e28e8ece9d73080475c4e3380aa38ca70ec4371c39297e0db8a5e914b06dc4524db981c636e272ec03f1cb93d3e29693d29e970b247e94f498a4a4cf27a3c64525bd3d0e16792d09e7f0d444364f2b8a42496a78fc51124dd3c760d991c090eb033443a4f198e5e4e3a6fbc5cd1bed3c5e0db92069e2b18cc8074f0f8e564072431c86312653be62e28e8e9def1a5427b4ef382c6141a772c1630a0a1abc1a64ee388ba3b7e16680c89db71aa41a34ed7842a0a3276ac87d0dc53b4e0ee93689d9f058c7154ecd83ee0902431c9910c8601c403a864f0c9626644899249042a49544314ec786020cb2761c5f9042219249534ec1858e091a75fc02d0036088275ed13d000200349094ebb8dae46fa75cc31f04893ade0fb82449d6b212c759c00d07613ab60a693e49d571abc1984ea5a0aa019a74fc37d07693a5e13e91789d2b115c16686350cf13a3e9eb939e9d1b07cc9c24e898aa24962740c72d0e4939ee028812c9cab3e2c7c886211ea531f61e8829c98ef31f49728c769c7307bc15f82309c670a4486c4e2b89121412711c6b1224e38862ce80329c3f1b0481e87169c3b0dfc1fc4e118ba24e62704c1ff2011380e02a821f0c2a0a64376841b0e21297e22a85010ab9292e325859f080a18e251eca3d149629541098a5e9497083c1088a70947b28f45258215147d19de36d85e68ceb19d406386769bfb09cc1534df78d4a1a7c355900d058e090a6fad0e102b136e61498997809e02722c1c37d0872480483587628afb078c91f81e080bf0be43a840258b8a4e6a011c02500b2265c02f8023078e0f441e993a723463b0a111c52d032d00964cb802304460f1c6dc83cd004a00e42be85710b0616142af80590e220f7420e8e8d1d7237d406a814f034238e2012c059004a34da6dcc023132e016402f83d107a63b0c378899700460f4c02c83d11cfa3b0a6a1c5290969265e9e48222931f144423e849e91ef035482e48c38e2e3ecc81048b383de4e82455d2cd0ad9229628081688f531a8434e84d28ae706742b947a18f021dde3f792228ecf033c3d0457381b64172175c6af0669017e111810f00be23ac01183c700b20f44a0193c480bf017c03088b280bf008c1e8805b00be0bac79b90f127523c62175c22300be008c1e683c7018202fc057805b05d6367c79890f121463c547ac82ef23b60a7c23c857d247d0bae111803900be01941e382eb275237f2175c41d004a030405f80af23b611e420d923e80bf1d4c3bc802307a2088c02d805900be3abc79b80f1240a3dd202fc05f05d6500411180590ea61de401183d11dde3abc231c19d084b03c409c42298b0615f43884219835604e202fc7530ef2008c1e883cd044601647bd8eab01e2017c2c288871dd1017e01183cd07a238cc7bd402380be088c02c805d1d5a052c07883c70046500c7c180d90432) (ReplayFast.packedGroup 6 0x55662978724aaaf1ae4a7490751849555629795538dae4c82aa8c2c506f1553e37b94e8a4e31b14938898e802b05543c78014a00b40148104fc59f8a553623e886a99671be437b8cb2a6631bdc998554ba49e1f7418586930d1a491a989c47d262555262a88f2aaa5754ac1a355478df21bdc6465545812e01440ca5543931e2f52aa0c307068d54fe2888cb4aa7b0be43628318aa7714542888cb6aa730b641b25537996e11f464c531580f201fc05680bb262922e601188b8aa6b547c1a34c918a1e3242a95d52b2a4154ce03d8348aa6303a481c552f97e614c45e9552d8df21bdc5e9552b817e09e2827c34706f20b14827552995be181c5dc50678d66419aa93c349069601f4a8f552580f601f41a55523815a02dc0f4818eaa43547c019815f0691547e18383090065544e1a5834900fa1aa4a894fe38d723f8aa0cd419264154762878ccaaa3706440ca80e103d1546637c86f7198d312e37c86f71895545e37c86f71831493e442924ea7e74fcc2185515858a09e2a89c72f202e0d2ca88c2cd0e45543e18086d9297a0cd2a86c301106e1b64a85c3471e2a1ac2a84c9632a0f100c01955058d824cea851d0a309e54ad62cb86532569540e2879442aa0333143238b7aa9ff33d43238b9ca8cb0984a3254fd83b60de2a7dc6df1d8d4f7e23d869927bd17ee107830a89db17ec85e91d310f23ec42769470a9f3030c80b54f78a1e1bdc3f2901910e2217c7ad935d02a61a5431394f584c20d2a9efd3df096953ce1f88478a9e3054c27b5385a70a1f0aa77c6b929cd4cc637a86f919910c3e35c874310e2404c3e2830f051a020499854ed821e06f40c854eb841e50a2a74c6c5281d4a6637c9298a9cf2194a72c7f506d1538e0e394c902f9538628a850f1919537e01983071c4550c6a1892aea9bb0a0418854db83864d1aa6ccce50c023202a6bc1532739448e891872f1db5535636086c51869534e6728649172d349669286870d264ceaa68d0bd299f3f0443d869711cd4d4e34693caa53b4d4c374529b842a4a6a5edcb8519a219242948b8519a208545ed9021021e21ec25a884f0faa0e5c94e54cd838605daa65cb9b0c9233a2a64c6b90f321e7480987030d260c3289dc51722752f6e66c93fb17b5528e10a94a2958f08541098ac6a74304540e093a0a98f0cfc1bb54c5842a521aa61c6dd0b3a1ac2a60c21504262b32551caa3196e144c5544aa38a1e145c55154bf8396529aa5ece09068d52e629494b88e371acc5e78beb17662f645d485310d820d4438d54bb97ae143c5f054b9812e52de1d58432a96b2f3c2878bd8979b52d45378513179952d6287851714d934963598d24a9671acc96e8c2ea96330742878c16a95f1acc9234ac5842a2b12a56c50f148d52ae81084b510f6043c4a746e58d661b92a54c6ad068d529e85f9020a94b0c047b554a38e8652868098851061e525c2da549f84222b8aa4ed15b1579509e5aa86c522b62b3a76ac5fb1daa509aa4dc10f266552663008fc09a4b503c3a1868d1a49517e1078b14a88b51147a353a78d1a4e9a7d5c64528bd2d96a218fab0dd208543008b64a92f0e5c08784b4a92b4ce4188549385f24e9aa48c0db116515861a88fad27d221e42b08fb110d9523e28e8489291b015402884b4a91720d47ad948982a60d22a43c6b925353ea61a88fa8a90b1aec18086d30d61520e8099428a903301c2878c0899132d9c2878b6895271ae46059409168d2a46548850f0a262a4a548cc890a2e2a423a5c74b0dc5469e1a891a6a8ff1914971936ca85b0b44a16547d8c92219255fc21504262afa54fc519153d40e62969038a8f71444a2154798232128294ed29d06151d26a3c86b719922fcc5cd8cf90df2192410a8748a8db1f74a3654798a221454659449f8736127a54fc5110a2a2a7aa3bc8510fed51d602a83aca8e7191c44854718ca61b1c38b529988fa4a62934c2f910e649a2a37c2111f8151b6346830aa8d7144428a8bcc9973144428a8cb8a8d304649d65467838e4e82a32c1530695518e0168278a8130854a04546181c20272a2fc64716b1517628c941ca8b7045c4f854598d3a1a7c2f3545782d20d2aa2ac20f1601514e99384a6a8a30c0495786d3066e3824196544f84262b3aa26c6d3066e0cb2a25c1650a0a1a9c3924a7b8a2a29eaa24c2f90d961a6aa23c6450c8e2cf2561c2131585511699b8310a8871bd4a20c6c1281d50fe3018b08a87b072c455543b8d5e0d22a1cc7fb219d4a6635b9298a86f308ca158b88a86b164437b86b705f21b24a1487d90fa6214c34d849b1e8d50ce10a9407a80e3eb24adc21505f2256c810449da04221ec42787d51e8e1274188542582c65092a18ce091d8d50be188830d0d321a3425285ab0dc550b60de83689ee318047b849e9838e07044f454158d865052a15c21528530be41854ee58a423b92737ce6f0e05509e2cb86530c45509628294238d421c4294dd29b0e05508622b80c8a83f4a0c2f8541d82364eb69b593aca7430d449d043938726168aa0dc15324b14a9e10992a6a8331aa41a4541781020ab2a0ac5f50dc5504e36c8724a823428c252540f8d72491a56ecbe50c062b7276dcedb0e492576011895ca8131bdc2c886451fcb3f942d8540785f2256aa01c6db0d6150062258478963b181c2fd8b1ca7ff071c0e08a2aa7f7)) (q (ReplayFast.packedGroup 6 0x88a3a8c07f223104d618786bb02c61484aa48f2b0692153c2a9916d05ee0fd409a87330e2210640ca810f06960984920885d20260c345ee45b583d25652187c9d5061e51442da875119d22f946148a2f0dea0be443084d9197a4c9c64f4861a8a230a45f282f90d761cccade81630a42123c3888509083213640ca8c9f021e14547f147518b6a0c3ca2887330d7656f43a884d9140e2f9c37b86b90e8620a44308ca12aca28c2430cc171442566464547518d760c3c39995bd0dee16d40b18521091e0d24388850905ee106426c8195021e2f9c7f18515194116d618794510e66275435d8861266227f42da87512b7a27d426c94e093eb1ad4a288743202620a4add89f909b227d24fcd56513f127d6606942b16d91d46ada85910c8a1ad426c87e50e86406441489f5145211f4ab2931302a61d444fd4a298d6a19143a19013181e50ac5b749f5a02628a44fa8215169227645dbc2f9279927d6809934b06220be44fa4a2996ce520c60345b593fa275443093310d6a0c3c39986bb145216d45e9952f125e56f45db84d917892ede3f290192626054c9a3834b202e06f4aa84a2989b256da2dac5910c8a27f44ea886126621ad4187945109b21f94438901910a616d45e3847d2626054c5d687518d924e343a845b596722efc2da821115ad16d62c886450b6a0e6c26f8bb693fb275443093310d6a0c3ca288bbd13fa532c6648b9b186a143c94d49fd89b2191435a95b90e86404c4148a2913fa0be49a58bfd842a513a4fec9fd2aca304a514cb7f1452324c10a9574977b2fcc5eb94bb0c8a13645e592990736137c5de4861861e1ccc4ea86bb02c61484795848f0e2214bc28483490c860fd417b841909b206540c9810f037a0d2c1308bfd0dea21841868fe30fb2145442f9241194d21864308515178d2ff65fe830d0fb621249ec8cac97fb2fcc5fe8bca958b084c56255bd8c863f22addcc1928562de2a41c215290556e628a850f192521865f7924110c221242b348a19142409aacfc3090691462e028918aa89f513c5a254f7842a0b64145430f93aa04d499894d3061e33b462b8cbf0a62143c5f38a310d7256f2a32cbc3142a072ca77430f93aa04d4a6995b92662567c298850f0d6a56ec18795bd14690c3e4ea8135266214b4a6995b92b3e56ec298850f0d6a56fcae085910a62143c35a94d328e62194a7b94651072227431093131e7e054c1a482f706020c3c5d655c1ab7a2782adfc5310a1e1ad426c8a192b7b072c9a355bb8a1e1ad45028bb50e8620a426c95651889567e5bd8bd5042a289435a84d918be567c64755b98d6a4cc46668b9f19ee143c438885317ee08547a384d9195a0e6c26f8c86a75704643a18fe310524eaaa32c50f0fca406442c931328ca1892ad3c5152b3f046473754d3a9a6191c3228b8eaaf3213cabbc3970b690c3e10a830ea9031454a4054f98a2a32229e7cf3f204b4094a145385a9f2546a967c5910c49316662c8a3317263304ad38b24a037194c5ca428d842a4e141464c67842656c209ac52102c64c44795848f0aa648cc09a84030692547c04b9017259e064a5fec51522792d76201951e93ab1aec39586cd2af23f243218bfd2a264c840a981630a5e137c26c95b913aa30ac65f8a312b1e32824eacc5f2b4a27545ae8b7b2b3e2dba62fc5152af52d7610a86b911221d0c416883918ce323c512839b279d281e28a850f1915275662f8a0713aa2d7c5ae81192a9a406c2f74c5f8a2a143c62f4a07842a1ae450386f911221d0c41c8c6790d61a649a54a07940e2ffc6338c5f05f21bdcabb55b997ce2ee45ea959f178d56de28a850f177d56ce10889c2ab5b084c565559d978e565e1cd898e97fb137c39586bb1f92190cabc95ad0d722ff4acb95a52b6e56cc65f959d146156de35c872b16f656744f055b3ab4a56ccadac5150a1e136464755b3842a1ae43a1901310a250a461989fb180650247a383d5287956c6a149337265d56be37c86f716f1565e0b183492b2e0d2a5fed5ad0d721cac35d8fc90c8655e462b8c5b16b62ff437b821505f20c2c3ee87030a2a136462253cb842a4f2c99755ad8e561aec7e486432a9254b45da8be713da2f5435a959d8396143cace9346ab5750e457d55a98df21bdc65e55a78a1e50e2acfc39b2b3d565e1839596a63721c42c8931aab4b1be437b8cc4ab4740bc959830c8b8f08ac2e351118e563c3c22e9110a7a711bc9e9519180ba4642ad0c2152699567eac0954c963f083c58f49f993be50ac4fc53258a56058c992559d8a5e4442acdc39b2531566608c9562ab2f3c3c1668278ab2b06440c99593809604aaac8c2cf2715563e17c9326a8e71bdca394719a0423ecc38c558d859a3aeaac5c6d50e4556260118960877712441dd8394ab0f1acc83a5439839650e43814ed589221ac2276c4ed1da9561680c84f2ab070074016812aab0320d4414898eaaff14bc9f6557d809e0652993c119264e17baa76c4a129da4d1aabdc50f191d55e639583012a1e4abca098f0f1e2a132c9f8557782323f8aabac119062155ce432889d0e2d33e637a86f719f155c637b8864aadf41d45eb556da5ba2eb2ab5c4610a5e1592ab4d07517e5559e51b9565823217ba9a8c6db26a1558e17c8fe2aac307c439f87bd04c527d608c89f4aabf1a2c923555d83f25452aadc3bf0ced) (q (ReplayFast.packedGroup 6 0x163410a848727f64084087887b2af212d2636cbb116ae0d240b18a93144e2f447b5858d2a022dfc10a84d718da310ea4c8601274d2f4624386bd0692058ca998b3917a619245498bd70d824084931887b10b64ad45e88bffa57a530ca954a938d7a2a4a5d8ca27061e1d244b48bff1762192436086b520ea538428a859122b62bf25ffc6b5167256dc324956e974b4af4a61952096af289c6218ba512d228ec5ff8b5716922764620c3510396483a5ffc6c10c920854a6886012866135c5ff4a3b94762ec65bc8b670c8a1454a214a3b9e2a145451d4ba59886289c4b48bb1174a15846204c43944e54cc3a486bd0a56310c243896919162d245bf89070d8a0be49f8933b021e12d41a39263074a081ca904c8b92d231aea198c1a988725a45ea4c419e2a2ce25e7c6b5042a21443a14a278516121c513850f0df214ac09a8bf509961ad43a194c110a3214480983110616043c34b957709692c4e36b950b1d75289e14581350692135c0b18c6b1626018c5134b7d8c8a2c52549d50f090e1304a864a3b8a1e52042b08c4090d3180c59747c78c0651ba3a4c28b061e04d43e393312b7221a43a486451476324c5fb4a3b96fe49a45eb49ff8d661914432887b208253a49348b5490d356e43598b7119522f2ca1f94088f8f0a2c359830f195a14543e38b9b29962b945f947c785160c3c656851502c60d3413085210d661bdc3228743211a20a41fa85091de611ec29794ec85170a2c4ed4569a86a521a145c13519ba04d41458b9c85eb0be4364886885173efc187828b05ee145409a84cb0d6a33e4ad08a2a85173efc28a813509961ad41878cf912d227fc1458cc70fca4064a449312851704d426589ff19f205ac51582f5042a1ad428a887110a63d1c1ce839907361f9442c90190e061f743e38591211a189476b828b0cae0344042875f0ed21e243fe882307f211a429893130ad246041884a2b826a2fd24ffc5150d6a33e45fc8ccf0e8620a4ab28a3a8b6b14840b186af061249d49888553202e02cc2da496982c60d22435c4910b36500a265c6490c8a2e62187c86b09962e044ff8c9517b2334432386f70d665524658851108fa1b5c1878c1d273a4abc0a98261145620e434486e6861f334437b86b31702191c288830e899727fc43589692a26054c0b195a916fa132ca698a928997132c4b44a93940e1acc36b93210a5e2a4c3628fc5182d2a4e5038a93281e2f3a5bec86b12d2544c0b18a072b5227fc3598c9f16d6191c5e187432026132c5be8c0a92d327fc43589690a2a310c59e93ad02322772621c9ff10d625a428a954918862f949d68119145d310ead485150d66191c43287e510f6216462186d9273a543c957943102a60c8c13092470dd21a2434586c30be6189441c8651197648ec26885ea98871acc28a864725ba2ea4aa5820f15d525a64b49549140d25a65b58c9f0c8e1bdc62189690d6651cc3a18865109221f43fa954919162f0c6598c0b273a4abc0a982610d060fdc50a9465039650f481782db05aa159c37481ad07b64682659c6b3193e1bdc5b586470e86404c5bed455285127fe43589db826a33aa435cb7d13fe55244358cb30d6a4a645c28b3b16e61914288889110ca1d0c416887b202650bc08c89daa53321ac5be89ff2a9254fc5ee92698d6a19245724cb7a192119a5bec86b192d27feaa4886b19661b5c09a8c99196e54dca9d813519b22f7c5c485910c8a1ad43a19013286e4e74957815304c220e6a3987e51072216427992690c4921aeaa4886b16fa27fcad7851516824eb408c89d929a6324e28a86b52a96219494c85ab273d312e23e8c9a977b037c23449ff90d62df428a86b50c92312c4ff8ae52a9254b4649939d255e054c1308bbd17dd324e32485152485312e324886b16fa1454aa486d70d6a544c99084cb1d76054c29785591896085464995171f8a306a625d51302b6054c03d872f0a2a2f5423e954d106a20cc43e8829108a12842b3810f037a0de411182c90122408406486c5123127fe32485152a921ad462589ff176a1d0c4149565140927fe3248bb113fe046469252438d6a55b2827c6ad0ced3c5632486b515ca54b496e8ba496fb21ac28a95490d6a04d4a8c8f1516862e645be86450e8620a4ab289e29e2b04d4aa4951910d6145435a86491e2a1d0c414956717e93c5609a954919952ef632485150d6a1bdca3987e5107221649678651247614bc9a3954d03962892251c85309452a4e921954c90d755244358fbe89971b5c99085590e5e1c8ca89815b02be01ec957932b0602543cac68f15099609e406493f1003a076c386812b209e065a435cb6f2af6551c5de86b515264e74957815304c21f9442c886b0ca24b3c5e28ae5842a552a435c6b5112220e491d852f10d6323a549cbbd25362e8c6068a930c062b9294dc6b50e86404ca158bc690d7557c4354a2994521ba2934c52f0ca21ca288cc0df056e3f0a7dfc135195532e637c94e899371b149344c9385f20c2c3ee924e980f143c9a64bbd8c9219145b64b158dc628a67df932e93fb53f406446858d0a3d1a4fcc52b02c612241a4850924c62d72187c2f90e86404c2fd8b14826b0c3c669830f026a335a4fac3bf0bd504d6187813509b22e1c65a8bdd192e085428886b50dee191443888531e8e0e6c26f8c7293ab32e464d4861812e) (ReplayFast.packedGroup 6 0x1454606895b16d9121635792750a5e058c290830129aa0c2481088831092159c0de9594839313b4180828b02aa0c3ca6a82f70d6a05ac4968bf3167e2f1481e86490a2a07245e9952f08fa2b74823887b10f2209c4198873251e3ec425093130b2616541ce903701e600560d28014839313b40aa828b061e2fcc35781630a4249d42978bc50a2a0c24aca8b0f037a42fa0aac4ed06020c2418386ad0d520bdc357813512ba242c48b81c9126214ac42389d502aa143c63686c113fd05564fa8b510b221b0437b86b502d6326c810887b10f2220c419885b1f6221249488b7b0a62121429c93db206e159c2b286592036067c06e8915122205524fac5910c8a509a4eac52b0b22191437b89d4908f164432286f70e5e544c99081530a5e27d45bd850f298e06f42b38845108e20cc43e926509e527d629589d5842a2754a03850f183524c618781c9122e2574276830105ee24c4a7c8a3b16c124c632286f70d6a0854a03948126990726276830112ba245c5148a2b15ca0c2418386ad05ee1abc4988b39168a2ccc29881c8926328ac514891712ba13b41808309060e1ab417b86af16be27d45d681c98d82164437b86b502d62f547d6887b10f2220c41988731f622124498893513da24cc242903728e214e42b38355033e2fb40e48155a2ae1e3c0aa84f507ea498c0198b7f874a408a5afc9f50a622f52515c917121613b418086a9026a1cbc990852f14562b962878bd49457531c32286f70d6a322a514c30f122e2574276830105ee2d042c886f70d6a27d436087c715ae2b5423e8873252527d65d786c50f8e2b8a48bc95d09da0c2418382f70d5e058c290850914521d240918a2b02c6148428483f52a9227d45af85212622245ca8349f58b22191410a94a110ba27d2515c6af02c6148428483f515ca3eb41808bac945313b4795852f2a92257451481630a421abc28483f506020c245154b618b2219145aa86c1293928aeaca81bd16c228ac2b3851516922d1a515ca2b10892d8632286f70d6a08549a38515280e304c5afc6c115ca4082514c1630a4213b4357850907ea25741808a2916662d265728fac945313b4aa4895d060228a45d786c10f8e2b42514c95d026a1b145144ae590f628ae42d89f5a9ea4902485c95d09da16d44858a2b13e928ee322954e945714ac32286f70d5e0bdc1808a2b0a1e2f3c5a886450dee1abc17b83011456143ca744a2b8a5631ac5a486c513ff310c26b8b5e93eb2f5428786450dee0c04921490b89da16d44ae86450dee0c04187890b13ea27fc287944119262dc24ffca3b16fd27d6485830f09da16d44ae86450dee0c0417b86b5042a301c51d95b91e29242e27685b52b6e0c3c4ae83010c8a1bdc35a90690dee27fa2dac90b0b69275635a94a292bb28ac4ae828b09da0bdc3578135173a14ac2c886450dee1ad410a94a12a3a1d0a4aec28b0a5613b418483070d5e04d40b185090e92048c99684d72a11242ea91852b06120c1c35781630a124e1480b8123017e541a3a4c52b096a10540ca44ed93aa27d43a4813509da33642438bdb0d821b1466d8a93183d13b6572864513aa25a44fa87490a561af4a9986b5090e2e2c360895d16e6242c5c282f91696135c9318b6109da2e945c14b85890e32e24aec64515ca16444fa8b8b0d8227543a4821528663f042fa8601170a121c35e953309ae498c4ae8ba518dd2e2e4ea848715ca27d43a4852b18022e2c5498b4b0d8a0be465ccc4309ae2d82621c60128fe525c99d4c0193aa2b942c8864513ea1d2410a94331886300263ad3530b6130065c28a9309ae31d25c2c4d718012d9636d86b1162f166c7104ae58e9204d466e49d593ea1d244ea8b85042a1924145830f19b61b04a688603162d27563a489f505160c3c322896913aa19142c886c122b62b1c57f849d2885275635a8b8b13aa2b92513c6c50f8d27d63a48bdc920f0e9425a474993ea241c5138b650e92534c5ff85310d82143c8108b0d0d2a456c5644bff8a1e1ad45ff474996ca27d4483850f0df2289c3a484870a562ddc5cd94d3152632cea748b4e96ef19245e74b6593ea241c5138b7716c9322e0de934697632c348104b778c8a540a5b2c7490c8a27d4483850f0df2289c35a8b770e86404c43e84d716c92dde3a484870a5619144fa89070a1e1be45138a93179e2d44287864519712d5e23e8b0c961f2b7485e4b0d90f620cc57bd48909e51f1e2c886450f8d28a62c8864515be4aaca3749f5920e143c37c8a270d6a27d459f864925ba2eac5148a9320d22fca514c30f2ad127d632289070a1e1be451386b520d227d44838a2714522a4c5fb4a298c8a1ad428786f92ad927d63228907144e1ad43a4850f20e9241e5148bb10d7a2d5c2438b1329a625a4513890716f2332410a86c129a2180c587490794522ec435e94d3090e25a45138591120e4abc36f8ac52a16382425185f30c02180c58689f515ed128e25185b0920f28a45ab896917621af42438b1329a6289ca998c6d18d62d244838fad10f6216c95a8b770db61ac42ce859b24c65482636cc6b16fd28a6a698969144e2ce45148bd297ff192483a4a2995ae08443018a28961b17d45864bd18a2a2bf25abca272a662d5c5d886bd0a56121c1a4816317a231b43608c8b16f21914810887b10b6498c95a8bff16ed322e36086491ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c76a4b8dab024d3a5c5c48724c52e1636d933c969301fc5a44b838a2a15b25bcc343065924560b0891496eb123c94f4b61a2da141a5afc2c5059218ea5aec0431ec92d3e9ce833e969706d4082814696930e140194b3f8d66474a58fc0091095099631082648faf1f5c1854b1588b20f1218dc6c9063505760ae850491df008c4ce88ee962700ec7c54b0f8dba28ec3584ae98072019a4cec99d27623c12573c4b7097e07f2572c6df267928ee1818a3a95bb0c843584ac3898e2a4e25d86b0933b095c4ce4a3b860a00ca515c2cf04851c66360871891871b04461492f925e546a514cf5f04a23cea4ffc6df09260c1435849f995ce14c457449f59de23ac47bb8f5f1c5e3cea4edc52f1c3d275604d9342933b4ec4794499b80a604aa4bcc145250d25de3f1889e92bb149c398495b8202040c358493184ba0954794492f83660642496c52d24110e562488394925740949e249278456400248bc08f0325245624b85048b87170c34d491189ae4b4a27ac15309ea14bc76d490f8a4e48fa485c2152929211e1fa8fde907311f4288828a8e931b6c2f4471b8bea2fb2342c21529a117de13085f68cb3058c284439d873a188e26a80148bef0fd431345b58b22188a2cac5f719e11586300860315f5127600e812b242d0e761ce801529a6158432c93310b2a16d424e8bef19ee51ec66245b5973e1b042da449d8d6a1a1410a954b0a2212743608ccc8d0b2fdc5ea86c10a221b9426d93f48b2b00546568ca716de2f1c36082150b2a2c5232cd1d5002916d65a08b7b0a22503a2cac60109b6318a2b0c4ed0029132e37a86f7195111de1a88364873b0e74265801509da32ac26d8477198e320c288959a88ef005427684db08ed14e610a8ac289db14fc7954477999632141cd8477090b2e7410a8bf488ef1a144c7439d89ba0052187c7dd278d0a2eac287e4840f205440e41c982b60d220aad511068d04d623b84710191005600a8cd3002a055409a850f0a2a32f41038c9e826b00540aa813519ce1acc0e48ce929a641d20e4c155002a2f940e482072b5204d467394d3152653a46144207826a00540aa8ce717ca12144b441c9826a00540aa8ce7061e327c67486c1039230a418093eb197a11f42ca41c9826a00540aa8ce7171a2f9458f940682ab0724287850d040e0c0417b86af02aa00541ce84ed296a52c44bc897724c61b1414544ed86020bdc3578163265a55242848749021e048c27686c12676249c5ae44ed97d640a4617439d8392145400a8ca085170a2ca8f41c9840e534c1808155002a0e740aa820706020724a6986a90d661bdc09a872f264214bc64594c6873b1acc83a839c840f00544b484ed0ac20724a69896902aa00542da8313255e2a4c7b5820704f20abc1b086f70cb21c6c3608531204221e4441887d1f622124a4590270a72159c2b28077033e037490d471b8d662fac5c98b250e06491c107946c8cb31acc83a8cc08b6b00540aa81c90ac21af42438b13073a1b04a6985938d6640c22b0c0150e360c3c2c9439d8dee2e4c32394b28393055400a81c90cb20c042da839d0a1e52c46248561198119660e48155002a54cc32c87010a1e20e435e8969090e3124660897724c61b042b09021182e21ec42d92b5174a32ea41cc0150e3725a450346598392055400a89690cb23eac3238b9316ea27743608531297d196637b86b320d21acc62c439d8dee0e747d58647169a2e4c62089dc8b27055400a89690b26191c5b58b9316ea11f436085958a622ec22c9c6f70d6641a43598beb1726552c1078b24873b1c6c35994e920ea30ba0e4c0152a9213b40e4830f002a0554aa494d32a460c0435482f70a561acc37b859310ca1c0ca748fe30fea1f745fd8b4d182e27dc087830b03964e14a07836902a61a24345839c8b271acc96e8ba885170e94a5541c9861e2a4c0e4830f0d7a534caa48155002a121c36b93f1069216340a9828b09db143c65f428b8d661bdc43287f510f60a2ca748bfb13ee072c923954b06d21a2c5a6839d8dee09f441c428b9f5a305a0e4c30f152655240aa86b30dee00545d49447296a4b720aac9db002b005466b815505160724295801509da0c0417b859316961b145c2428b826a005466e41c985160c3c00a84ed060205541ce85910dee1ad42ca82150392501c6048511182916565b48b4b18962dca1cec1550516005427683010d5e058c290850907ea0e742c9c215280e30821cecb491695072632286f72aad05565ee8015802a0554276830103920e7424285930a1e3064a198b788b2713b40aa801503920e74242830105ee534c35a924f0fba0c2c10a95af19651216295830105ee1abc0b185090e92043c99d954929a90e760e48155026a2e6427684cb002a14ac357839d2a32331c2878bce873b055409a899b133a27e400a41c982aa1ad409a8bf1167e19240e48bf3207a0e745e9850f20d10e762768155125624bc00a852b06120c1c35781630a121d240919506839305542768b3f0c9204d45f8830117561ad4aa4952d17a6143c96e401589da0c041458155061e535435a816b039219642429331108e2de45cd890f16da2d3c23e8531193640842c9859510f621e441388331f62263c2509313206e0e740898014908f4cc432494c5186a2ffc60c448589da0c040aa828b061e53540e484850cb3) (ReplayFast.packedGroup 6 0x2e403f807d26814d2e0b781d0a37301ec8dc5349891e142a633c64518cd4cf6049864f05560ab413780eb296e00ca854c60121514cbe38092438c06490a98dc03302ce549a2a0c3ff0a82140a17ec3450d61044617e8111061946a68d48dcca29f0f441eb914e93cb27944f9811b135d4c462008638a29f453c6e151a987a2370a473c84f11ce1a5c2d94b3b81b2035c6cb413b81e204ea0fac1ef03ea0c2a11ac1ef049a08d2529cab10426294a56ccad917b2084459d4b8180aa46a41d64ac7958e517c5c04a5184262942986c69706154c2e35d860ca5db1aec30a49fd988227f2971d14916ad494e3249252a5bb09cc957514f9b7a01548a752cf802608ca035d14900d54ad60d48424a53f039c156529b81b231b294cc6a32a65453e35e914e95372a6c08c8a74a527038c0cb528f877e49d635d8ae09993037c66448558dba0cd23a4c4d309ae4e62365c74910aa0efc30a45c78d96171a7bbcf3b1d620c547bb5111836606bca0c4c0da2224fb4787872f181949be1a28f172a1530366068cc0a4d31664333863aa4cb14647f151f38d7a47ca92ac39109fa102a929c21518e9493e137834ca48f0efc2f35243842631d2919c6671e312f3e5e78032980f11746035231880e3bca90ec6d70ab61c9290dc45d08aa487a909c1b70691484636a86670bd13c2e7858251049a3c42785cf0b04ae3cb27dfc0d704ba3efa8f5c56303a5474e06b82b122ad468625d938aa23307dc91850efa046095c81446858d82192434250ed8a624f6a854d2e31ee137ee326827306960d1c3568109114a18fa5f4d0a917d237ea7fbc28101a23fda862c52b096942fe03e82cd185142a60b98dfaa11b0afc11b50758b7e0afc8764ef9888e3be2834c03d06fe4f447afc0cd00d13b160cf80dd0ee9094e33a867908ba1c92127c24f1e363d7c1258f3a849f094c12c824f1e51094e78682531e091a0e37b850f0d05228e45193589c031adc28c88649bf738040b68dfa97d305c47624ae1965241a45964acd96462b8410a8acc969b083c1088be8965341d45948b2096672ccc5d4820f16992cce109821116652ca62fa8b28a0eb17f43018ce0a0d333ac2fc8cf0a0c318146755057a6920322811c03b2045412601d8066a08f09446355041848e090c192900ca07b00dc041503792b60492743c1fd24613a1674383d11d09129e0ce814d094d40c62758168a05343bc16e5025856a4182811c25700c9406e1c0843f0765405e01b806699930adc8248cc88f7337846ed87b91bbd0cce6f28dd51bba0ccc6ef4fe5887a0a0488c4fc580ea0ac413e904a9f7f0ac41714fab83fe0b2c1204fa1a4720ecc7cfc00d002608927c9c2c9224a16027c2c449087a15927b6c40724653d9616782469ec31464a574e898a3a3a2263acf610d1231d27b0d4cf0dc53d1e28c93ac99371ae464d4f15886e11a276bc517268d3b5635a930d0d121a1c7f24ed38c96496a745c05516913a0e35a931a945324c45144e618b8a16f47c34e4784ea09ac00a4e2b8bb247623e8c0df05be11a441187d09c5300e4079816d01aa055c5e280669c4306ac2124e0380fa0b2c0644b57887e0e041d8499581e6066c0ab497b820a22924b5c1ab027d24a631a9114923f1474715491981ae01a2465c59919ad22a60b1943a904b14549d646bfa02a05da2e1c3f50c7112fe08d933281f703ec07884a0894f03540e790a900cd08be1e68fa0826704cc01184d712c108b628a94a682671b5c36d86df0da21afc25f8133132a24dc4a582f9130e269c4b793e3017a02bc02e805b00b2008400b88cf0256046411689811e5623840f1933303861f4c7148e471c763ec42e2831525d908b608c86f50a62559423e8e611d06170c4124133897e1b5c36d86df0d7e1aa44c388cb1232247c49c8929204221ec44188270f0e212409985151e56248c2988b568267008400b812b116a261c48f8515115202f4057805b03c64de446984a1094e40ec0e1847f0a6a15b40a88e3b007a0364117822d0265232e4c386df119624fc28a9469116d232e35f902110f61f547018e2112f621ec413896b2aca232a710c4bf1e55380e9bc933299ef1b5c02e8059091e15442694ce780ba016c02c86dd17561ab419a4cdb99ae09cca544cd78c9a494a515c5e31455334621c8f9e99930adc7c94cc7834a3e12231c14908c533063978376925b026c49645b58c8a16d232cc5210cb132f632292ce953f1cd47694a91953e2a4265dc64526d914ee068853a9973192c7b64cb3819e3d8248ac521122932a635c93ee993f0fb4701405f8d72017a645c2c320ad31be0cf921c885b03948f5442b885a1c3c2154c6d87ae00f40334c6b8f621d640328005046531660a68f9f07a23fac44380110006484a625c0731d150a1e62582858df60a1414394e4989721943a187f5202653741b44c498d6a51f2621c6b52615310617482e7019130d636a86730e451c9e9088726985303a485a4c1f8e460b340aa834b021205a260cd0c50dc5305608a933a981b0dd4603c2c925d530060e385170acd2ffe298886c97f74abc148837897e7023c9374bf196be0bba5f2c07900fe10c25edc07b00fe14225e9c44109de417a5e7ca3b15c92f163c58754976317843584baf88fa12925d5c6dd0bd92e9605992549737065c0c980ff25a51d2e1a8874a9733)) (q (ReplayFast.packedGroup 6 0x37bc38a8449035e375c03981990186455c3ba87ed0fe2198c2dc8247260e0c4c6638ddea3670fc4887511f9fa23782824c3131f56377c15e8075018609040fb8ddb048e01b47fc8df1088e17646f44fb780da37c406a8de50332031405880c319fe3edc1898ecd04823eac1238de31bb6080c1008ddf0bb2175c2e982570d6237a46f98de1088e52dc3ab9049078e0f446f691db06da0bbc7de84789f6f01b46f880d51bca030c67f81bb1bb6095c6f091011be60b0c7db8de90bb2090c9838ddf099e01d46f784492109440606280b10186174c8e28679260e46ca7dbc1990586111c7b3908500ea1dde0068ddf077216e498341bb80da37c406a80c303ee4e5c97d8de90b72174c6f98447242a4b046f3406d81aa37940cc80c3037637cc3bb806d04b6376c76693012a560c4c2dc8de907a6447c6f781b71bae4b0c88093050f063fac6f3880f0eb2019c0038877076637b421f92c480db1ddc0dd8df301aa37940cc80c5018633fc03683132086376c01d8f6504823eac03285b90bc2178c0f68ddf0ea61d5c8068de9057652dc857922d088a37ac6f792550c2e09a2036c0d5033201b46ed803b29960192036c1bb1be603546f2952b1bd20f4c88f806d1bde1d4c0db87792202375a3bbc1bb1be603546f281990186378412e8b1f06261ddc8474b1f84ba37941b182b501aa3b346ed803b21de09ec13e8ddf03fe3edc7d382791bd216e431a922d1bd506ee06a8de50332030ca8e81bb1bae06dc6f78715163e378412e9169112e0c4c3e68ecd0eae54be8118dda963f03540dd8dd7036e37bc224951d1bca066406180bd016e33fca97825b1bb6378c0fb8ecd223e4c041898325063e37a42ef86b102164afc6f390eb260a2c7c3a9552f9bde1124a9783132086376c7fc95379f5601d46ef552f9bca37bc06a8199211e1fbc645516981aa0d8c12e916906b954ae06185e325f5447e06a81990162030c1e984451d7a0ad415d8de11bbe2b9614882ee837754740cc8073037637a42dd844707a61d043b7825b03ee376a0ddc1bd0262054c0dd8cff099e03e4a8e80c30ede10f42218ded1bd6447c1c58199018602f4a928cff1d9a0c4c9828de700aa3f345a48a3b0bbe2b923b7c0f900e60664061876eaa3b0b0c6f2511f9bb600ec12d911f2a370c4c120551981b2444aa8bd5251bca544615a82c31bc237cc07584512265543e2dc911aaa1b11546f7550990163fac09e5507900e1ffc1d05503858e4c0412394b51bb553d6a43825b1bb6378c1919042a9db10dc1bf83faa9d3002409b54e7878e0f641e283831bcd53966f9843d01be16e415784c51baa06a4a708ddd0596377c97e88410cc61c54a0154e183520c54881909d20fe1ebc0078238a20700240059102a9bb37cc059843d088e11242218ded1bd237bc6f594dd0b324b1aa6ec3bf1ff614fc7eb4ac1854a09f412b8ac0a9ab3fd43f78313244553460cf8de4a99f0ac413e82de89a303ac6f68439087613446f45053a0a601a2a65d05521c9531e67f8439087637a42678deea98b0534a61c1471ba943fe21d90fea97f003c11954bb833e0ad442554b780ea0aec84e54b5849a378c1918ddca57f449c95f54b380b633fc81180651bb600d40fb803d0066449c6f354ab8352529e6f183231ba9528e6f0825701be0adc98382df294309f46ef549da5b60f4412b803b290d52660ff81f70c9e0aaaa4bccff04060804a1a5495a196522e1b58de2a90f0364034548381be11b2433d4711bba07dc06f8867212e2104223947d0b724c1c6ef92fd1bca06a46ea824529030c8c6f1547d87a251ee22383b6a8e73b346ed51df80ea477aa38c0df05820944a37c3d11df151b62068de6a8cb14047fd545f888e1124a2dcde9280712f46f751ef8b7a47bca0154519bbe424c8378753289f10349108de6a8873754268c4d11bdd47be000800b23dd510603b84370ed550ee21c943b102650fe40d8bbca8770adc21c865f0c2e50ec1bd8fe10a02375c0d28de4a87b095c6ed543ba8760eca1e7c5bb079e10e41db943ba12e207c5de5437a12e0eda2e7c5cf1bb245f40828dd7034e4cfe2608dee8b9f066c5a58dd68b93173c2e443e387c63842959c08f032d17eea9c92b30bf51d26243874897d32fa499f5435898612e435844cf8992133c80650a79f5a30ba59bc0d5214d28764e48a1c93af10cc02b852d025126ae4d589d714b2046452a49d7822a045c59b49ab93ae26ac08d89d082bb14840ae542f8a5a10a2a13c37d256d50668438462a8131aec1a18d06a8070b0412a876aa7f71aec1a18d1c9353270c4e3811b13514fd6983930105554fc61a19284a7df0e141d652cb857a4b2a9f1d05d1ece4ede00883b0a6d32bc478d824d1e752bc612a825b1e0927269b4945b14ed27164e489c49487145428b8a44939327240e581c31485272657881c1149127164e489c5038e26a2785c55d16c2032272cd3b71cb209447314f039e063c2a569cad3157e2bca9edc01d00620eb29ecc4872805499608d9264a3cb01e403d91e4a7a3045469253cd8a4e46129e3c6b329cd228e4518f3e96c302ec05b807f00f62d8272cc25504ba39629d8c64d236d4e9e3278fc88cf719ec31e539f9dce0534754538d829639a214ec5f307a60a72781c25504ba096c78153858ec64db684b8b56a6a701f48dc53418176) (q (ReplayFast.packedGroup 6 0x378c33b8de11e9637ca41fc5b9037237a40308ddd033203147e8883f078a4a841c18deb1bce01dc01e911304aa378c8d18df09fa30184449cead1bb920fe2dc81b91bd201846ee819907d20f846f88de704aa3f4401e8df3222601d403b8ddf1d2a37aa0dcc0611bba224c6ea8de5057e06640da8dd700e608dc6f681b11bb203740dc8def07a210e48ab883f213a425c2b180c5018641d429e5091879246d283ac3b71ed21c4c2dc867d1be5224e11b8ded112637647d0c0dd08723162635c81f08cd224e11b8ded087201846ee81af1bae379406c88928edf11143b78de8846f08dc6f24a2b9fd6221a3b7c449088237cc8488dea846f08dc6f880611bba066406280b101860afc5158dd5036a06e40d88dd71bde376403980d51f421dbc6f09075212a1e7c635509583324bcc4258deb089211146f98de907ce42461c58e10a0eb0d848ed476f9f4228ac6ea81b11bb2035411b8df100c237740cc80c5016209441b1876f18d707542af94f28edf3e845158dd50362376406a81b51bae01cc0dc8def00c2377415f81990f3e1e944258c6b088a16e43b78de89f4328ac6ea81b11bb203540da8dd700e606e46f780611bba0afc11b8df1033233fc33b8df3098a37a4222884b0f923e846f08251112d3e861f880c5016211e48e2864f045128ae11b8df1018a02c4515814d07e238e68878dd8945701846ee8315033204f40308ddd062a0afc0cc80c501861e047f587ef20a228ac12682511bb637846f191fb23b63f4c14883611bb2377c1ae80d500ea07cc7468713212216e42c08df2945701846ee83150332030c9f28e39209a035c6ed8ddf1bc20a448fd423780c2377411b8a2b01aa37640d88dd51bca3e848798de89f430c5412a85bf07a641d40099094945708dc0308ddd04aa06645158de90b7e0f4c7d08ead857e3792515c0611bba09545158def046e06647568deb00ee379497787af2216447e2628dd4a2170afc18a8231001e41fa880d2ef1bc93ab61f28eac9fa3095416091ee9d5b0e2c0308ddd04aa28ac2f980c525423fbc2dc840d1bce00f41ec80690ea641bc8498ddf1d5a3fec0b292f49d5b166431a85e8846f01846ee8255014628ac6f784411bd608dc1ec946c846f517c6f980a3145637bc2228de9046e1d4c2208deb00d200f4a364a2b80c237740cc81b9036637545158de4846f41bc3c480a900c2377475685b9212608cc11b8ddf001e3f446ea9071862a3792824c8871bb13f460cc80c5036a06e46eb8def088237ac1c586352386102a756c0a300c237740cc8de50ede37bc0dc81b31baa28ae7568dd88edf11046f5834f87ca4a82123c3db1455050615b82e280db035c811406180da030c67f80610cee37cc6f18323048e17848d04061828201b40d88dd901aa379403080b1018601943a9875b215e1f3c1a782411f5607b40fb8ddf1bb63a5c7aa910b1bc10d3ea40806c828301b406180bd016e33fc01d803d1bb6379c0fb824304821b741938141257d06eea4b85d9048501b60dd8df31baa19dc036834e8377375406181bb04824b3c189814d1bb2378c0d781b3258637bc6f2876f12d506ee0dd806d1ba9322e1ed80d9145710ec889476f8ef61e0c84f880f0ede07b40fb81ff1bb6377c7aa827b04fa4be46f0476f848628ac2dc85d31bd237c422283d3076d0d3e6ec8de5036637bc0d78dd7018606ec12092cf062637cc838844905861e043b787ef01ae322a0ddcdd9035e08040ff834e80db018406a814d037637cc96781f703fe376c6ef803b00ca1d6c3e78de500da3a5c88041bb829a517c7e8803b0376376a7e8c14d00c2412406a81991fa2019400493029fa319dc030819901aa5474839406180c23f446ea80c30cee37cc6f1911f06463b327e8c0c31fa20c4c0308677029a018c6f98dd9223e06bc0d981f725f64b0c6f78a2b0b7237a44b58445198d3f46061824103ee018433b911f1be53ede2238df280c30664061806125f6090c98382471bb6447c6ef831304ae52d46f98075057a37846ea930523b63edc6f68dd9298e03640d792c3210101867e88df1033216e42e985d91be637a422380611baa06d40dc81b11bca375c6f78dd905861c5403980d50ee501867e88df10ba637cc2ec8de9088e018405880c3048207dc6ed82571bc20bcc982cde304ae37841b58fb71bb101866f48df30b720664189813d0f06203c1db83b900c20034008951d21013f4605880c304b609746ed8de31bc23b341918dd500da3f446ec52cf8186090c2e98df1145637a412083130b7206641e992cf1bde1114a408dd52a120eda967c1b9036637540368dd8a23f376c12d8257220337c48808de0998f1e0c40783b68cef19dc6638dd88cef19dc6f880c319fe05346ea8de3223e377419182470482175c25d900ca23f517c0a68dd5098a37a406a81991bca0b0c0da8dd700e642743d79097223e3da41dc8063259d447e2e29254998f517c06181b1035e37546eb8de5198e378c6ee889301ae03646f093f71bd919de6f1945f0be61944061911f1bba331c6ea83230482091c10184c50ced447e2de82550582066488f8dd50362376406a91ef07a649562628de8a23f0b040cc814d1bb206bc0d98dd71bde37940398315046e420c3d880d70fda322e6458de0998f05346ec8de30162030c66380d7223d331e6f282c30366) (ReplayFast.packedGroup 6 0x5860838dd5260a03bc0b0843508b2114c2268def1bd637b40d5807701b241fa0b0c1611bc20d7c6f6802f0666124c1e281071baa03bc25e8def035604fc7f58657029a376496d910e8caf035c2dc81071baa4c1467f90471bba17942f181091be6375c2248c4a82c30d7c6f6802f06660f14010802700c20584075888920ea4504a6e435fa80603640178333078a16e424981071baa4c140778cff035610ec83f80732206375c6ee81090bc90cce1998feb0eb2195c6ee835f1bc20f841f494e88ccb38ac6f8435f805a01840b082c706bd195e1998feb0eb21e0482883c7260a0f9c32b8de10146058232bc3c7260a001412a83f787d237c2002c00500d10f9e128909b000b00141184333820e375419981ab28050cce0838dd501de04fa0b0c1071baa4c14077802f02c20b1c1628ddd1bca377c0d4807520fa427406c8ded07ca0f142dc938304cf1dfc7464161820e375498280ef005e0084013806119fe032444480cb01ce37b46ec814d033a04dc8408feb00e600043ac8dd700ce042408583c707b617546f8415980ea041c6ea930501de009c0168061035205646f081611bba0b1c133913301ce37640a6833321020d7e8f78df30bc6090a199c2c7005a546a133c1591bc205846ee82c7020e37540d48075260a00b421a845908a6116c8ab8ff51bde37ac6f987ed108218848868715062619942dc824882c3041c6ea81a900ea4c1418a8161086a116422d91571bde37cc3f6910c82c3041c6ea831503e605646f081a900ea4c140778021004e018483e87bd0fd64274134835f0c2e1c4c32b8df30592032433f80e70ba237646f8814d04aa1eca0acc1071baa06a403a930501de05646eb83331bd6099c6ee831520fa1fac84e835906be488c21b844106c21c4c6ec8ded1bde3c740b08fca84cf05646eb810b0212041c6ea81a9005a33fc2f28267018e10d422c845b04924bf46f78df306261fbc886426799fe05646eb8109021617941998deb00ea00bc01683c5230e0f1c22182671be60c4c7a1433382b2375c085810900ea00bc0168cff08a60ccc6ee85e5078a461c1e38fff04cf041c6ea81a9260a03bc9c1877b0f023fac84f87ef0eb20d641af83e704d2099c00282d900d10f9e38986170cae4a246f94333820e37540d4930501de07cc18a907d0f7a1fac131835905b241343d88feb270505660838dd50352098407783e702b213ac3c88ddd07ee37ac7fd861704a20cca1fbc0ef020e37540d483e702b24c1403a84eb0f22377418a81f320fe43a41fb90b88f2301d498281071baa06a413081530f22455c7f592fd108200b47aa8df3230e16e42ef92c91bd6188432f5187820e37540d49049a60a03bc016907f1fff0c4c1224f55859e178c7aa4791820e00b43c88f43060a4b923c8cdf30892110c6f78deb25921ab47ff43e7820e37540d4826100ea4c14017878d0f1e1d5c8439157086a1e446ee9049059e37cc21e8ded230e0f147e683e729d3379c9108df0a30f0b3ca6e5049886a041c6ea80ef0042009c016806101923d542f18df3087a4b6c8244f5584920c4c87447918f221fbc3df878d0f5e07cc18a8f5504620b648c354cb8a3e1412a63c021004e018406580d9019211446f64107820a041c1a445e58bbe179435854b5805a090a982d3052a3a37ca9fbc13f1fda2d5a9dbc88f1ba94c1601382af0042224c017801b005a33fca8f849304862ec62ee8bb0a5f3208ca4150ff834243fa967c60d15c237c28f7c43d088e110c6f68de91bd601fc444516985920324179845d26cd0d763898dd9033a0c4c06580ad1bc20b3c030814d01da3794a88836322d20d746f887eb0ba61d5c97d952ea34306a40a691a12996470e06c8cff00ce0f441ed8de91be237dca1a51a1835203640008007000600ec09b8ddb0f06421c980880f0b7221dc6f485e31be6442e21e82c3213943ce6ef80750ea6212c85acde3064337940d48dd50b9e0c841a3509b84a2246284ad4951bb141d616490b4901320247e8c1ad1bc920261e880d9088e0af403a915710961dd47f58753101e3f4440485c51bba4c047608ddb062600ec03495031baa4edc4b5480980ea0af422380d910113f4606c8775101e543a7b3c5b9076d3d2e1e4909a9d4b0b1c177827b08aa1eec6f59121100e427c7528ddf057a18841334ea588aa37ac890880f0eba0f4406c82911f56376c01d80691bca52d41618dd503523dd2132c2bd04c91eee2dc87bb1bba0b1c76082f30c1a0cdc6f147bb8b7210e406c80610b8a37cc22e82c90cf2160430b87131bca19dc8a080c91bbe01ec0f987bb1bad19de15f80591baa06a418a8de31e964dec6ec8361029a0d743f587ed210e53a48ab42379ece0ec20dcd0511d19018633b83c7046e37b406c81b91bd201846ee80c507ae0f6c6f38df123b212f42dc85d1098a37bc6f98dd50ede0b0441fd4e11bc919de11b8ded0cee10ec6f781b90ed712f46f446779fa2376411b8ded01b201846ee867700e600040048dd7036a37546f2814d1d4a481233bc2371bda036441f80611bba066433b8df104aa3ab43b54677837237a433b8df30ba2378c1f490fa8cef08dc6f680d9037237a40308ddd033219dc160909d0eae019c001905d223d3f4611b8ded01b220fc0308ddd033206c40d78dd51bae4b0c6f28073057e0c543b5908104a2)))) (q (q (ReplayFast.packedGroup 6 0x521a58fd525163e377438f82c72602376c1ae831d04ce37a2625d00d04850c761e9803b086a0c7258fc3271be6018416088892282377c1ae909320de1d4c58f8de9088e178258fd4e700d200f46f3838307c20f12444c2c12a4a0184063843506ba17846f4888908b2114c6f68def1bd60f6c7e894408bc30f4c7474327aa4a018405f82c91bda032406c843508b6115c22e8de91bd637bc8908077212e0c9c199922d0076376c98091011bb90cce12a825b1bba4c046ed432780c2549405f8ded08ae37ac22d8de92242203c3ae909700ee11746f7843507b6036416491011bba178419394f500ce37546f18fd306650c9e0838cff000600f401d8de71bb6410c0fb92bf06260c9c9db43d580660e0c1c58de71bd60f5478a4ae59bc2376c56ec2c515c925ae15b909c911f0bbc13d8264908354346f5457188720f248ca40059bd2377415980d9086a51c46f9845708ba37ac6f7807707020f44836810700c206ac6ea8b57101a203c828875d0ae2001241fc1a11bb11fbe6f984571bd611746f783d1070201dc06c843503fe377c1588fd120d909666f080d708b6114c6f98deb048607dc0ff8ddb1bbe096496c476f81b20b2c1678de51bbe37cc0d4807522151c7e030879122650ca66f183291bc20aec03a881101aa0c4c191871f1baa37b484280eb00c210d4a92913286530aec13080751022534406a831300b6041c168832904ba095c6f88ddb29aa07dc21a87ef1082019c3b78de700aa20fa420c43500b6041c01a803d1bce20fe5a48e2b1bd610fc6f447ef8ea61f9c911476f878e0f343b7945a865337846f291b91022534418980d7020e0c0491187eb0fde1d5c84794b306523752408c14d294d1e4676080e71bb203ac6f687819bc61c7e1898323063e37548d08de48ae30c4c0a344cf80760adc06b8ef900d237743a9805b215e018415b92b91df2377c7018ddc8977051c25d84c715b9103e6f88de307e2468a1f1c0e908a246ca1afc38307c50d7606a8dd901ae378406c8ded00c2378c1a9c36b2149099ea4b8242837320145ab416187a64ada0a0c06100b6380c6ef875b0f9e1d4c4099525019244cc1678de11be6379406b825d088648dc0a08353259504fe0d092f28213549402e806127a502fe0759074814737640a68109027e37846f2805d1bd210fc6f580a30152016c6ee8de3017e02bc67f83151e0e376c177829f081e5032084d52500c204241649152827f016c09f41099bb237840ac843500c203240848ddd03720d742b883131bb20564053843500c215740b084eb2586375c6fa90e4837337941b18159029a028c0548b1f1d9a37c46ed85d321de3e9ca50416199fe297c6f5843f1bd2178c267824282b30b3c09fcddd021338bc6f2410799fe00bc0ac8de90f22375c084810b020e10d42238445087e10e46f98def1bd637b4280840b0c621ac438f857114bd041e3c88dd7020e375498280ef0042009c03081611bde04fc0dc8df31896117406482671bda4b6c8ae8dd91bc205342b9426782b237a41e881b91be605846f7835f020e3754982813f04ce312c89c8777835237921afc1b91be61ddc6ee81611bde0084013835f1bb2301c1288de086bf04fc0b08def04ce05646f4810718b237520dcc13f02c237bc0838dd50eee3774133930502b206e46f4413f8eee37740ac8de9020e3754982813f102237cc0dcc5c5107d04fe06387771bba05646f481071baa03bc04f80d901ae37b46f0835f05920b1409f8df31bbe1e042e281b890231ddc6ee81071baa4c1407782cd1bca377c0d4831522951dde42085b9020e37543bb82c71bc2035c98282cb1bbe01d46f281a9213a425c3c88dd7021604240ac8de919fe0edc36d83d3102121063bb82c71bc2035c0838dd51bca06a41658ddf00ea41223bbc77702b237a40838dd501de00b41e894b50b720edc4058feb04820c4c9c18de490231ac42e68df08eef05846f78267020e375401080271bda45446ec819d029a05646f481071baa4c14077905d1d7a01dc1e6946d1bd5099e010802700c2032c06c80c9089e37b20b0c2671bba00b4408877701ae378416381610b72090a3bbcde50eee05646f480ef020e3754408896b0f06203c84382671bba06ac3c88dd702124c14016907f296e00346ef83b9059616e494282488eef05646f480ef020e3754408896b0f06203c84382671bba06ac982884120fe52dc3bb48418f22375c0858cff01ae378416390410b720582408c2671bba0c4c08381590a5e1e446eb810b005a20441224267820e3754838888f1bc205646f488411be6171413381071baa06ac98280ef02c2440c83f4267820e375407782c51bbe379418a826712d521064478de1020e37540d5930501de0b24a63884118971e446eb802f18953d0e2e282510f65223e06b81071baa06ac0ac8de90f22375c982802f04a21ecc2e28df3111e312e03a80771bbe37ac22b863502ce102a447c1071baa4c140d580ef108341c483f47b3a4723e7c1dc4791804e00840838153005e006ca8f92e48eff44846f5416182b237a40838dd501de00840138061019603640648ded089e112c6f7888f1bd505660838dd502c205648388ddc82b30584189802d21863eac6f08ddf01ae05646f2467f8bc6195ea2f8df286bf041c6ea802700c203ac6f29133062a3772199c14d1bb1) (q (ReplayFast.packedGroup 6 0x133c1b191731bb10b9612b8ddb04cf07dc96041bb9bce0f340dd81b90596377c01282d104ce3adc5608dda84cf06e41658ddf1bca0ca46ec8de30de216142a4423ba956444a0ddc1b9059e37cc22382cb1bbe01d46f282af004a035c2dc85cd0476099c6f5840d1bce00f41be83cd037648aa133cdf31bbe01d416883f50c420e0432081bb15f20f346f392c11bb60a9412cc27d159106ee2dc844701ae041c0308cff04ae376c6f192c11bce0f341d99097097642740d48dd48373016c03081b91bda42246f58259037637a212cc1b91bda016c030844d04cd06ee0dc8ded00b601840dd8def089e099a124c2b7215a42920ddc1b91bda016c207802500c2549406484511be616ec15b8fd1207d06e602d802505a201840dc8df12a4a09741ed80c9037609646f483cf1be61fbc22e8457049237bc6f583131fa2529c9fb8b570006203c3ae8326837737c41ed802504ba06ec6f483bd15f506ee2dc843507b6009412e80d700c20f3c6f9845d08ae19a46f78deb2242203484b87cf103e520c44d855f1bb207a41b08fbf05ca377c13d8e08837300940308cff037637a421c81b90b72174c2eb85cd1be60adc112821f04ae376c6f188671d9a0c8c331865f1bca0c7c6ea86170e2a1ac40d48def1eea37ac22a84fd0ea1087e06b8327006a001c01d88771bb620340fb87cf21ee087a112c753100a51f20dcc1bb1bd20094168806125f6376c01d8257064e1d6c3e794a304861fbc9bb40259bc206e46f88025044a377416381ba844b0d4c6f68de1004a01740308321044a10f421b8df31bd60b2403f80c884cf549406442259bc2099c1128ddf05720d4c6f680d907ee01d484e87af1d1a0c4c08380610e83379439cc315298519de310826887ef089485a4321844a377c0f982b906a637b406c8de1004a031c21a845908a6116c6f78deb1be63f4403a8ff50f7e223a112c225049a2b92112c3531bda03646f0802500ba099c030832122820fdc21a845908a6116c6ed8def1bd637cc0f7807705823f4411243219bc60d4c6f680d91bc2009402e8267037237c40308ddf00ea0ae484987af20a20c8433b80c9086a11647fa8fd11bdd19de6ef807f11fe19dc6f543219bbe01d406c82c91be63794190910a8cef172c2e886411be6188448043f795ba37821a9c3531bc10d76327923e804b06e420780251bd2099c0308ded06ba37ac1fb8ddf00fa45048998ddd00b237543bb8ead1ee90fde6f482671bda0d746f59121101a414433b8ddd05723a341fb8f750b9f0c4c2e78dd48cef0984012806100b60b1c957905686bb37a46f6843907a20364012826706ba19dc6ef8de31bca0c84a1b94b68cef01849bd914086bb0094030807f226637746f4843901b2099c1ae8df30592032402c8dd507ee377c49487130cee37921fbc43901b209846f18de506420c54a5b87af1d190d7621c83d101b2099c083806105821ce41268ddb1bc60dac6ec8de5033e2b746ef90f3296e425c3d783b31ea2001c18994c500cd00966f480c7004a0bcc896843504ce06e41ae8ddd2916376406a840f1bda1d046f9845d08ae0fdc6f78deb212e01dc880474185821ce41268ddb1bc60a446ef832110123dd4420473981b251ba1fbc40f08ae1dfc6f6435da25a1c3c0dc8267086a031c6f893f50ba637cc1ae8ded0e3e0fdc84a471f9f56410c15543f781aa204490a841b1bcd0d760dc80c71be23a946f788091bbe3eaca4a829f8f023762012c0c7004a0bbc063835d052a0a7c6ef8ddb049a37746f18fd31bb23794194949921850d7606382f319fe0fda012c2671bd233fc1a98ded004a47143be84571bd64484407875d064e00ec6ed829f07ed009621a8de904ce0d4c6f680d907a21ce49eb80c719fe37cc0128ddd06ba37ac22a8def1012377c9c982f307ef502c6f1435d886a37a413383531bda0f4406c93d70e7237cc0128ddd037237c41fa8ea508bd0d4e0dc840e864f0f44a43431da98a3762133c2671bba16e40dc8df1063a47146f985c51bd2183c0dc83f6863b06e46f8831d064e0fa46f44327863a0f1c0dc82671bba103c6f680d904f616e46f885c508721eec6f992cf064e377c74a82911bd6376c126803b06674b8c03443279bde036403a82b903e637949f681ad0cea3fd430b9146863b06e42dc860f1be1099e2dc81b91be2099c6f683f10c1d099e2dc81b91be24c1c6ef8061063a37cc1338de910121eec6f7431d858e4ddc05d8ec100b647148b493f50c9a19d20dcd525063a16e419983271bba1c7c980835d1bb600ec1338de90b760f4c6f9806908ae1d4c0dc8dea84cf0b1c1334327863a549403085bd0b7e37cc6f482c923210c7618e805b1bba095419388fc846b08d401d9052864f0c7402d8ddd04aa01746f4805906ba37542f9810700c2379467382bf035217849f28439298a378c6f683531bb10c76a92810700c233fc18e825504b637746ed8de322660b1c82181f7064a10d418f835d257e379c1938de9242a20447e98dd8864f114c226842a863b0c9c6f985f300c22c7c18e8ddd0bd622248a08ddf06ba01d48498de50f5e12f4a2f92ef1bdd0c7658f83272a4a17cc0309133086a0f0c6f4904f063a37b4225844f2a2e37ac6f7807707a63f441ae8740863b0f4ca92810719fe036418e8ddb208607dc36e92bf1bce15c401e880f0eba) (ReplayFast.packedGroup 6 0x1d40048ddf026e38cc7f58de70eb231b20a0c013044e3d32012c4df0685004e00280cb020e018400980eb01ce37b46ec8025100a06ec0a094c5102237742628de51bd2067c15f83d11d6905060a081591bb906ee00284d1002506e62b1853c82835204009800502b237743c886db0281056692a8025100a001400980e71bb203ac6f680cb07a210e47b48b57076e37cc6f585b91d2a377c15c8ebd03424cfa0a0c025100a001400980eb1bda02cc67f87910b724e2c2668de909a2446a012c81b000a004c0738dd901d637b406584c5098237a46f783d10872439a009d2551bc205646ee82b304a205043a9880520de00940dc821f0466004c1da41b982821d4c40280251bc205646ee82b3000a094483781071bda03b421c83b1002608c4189917c804b05043a98de102b2377415983d11bda087c26080251bdd05060838061028e37840ac8ddd06264cfc1598251000a11140a081a11bb24b6c1e8832707ce001c8f887b48283001406587b3043e37b41e8814082b3041c0309481028d050689c8001064d00962228805000a032c1db83b907a2003496d883f109500160dd81b91bda056401281411bba0acc12880d7020e01840028de7007a0f5c11291130ea6002c837823106261d02002c1f31bbe01f40dc8ded02b200146f4805d004a05046ee82b301ae01841c1823b213a01dc6f58453019237941668df329ca00146f480771bd6114c0a08ddd23b2264c2de8df0847707cc6ef807d037237b40028de900ba0094030823b048e0f140648de5059a5392123cde5004a05046ee82b301ae05640028de908a637ac03b87751086094422c8def25e61f2422d8df305c60d8438a88970a7a37642af939483e706e46f68159000a37a401281411bba0acc12880d700ea07cc8ef92fd213a16e43df8757044a379c1c1823b25424e646f586771be508ee01281411bba09440dc8ded0eae08946f3800507c237a2112c03d07ae521a0dcc159000a37a402e802502823774159825101ae018422681b9081e549406482cd1bbe01d40dd909d23be1d5c2dc92211f9a379a0ddc005037637a20dcc0051bd206ec0dc8deb00ee08ec1128de4847700940a08ddd0566035c0dc8deb00ee05646f992370f9200146f4825100c216e47e68de7007a13148398dd5029a09246ec422582b200940a08ddd0566094406b810700c2420c1898738837737940d481ad288506e60028de9069e16e40a080051bd200946f281591bba0acc06b94e1223d05660dc8dd5086a00146f4805d004a0184a2f8df3037637bc21d84411bda37ac1f2908902b238e20ddc0050ed506e692a8005800a029c0dc4005800a37b401280d7028237741598251043e178420741b983720164112843f037637aa112c0051bda00940a08ddd0566094406b87b3043f16fc20741bb800a37b4030908903760f34a3641bb800a37b401281411bba0acc12880d71df237cc20782cd0b7e377c84987b520de203c3a983b5000e426a0dcc0051bda00940a08ddd1baa06e42dc840f07a637941288315211a1ec48378feb0ea64e0c001909a837300940a08ddd0566035c0dc8df3088e3d0a0dcc0051bda00940a08ddd0566094420785bf207e37ac74a9450800b0ebc01281411bba0acc12880d700c251c400283d1087237cc0dc8ddf00fa0b3406480591baa1ddc4539138837337940a08ddd03e601d421c83d1004a0acc12880d7227210e41e88025028237741598251037208c43da906f0ea6426c00391f0837306a42e74141804a035c0dc82af059e0b2c6f98ddf1bca01d40a08ded087a08946f483d10376376c0fb8867043e16e4331865f0e2a18846f78deb258250ec7a58de6843f00940dc82cf1be605046f682251bd20f3c6f8821f21f6378a112c21f044a17643074225843e00940a08ded1be209741ed8afa843f06e41678df3004a05046f6843d0596377c03a8de5055e02e402d80d7078e06ec6ed81f704b2087c6f483e91be2500c08381ad048e212c01a881b07a9087e1e3843d01ae087c2dc8eb7047607dc01a8220843f089410f4259804a09746f883e91bd20b946f380251bc609746f880d703720b3c6f982cb1bbe0f1c0dd8ddb028237b421e837d04b23adc1918dd520d61dba12cc10700c233fc2dc85cd10ee12ec84b876f1ba905060dc80250282096412e83f11be1096615782cf1be60b2c6ef8de504b2031c06b8061054a09a43e4889705c637641b090a484d301d406b8061215e1ff4409884b297619840d681a51bb21c4c6f78dd70af215741348a5f09d6004c44a8dea854b0b3c32b425981ae0f1c03a81070c2e18846f5840d1bce00f403487530eb61f3c16f889705c609ec6f18dd906c245646ea81a9109611246f78579002a3c720ddc03b04ae01a43ad87cf299d05060dc82cb1bbe0b3c6f9802501ae06ec6f8825d0282376c3e594cf0c421f346f58757289d050601281bb1be2097402d810703ee05047458de707b22bea0a0c1f7004a09740dc82cb1bbe0b3c6f982af018e02e402d81071bd618840a092211bce01540198383071237a432083d315f106ee0dc82cb1bbe0b3c6f9802519fe06ec6f485d923d24a841c78deb0c82188412c8eb717323ae46f142599bbe0b446ed82a504ae09620ddc1bb258a06e41658ddf059e37cc31081bb1bca031c01280d705a20b941338ddb0f72))) (q (ReplayFast.packedGroup 6 0x20fe98b86e890734e9c00a44ff8d5e1a9c99084ff0691204e1678ecc90231b94371868f26e9182630486ce90133b0ca3b90ce841308f410447ef8a4a46123e6d39d06024ef23e5c64f23e51efe04d8b9b05590e2635b83888f77193c38847b98b1e171a3daccf10ca633d23d9c45108f11ec61258ff68f5b1eb40a3415d8aa605723d0c20f04222f9a3c9c63f0c721e46166867c8caf12cc32b478780a6478a3c0c0e703d11dfe28b94da8efb3b740a68e9a8eef14c481d476fa05a0c623b5c64b1f911d9636286e48cc3198499047518aa21d1e247927888d310e423447398d7221c438188530fba1ce23a0c649042a213c3ea8739a61a16c2345c6b92b4d19fe28a940e8cef145435c93aa8ccb06740e84663829e38a2330c72f06ee0dd460387228caf014c9f083ac8c83034c01b8e432241178628c91648baf1b543924333879a0cca2e7c44125a917361938439245d16560c9804b032115e63a1868f0b5d1526326925a8a7b03fc0b444fd81fe06bc0b440a3814613f43008b1c89fb165467544d18c964f521aec69d06b90f3e10983cf0621133ea1384470e8d133632682730555103e3228e8287ef4e749578105260e0cd21f3c3ab1a850f5634586870a3249b21e7d3370b650ef637481510f0e220a1dac64f05590e2628c8388875f382442a4389822e49b21a9c55b12f10d3e017801f02490ca61948117023229ca194ca99022a2f1a192c07f00b60b3ca10432180fe1154974431d956e04545fa42e588e607aa171ceaf029639c216fc73524f50ae635d86d30e66257ca26832f06ea37dc54942a5835e078a14fc4890d8212d41cb947e84d30be460a425981b63f0a124c64d04e618fa123ccb9074a08ee01985a104ee08e620391ca846700cc24683a5218908c6057953101d23a2c217421f8c96193c00a4201aa76324464c41ff8df21adc41c41bb8c9e27520acc6ad0d4a0cb20a0c43b035a212a09bc0db12d5001e21d80d309de055c3c9878f10321d941fc8007010904263848196820f03748eb40ed8a3e10ca051cc7718fe3212030c6750cfa115c31f400b80f2002a009c0d518b1003e071829325cd002e04b952080131004002c64b243d000e00188930012376400180a9000a02b40308de5056a54446f08ded0f02003a004c003000a039c6f082b51bc9000e0028009020e37a4005800302b24b6a005c1bb1bc209440058ddc800700240dd800501da028c6f58dd9020e37a40098dd5016607fc6ee80030ea61de48378109254216e4a5f88868147004c6ea84430882028a001cdd903fe37740098dd5029a06ec00280ed1bc2050400481071bd2032c03281370006379c7e685b91456411a0ffc141000a02cca3980131baa05340dd8de1000a032c811875b0f9e06ec6f088971bc9002e0dd8de10012002ca1e41bb8012001407581bb1bd907ce1f48e108283002418981411bba06ec0098dd5000a37b496d80eb1bb221fc6f041418626029c0098dd5000a032c0a08ddb037637b496d80eb1bb237840a693a3204506ee0838de902b310eca014141800a02cc0838de903ee19fc1214107802637540028439088e11146f692db014737cc0518dee801707dc00280b30486002c6f0825d1be24e5c2e98fb71bd1002e00280b300c203ac8f78ded1be610e42f18de88013004c6ea8005019602d46f281a90016378407580e71bda37640a680091bba0c549f282551e0e37c40ac8dda8013002c6f080091bca003e8218ddb007600140098dd501ce37640a680eb1bda06a406590c31f5608046ef94b70eae470a005c0090016095c12881bb1bb607dc6ee400b800a032c0098dd51bca06a4005909d0f5e421c0838ddd062a07cc0079382820f0024083803b1bb607dc00280b30481041e00480131baa37940d480050196002c4258753026e379c059810700c241cca628dd925b63b3410f8dda826f00f40a0400b801237940098dd5000a02cc057810700ea01dc000800b1bbe37ac09b8ddb03f23a2c6f381bb02821d4c83781f31d9a37720f9c315046106ee00280b304a209046ee4141800a032c0838061044a019496d831c826f00240098dd51bca095c09b8ddd062a23b209bd5370013004c6ea8de50352001406580af020e0c4c0a08ddd03e601d403b80091bbe37ac0ff82331bce3a2c6ed81bb1bda4b6c0758dd91bc2053409b41bb820e01d46ef81ff00ee37ac00280af1d16376c00480010626004c6ea846103763784076821f0ea61de49c1421f84ae001406580b500d2527410f4137826e4154811423383e600240008313002637540d48005019608cc6f080eb01ce37b46ec83d7029a4c0c033423383e601d46ef80090626004c6ea81a9000a08cc96d8dd9029a1e8409b4233800a032c1eb8233100a43f400280b3044a488412b8df1260e376c9cb823884670f5ca1f41f38626004c6ea81a9000a032c059884b213a1d4c84b8233037607cc6f08de7044a488412b8df11bb64e5c97d82399bd216e42b84233800a032c6f692db01d637646378de083e7004c6ea81a9000a032c4258753016a02bc056810719fe11840dd8de101da378c18f832503e6376c01d8257293a444c10fcde907b619920f9c1f7257d06ee00280e7053d05660ac884b213a42043a987af0006003c63680670472379c1e885b923b237a20acc00501d637b40098dd50196) (q (ReplayFast.packedGroup 6 0x396c8bc825507e239d202cc02309b6008400b812726f202bc05e81e30a5e261c02d805911c2233c49b81c3207638ec422824d27cd01669bc805d0a2a016202ec021002e049c46c88bb038615942f993b880b3499c02c93ad11a50166a0e903b1169008e26d832b00460164995894680b306f44c380c1017a0164297855d02c64e7449f894b12aa253202cc1bd130e3cac175893f129625344a086c10a6208b2011c05900460cac0de84db130e017446788bb11a21b14aaa822c80bb016419581bd09b6261c011805d0d8a3eb444188490ad608b42978f2b2aa6260c37389388ad722dc4b8405d92de23c44d34059933e136c19583c71f5a21e44418fb1109201743648713004606f44c380c1017a016c02c852f0aba08b4813856b1186058c456835506ae2d3c6f98349043e3d5c35191ec80bb136c4c3832b037a22fc7d6888310924a5c43d882700ba016479589650a2a24f423d84a10232248a45fc6c9119e22ec116852f0a623cac45f49558d8208b2175c05d00b6016436f82eb250d24f609984d291e3008c46785150e5e06f436b8cf713021c942978567108a209cab28936916f008c39786d719ee1c944b2852f25290cae01184db130e008400b832b02560cfc47588cf117622dc4788cc111a12476326863a91e33eb443d88330322054c44b8f09117d0cae26d81332769009635e85232309008e1958023004a2582477c4390761231e17c8de09173163c1e7484181360ed2412c09f00cd1bae396958a86571bac19588ef11750cae19586eb11690cae37588b91eaa255441284db0266261c24c805b00b2233c9bc88410a5e231c362832a918f1454810887b10f2220c41388331f62212447888d119ee22fc37c847d131e52bc1cb864309e1210628a86b700ba016442084d3116e11ec24786c505f23eb445f887b0df249c443288730b4a231a478c05b00b23cfc195c32b116d20967aa88b90dd6136c4678825130d1bae45c8021002e23bc09584db0dd523be26b88b89083017402d805910824a1a45ccf691172008400b812b12aa24747aa8963004613544788f9f11de24f27b4cf5512c625540de80231f3e3da449e4f9f80b601641954f69923a23be7d688850ff6501c1b4820b05a223ba7afc4b3133522e602c8e2d117123be02d88ee9eab137cac44f5189a21aac93c491783b6245a7a5c27706993d0e029957c98fb5494330422f98fa08bc7d24f1d8d5a1aa435785ed2b22413a783c70122a92b6635e895b095a2222009cf8f1f0e11147c38ef11f1a004c7584ac7958e2b62771d4d919e93b7e03d9206999310f4664460786024a122b0cedf0ac231ec3038b209dbf32148308b2c998f010c1e4837d2a0e15c211bccc7027900369f1800d046d37fe03880771bfd38fe2b18e3e8c431884a764ec385b22e7275cc43708ce43240434eb5891a12d25e7c37d1d5d2e665cc8bce9d5f111c84c4497892e125401942e58c9e0b92236c43d08d9331e2238cc69d5b476c0638dee9d5701341104ea5987a2a340e38c729d2312cc0944bc5932a2f140324e8f8c9a1684138863a9d071c544d24e6184e644c272fc6b90a32046c7374e4380fa3b8a71fc43701ba04fc89b4e398162031423c4e33a00e55ac93c4e2f8d7a46f2715cfad1f664f12714cbfd1c072b8c1088213168937de7c88e611e7537d619489bb023627b26f9c43d25bd019601c80d5029e0192035c3cd00d537c603a82b1213937be07584788f6b1ed467d406ba36a00f40354ded963a450c5ab4deba276145c93b4997885e265c2144de98136193c9f94de78db2150c740476f8ede0d9a6f2d1e70bdd378e3ea8a9c9bc31b149fc47ab8a76422c3d54ddf8d66397a4a7c36921ae1fd4346894e9bbb1c94424852f1801376e333921e9bb328ec01985a11ed52a7642281cb2ab2159a50eca87176a045450249c99392287454e81151795375e3228b3e9bab01548c74a9b819a4c8a0bbc51302ee1e643ca90132032428a50dc119137527be4f78a9b022e04545e449ef943626f408d89ee838b112415b81a1038a3f0a18ec31d146d33fe28b906699cf14545374389822a14641c486991fc5327e725825d1c7d2f66725814b1d212ac65588bea94e32f6453881c717653266380884907b615b2649c52f283532465188645146931fe26c861485770afc15d8f2698ef28b450281c713752a0e66e90f1156d26c64d88a8303962a22558cca328ba2ac2637c15324f921fe0cd887e90cf06b443348398ed620e21fbc30507ed198e0cd8662893f145424f4c6d8d7a4f6259bc19d166d316603a91d2977b10f45de42f58dea0bd260ac51924ad2c7e12892f0963b10fc82f4af981d61eca1aec52506b92b9621c9090959306c485249078a52241a2a0c51b0a812b062cc92109527033480b4a2b806e3d7a494c457125126560b6899493ab016c70148938a4a224a4c9c51d24b913f60bf84fc8ad31bd42b4496b83f2327a2c1c3c90b05240637c8c9291ff0e2c9b048fd8c8e4f2a476c6452b610bd635c82f4851b192414648a78abe53e244bc5112625155e2ab944a912b1484a1248938e6a4df2046c08d2491223e31c863f08b63b7a444c051206521fe067934a90ef09fc81e48678586438a429c5011fc1210e1668635249521063538eaa8ee706b438a87728acb400c81d44f18aca13c423083f5285d) (ReplayFast.packedGroup 6 0x2a22771c2d11d693b7e281870d0d613b5e1d48ed381324fca767c1150382390275ac2a71d560aa22efc6ab0bbe134a752c6c10a1e14c48024e758a3251a2673c51919cd0f5608b83d48c071b843018e4389b61582301c6e11cea180c2b08b1909ae2c1472192aa9d433cac5884e439c86273a745d36708ba3c6273ac6e10ac2136c66986e117ce39d42b04e8188ba27f273aca311c8619ce26b8ca08ce319cc33880c89c871454a344e3b8ca21c62711c6f50dee33a2198c0fd0661378e0dd8f4f00aa4fba602c56118092d962488b64980b300c25a8c0510f61f5463d8bb905f20c2c1098afa9bc332042c8915b15f5376604d852d0325349639a81dd06f1347e08d93f89a134a045f748a98a5a22a2602c6e3217a1b146024923924631ea65ec6690cd60322480c301242517569d98334871b0e342ea48ad8db24d9c78c926f255d1a0e28b86e482f305e427b44b5915a136425a8683115a1af463d89010a1a321454685170a2631cc634854311b24d9c5b18c0328662ee2480c9010d0632145468bb927a2283242cc2530e45213642688591979240625a872f120222b2632c48716c912d64568c7b096a1cac48084e30d061ad40608d091d4a319463949018c8638ba25acd0918f61a0c48081e51d4a12d4491892f118609cc051860b255e0cf477844b598e6145c6428561096934263418a8c99ef04341f3803299af1b54333872899a3056c4c146838d0622b435e872f23aa20e2470c55901911a0e45684d9115a1a0c63d8c3d141a2d8c49184d5002a31cc470850f18e231a2470c6b511c131c620393248fa31664a524683987a09ec45680c118f6321450686b51772135463981cb18e2300c9ce92af27d6054c130827318d224bc640850f24861a0c20793c7225222ac9a3844105861f42638d4070d8a082c63890d6998300dc06690c6993750a4999820b021e31e2641c39718fb4f7c64d46a7880e1a9a63cd2ad285a2102638c2d11081301e8b082a69203135445648eb836e154463848ad98c623ac45693ed2a4a301c5dc8337141a300c17c93270aa231a2456c90118c513fe27f88ac98e33c5c0b483092a1522be2a188ae98cb55fc76b4ad9887606b415a92de802f005c56c4c61802e3ad2620c0171c8530ee00b8ede892f005c24b4c29802e31f25ccc0171731303600b8dd89113005c444488f802e223a603c0171819198600b86608643005c1904b17802e2c5a5b2c01716c9002e00b800a9693005c8444b0f802e4afa545c0171d1502fe00b80be8467005c11949fd802e27f2544c017161d28ee00b931a9417005c78549b1802e4cf24d3c017217d267e00b9534930f005c82b4983802e31024c0c017185125c600b8c0692df005c5a44135802e04d24b2c0171475258e00b93d292c3005ca8f4955802e549a4a6c01729bd252e00b8e22928f005c8a04941802e4baa49fc017246924e600b9150926f005c8a940c9802e0322019c0170065123600b848c91d7318c61e89010d9a1cac35d8939126e23ac63d8a8d18e62ee408d8a0d018219dc4978a9d116a209c2f78c689273240439586bb107224de26e8901990a24e4aa491d51202144428a8c649203321463d91d5043e55246398c6908fa2ee44808923126e24ba49ec8cf19ad24e6546945d177124de04d82731dee4abc7d68c02925f191464049238c922d8a481c7bb0ed60e72478c5db09a523ae28c85151511238606095aa91b3193c7f948d38aa24d9a468c6d5264122fe327925a9177084c2c782f928924dc2454c09b125a06541fa94f0912b14b476946a78c96376a2bcc64f01360aaa25ac0c120cd091e00b8247075632e21c3c8a90cb108ee22e916c81831bd464380c10dee3202060c8bb0aa20e1c45d872b047603046318bb90dfa1a4c3488a8d02364ca21c3c8bb070e1bdc0608c612a922a2c5f7811b11a10e1e1c388bb0a863a043539278870f0304274423b9de622543178ee48183136445d84890a3a030425a823b070e013c45f84d52a9215440f289930af20cf468f8d091a9a05cc4d84579a94a18c441b423b84760e1e37b8a0b1176030428e88bf17de13542bc872b0d9a0e1c08a8a8b02c624bc76745798dee1a1c6418579204108ee45d8489265a147406084b504760e142a889928477005c7b6816704751a0646786b08af31bdc63c88bb0912147406084b5072e1bf437d868110f621f44278ee30af10e1e45f86fd0dee1a4c61d8a0b18e20e1c5f740c189b20302467c01722fd030608788bb0a3a122435e86d70aa23a244c98165119e2344060859905f9234637e86f70df62fbc6928c82919f154436b936520b220dc74a92ae9187199c46548bf8df222dc63448bb8df231a245bc5512aa522d628f918c915f4c84353851b115b448c281456b8dae49645a59364872315449f643879bc60c32195c64d0e210bae81a856c845b09bc296809b02660e1c1c892088267005ca9040c18b32199c31d870726e502f637c8fc6815f06bc0bf81e080b709cca5482488047039c8e040179eaa005a010c37d073d005e481958909b604cc00b93b5067d005e26d8023017a02bc010801700b6135c09593bf11d5016e011850d09ae22d445d88cf283a14b4457402389ae008a02cc2511d41008e011805905d6016a02ecfeb19a1016e0108017024e02bc26d80bd03c6261c02d833f26f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b41ed83d71ef931f67c18f8d07a23e1a637ccdf03862aea62dc3d71dd1313e7f893a894db3e341ec8f7a94d7313c536851114d5313e28c8513177d2df653b851917952bce523851114892926524851316152ab695e8b1715112a1e420935b1e9e06ec0fc807d00aa0e140994a6f982614645404a578a3229f251ad25314ad28b6526811b16051a5634a84a4915317bc4c7810f1151281e03e80790555171e2c8947f14de3d122cbc5970ca6171a501c2f91a3d16d664a8a070a2232c215ed2910b6a490415e956093bf3004637913a939b130439249b794e6144c5ea46238dee1b921eac3d518660f5430186c50dc621ec3ea8623139a26dc54389de936f0f543118a03139a28b430186c50dc621ec3ea8bef143a26da516cbef0c061b1437188850ff621ec3ea8c9a8c47188c1ea86030d8a1b8c43d87d5146a2fba311ca2d0c061b14371887b0faa0f545f78bb70c462df4a758b028c47188c516c3d517de180c36286e310f61f5451688850ff6326a543d4eb17dd28b61ea8c5a943b084ca1443d58c060f545768bad1856164432282130945279e4c4924511bd270e0e08a2e935b4ab42d4c841004615e21eac3d51386180c51886c50dc621ec3ea8aaf266a2f9a1eac9c30c061b14371887b0faa213c37b86451e8a16a41ea8c4f135a38044f343d58b52180c4e186c50dc621ec3ea884f1e8a313c32286f7178e0f5453949e987e218524e1c5a913862ab465049c38c061b14371887b109e3d1432289c30422490c371887b10b62a1c5a045a989aa16a24e1c9c30c06368c1ce49c398ae180c36286e310f6213c65d83971e8a082c2c8864510b61f542fb8af28b531b8430183410b5228b40f286c50dc621ec3ea89c3025228744f486a5152a39024f4c1290c8a490c4f48c79865239024e1c6e10c060d042d481e5138631f43528c7898fb1b841a08a2d03ca191492189e918f33bc426b8614945b07944e28ef10c2a18341f883ef07d216e47778ee91dd608948a4857093871b14371887b0faa28722d4c5a9145a301403186e10c0613a42958c7c8b53180c36286e310f6216c64885a914621f1c9218a8713a116a636286e310f61f5442786f71396270c65d849b0b52271a516cc8309ae00545168c79178e43049214c8389ae320a6d1c6c50dc622143fd887b10b61f5464d8a8715b5320e7b49035160931f65908c8315bd25be7a7896f0375313e109849b138e4cd45224b358dee419a579cb3515e62d64a758bb2966b3d1455fcabf15a6084459a4a35946a4cd455a45cd9b46369c1be85cc96fb277c5db8b6c865337d41948a18943b2ed450e9332955b180c36286e310f61f545f38bb71461126e3228fad10f21bdc36282f90936503a470c55b11c12a1e3228b7d0b2251fc537c20b072e17da4f4c9e914dd16a63b2850d0b5128be54381cb154d26de5568a2f266a2fba2d4d407072e16a463e46a5936e4ffc8d58c4e8bbf1a942ef49038a5a240a236c0df08d921de0668876837310ec0dc5049878e4122552c0dd1549040e25681029eab14849454dff8e5a3d52483c0731bfd12c624589068317062c258812889e3143c27842878d720a1a3d8c2b30f610ae619b82b88463024411849b1815a26c227ac34509e915a63228568a09f14543724df3856e37ca60fc0c3183d17361e885cc866700f4199440f8dee103a134c6c504d1413606d94ba820f068408341b9834206e211ac24d0469001e0d38006848f4cb4123504987b6453a51dd52514753be61608ef8a08f1ae4a244aa5834247aa542c64929ed267ea92899e8bef15e42fb892c936f2a144db81cb154929be8958a6e99071ba443d87d5109e1bdc2c88c831975410e00f809900a64fca81fc3c10729126e359859128fe126c34d4c95940e325281ed2130bad251e4a3834691530e5c4544f618bde4a5c8c0889698f3315c6508c7917cd0f5635983d51ec140b638382a6945b40d45168515205940d681a8c91146a553c4f650358d663eb47e3887b17de4074ab8503393324a444c8502d9f8e2f72813d0c1194d408624790208e4f1c9c1bc5023838615b2810c3bf0db64d245a584d29533408454c8517192d408628a8519154d405e17c8ff6a023452480d5005946627dc1a88a00a007057c019450b82ca142a7ffc1651e3a141c35792129e3b05942844e2b8d463c72674c3e109a52dce5b98c0a94f729ec604851714f11dce22487728c8f191c6744a439c56290c57f4ff78a32046ca294c058dc230127f0c33f18513f4e3278e2e98cb1af46324f8387b60f4c7c14fd1821e3c227e5c7d30fbe4002715c5190a2a292253dc51914f531e617c86c51f5a5174a03933b110a2abc105810f0ff631e212ccfad110a1fec715844927d211dc0d082589f8f1b1417c811926753efe999831b02924fa2644ce31185d305e0ee801496e7144460b48a7914e32242888b729f4f4c1c7d34ce79306077c1bc404d809a01440cb4bc199ce29ac28b8bc09f6f2c14a3489ce9f6715449054a2d945a145450c41038206266a7d3c243058e0a9a7d2c6c319e53e7e16391fa9ed32c6428a8b049eaf050c19a41e7816a03140f34f558db2153439249ffa02227fa285c4970a153c2e24384d282bb123c0ae437783ae0dda77bc0b1016a15721d7c301002a0eba779d097296d0ebe9ce92af27660eba772c6bd091a) (ReplayFast.packedGroup 6 0x55406447b98c92192c5e08be120b62f2c49d8f8915c61a241cd86f911060e5c6028bd710921ee428f8407200e13448458fff08ea32f2501c247168a2d5450188af14b654945b88a6121562db25aad253168b091c5f78f4916e22d545a24b718e6a14948c6869d0d46192c1a4834702aa4c8439181b71f0218d409a81df20be10a46dc837896ab19245be949f1da92ad652d8a6796de42ac5314a0396aa2dc45018a668f8f19245a0429fa156304a123d0bd10f62e543e3864f0c8a1f541238ab50d7a14a491f8bcd1bae145c5538bdd29360a7a5e6cbcd18412ad685e8b9510f6191437a86b5156a2a644324ab58f8e149432790fb247d091e5ca8645048e2ad45394bcd8a2e2cfa5cac24717de42f443d87d51866287459547c78f8e42f46a1887a8f8f091c360868517de1f1c56f4a498ca2232a2e1d0ed0b864d7251dc40700b51ee6355859f0b4238cc1d48a3a848f1ee485e887b0faa091c5ca8f6d179a2874524851729592a9e844850f0a262a9a844ccb50a2e2a82823cb870a2e298a7b6cb95048e1ee485e88791f6221ec3ea8f6d208e2874847504797aa2f7487790ec9edb42f443d86f51892350e3ea9088972b091c3dc85bf983629fc61085310aca27ea0b6ca9114e62f545e38bdd0bde14c444b816d0acd091e123848f24f214bc8778e1e848f1ee4123859913b6122484a42478a3e101c3dc864b217a21ec427871321161aac2c6859f0b423db484a90ff048e1c042d783970b7e350c0258a3a848f42f443c851f10f61f5437a8c49167e2e545a0904702ce28ec123804f27bd43fe5d6925316a1425687f8a99217a21ec3ea86f5189242545a050ffa17a21ec37a8a7b18922d423dcc7b90a4a192c91f90e721f71b8419f81290652347287bd59d17a91ee637a90bd10f61ad487b886521f6166439a85250c9648fc71786a10f72276e26892790ca2276a87dc6f5217a21ec35a90f710ca1cd4292864b0e2648fc717869f21161ee63dc8a6aa1ef192485e887b1bbe2d027bdd1d520b52a261fa82bc8b5b046c18885ad282120462cc8a888d131acc40886890d0e4c72701cb3f1c063b5277fc2151da92ff659f8bfd1da9377e3ea874121111a4e6ef86870d264fe23dcd25314b516762fc87b8841316741044ed78d7a3dea75dc59f1dfd33de2588cf68ee7007c76b41798a2605e2267c2c30ee50f2e1e584ce853f147414f49b181ba43fa118c52d046122ee29489b0850b1c04142450b816e142a456c8ad273908b603e822c8e431ae445d45d58dae1c82129ce8b26ce3c6436c872f25ba4d4c9578301273a24041358f1713063aec12982ad0e162ec446985d499cf339c0644dfb84e637ec76d50f3a4a62b2a59cced50dca084437c8b38a1e3083c5c746eb8cce1baa55ac6c1149e4b4455a50e78d7a439a668c27300b60d2c66d845719a143be3288cdaa1d3118475250e78c9a148a434c86919d916de99b85b695c71b8c929905a959f2b3c592925315c543968558beaa1c72a544d58c4910f5435e6b7824d1b0d2c9e5f78213164d43261078f0ca18f4abc13781329d73034c75c45c38ca2170a181c72f06053e9643d88598dc642f47d243038db22162104c3030411430672b82571ccd37fe39a8f191d1637fc673866ca17f1b6433050b98e5e47ca85acb6f131e2dea857d543178d42b64b0924ea157046c9b590ab0dc5280e3628a02a133046c6ef509596de12fc531509389aa2f72848c4d51631423e4e78aed266a293a75dc72f06f23fc4888893e91d71b5caa988eb1d7542360db80c8a117101c26887930c6611444cb4bbf8df22efa844cb4114c62d4499a89e08bab17541a45085a60e0d1a840d515068d41fe5c3851516dd3b0e7618b2ca0fb258c2194e159c2a2caa207c651081d41d6a699066a0e31b644e6833491e31aac36b88f10e513b0e7618c5ca0db1004064484d909a3d12337c1fd23ed19b6337866d019141863978c348e3b101c28f8f6d0a0e1aac38e84d095e72bcc289851915f937a62968de8a0bf04d47ef505799ea19146755055956e145c66e5053a71210c281ac2d1282d3fa693f818509990c9e01d83269f37180c8334f9988ba1e4a5cac6491729296e52d85190a262d9a667c64916a1296e52c851114b5317e62f8cb50a22325a58ac6f50df2333a4c9d2a113264b8458a4f898dc621ec6248b9e9c6b38d45ce4f7b8a524632314c5a10c51347ea0084308c53233c314807d1a3d329e656936f194d18ce05980b50cf918a633a88cf0c6618a405c8f7a9f071bd4ab94f7d9f360f447cc4f7b8b3e347c7f4867c9dff10148e54efd8bbe26d2775c70906e2064a754cef1029a3ac25eccbd913c138d63248cea97b319245184b85a71a3aa22f8c6db162e17c25b2c5cb286926fe77f83d11df926f65ec814f029a38d24dcc22b137126d65c28b65006526ce4da89bd13663a944df445f8b3231b21e1c3c308bd3ba621492a1045d38563228b209beb00bc1d64da7889a11e22dfc64b0b7d368e45f86148b7f14a421845238a4648fa2ded5192226033470a45bb8b7616f42df8f888b773ccc2dd8f3c8c773ccc1e88f3680c3018431d4bf181ce2fc268fc63b0c7a01fc4674cdf80a60eb262dcc5b1ddd32c605980c303c5326e148955c992b11346f74c83a20a078a001c039006e000a14ec0d503a908be14e822e94db)) (q (ReplayFast.packedGroup 6 0xdb400b81fb14be17247f780128c672fbc9f3820b04de15e2311c0250446117c95681210d024794374887b125a3d3c3118405006609c4747935b09ae2be2311cf4f125a112c1fa92ad021e026c296819323ca216c0ad898326b62104130820b24824f9c5f7445f804a117c3308223073a549431186ab0b3e498c106462383ba549431145a1889a4ea222fc45f0e6a088c01286bd1205117e01282230d02479433086e109ae1684602845f074a083222fc64b09ae14b42558121119e1b94319845f12c2101481f46338d0618cc3d946838c163ba2340c12310c1123624686808cc3009411186bd0e5e240a24dc52d0c9e4c7c397928311b21a8c0aac72f039205549908e810e45088e111872f004a14b43709345067e126c94186608937009424d821e844700942968683268a075c111864f0136126c37088af067e13a4475837105ce1c7c4c1900b0e9a258c0dd8453283e4e9c3068daa91d714b49a2935b10823afc1ae81f925a600cc1d4928d1bd122be296934503ae13a445782e71306258c20081ba915f193c04d852d26b62104138826d04420ea483e487386ba2222341c0250446026c296819309361b840b186828f7b334473046838a5a026c32792ad032603fc3418767a7c2266c9f9474da1ea02fc88b81ba8e4f0fbc1f88f4e8d074ab404d852d032603fc327827b06c205ac5cd899b02562d2c19f84e90af22fcc4968f4f006a09b45a4819907e23bc475487671c2d088e111849b0b43005401242238936009429686e104464d1427486230b3e168409983a90d05188e370833f03b6075c10e864b04762fc431186250eca3d94306824f1f1e2b3c4fc82631eed088e012800b0c96088c8db93408dcb292c96382770065088e370849b0c960094296833f09d21c9c372860d0eca02443a6808d0446057c0954765997a1892372c21d1e361b945634727a20e0dca372cef10476192c3118f8f0ac63e3423a89630c4a2d7c167826313e9002e35695330b42167c00581330d06014c11146838b42167c356864b0a5a0d1c00586370861196620386588c4b192c96386391c8e41b2311c64b0aba42cc988423b8a5a101c268923102c63ffc11d45bfa8d62f1a2abc1dd0e6a2a7c46887268aab18542a6c33f1b55152e6678a1d1595126e01286e109030cfc16f435d80624a92106c20d0265098e5a5959f028d02a69348fab1581009630180a907aa00941ae9493041613fc36286e31bbe21ea0e2c20b09fd00961ae86c501521b8c442887b038a0f5435a8a730ea200944db930f17a900963fd864b0c922ed45a08273004a098c5ee402597aa192c0128bc7259a27b21aecbad06ba07121fccebb133d0d76054925314fe0f545a888c31862505443d87d506ba04544fd41c581520f541fc8481038a524c10584ff0aa9071605483d507f2120436280a90dc621e492988850ff63ec443d87d507aa524c50e820b09fe126c5ad89131e7e11dc9e281c526b113fe13984cd09473aec04c899e8937494c531448197ee1b1437188850ff621e47d88481176a11dc9e282d10ca237f47308e8f1d55120636286e310f23ec443d86f5176a2d0479f93c5189214bc3288f51136d0fe661c80a9175a494c53f83d5217a21ec3ea8b5106ba046c6078a3b09aa16fa1aec30d057b0bdc926429f899a493404c896084c7071c1a38369060e3b8a123c6e910f64d8c83386f916cd083613b899e8153180c12384ff0dee191405486bd0a520834131864f1fe60a7c36282bc853f0834131864f015214a435e8ff3048e13fc14f85910c8a1bdca3f83970dc621ec3ea85290d6a4f7c43982f9057b309467f8a80853f098c32780a90a521af47f9855684c702a435e84ff0c2e091c131829f0aa9098e10680a90d7a13fc32286f70c2e091c131829f91d6544a131cbe114ee416c341420d89aa02a627f829f06ba126c05485910c8a1bdc10686c522b6290c3b2420d8c8a1bdc6048cff14f102a613d85910c8a1bdc35a84a30d8a0be43718fc128fe21ec10b820d0732216c439929108fa120439f82bd0f7a205c1fc80a90886098c31244a38b22191437b8a7b2132280c251449b853e28d21aec29f09fe191437b88fd09fe1bdc322829f06ba28b43628bc10dc90d7627f8a6914aa289c51f429f8e6a0a7c457952506ba126c14fc29f0a9613fc1238c1318ce2c2214fc735053e22bca92835d053e126e457854b24a62ad214fc54b09fe091c14f8a810b221b143228a531f810a7e123849b053d152e27f86450dee091c7bd8623179622bc53586e486bb0d749908c1f0a9a152c6734623848e13fc7bd8a410a3219143114a41a3aa29da51ac4ff0c8a1bdc5e0876514d228b667f8ba6853f29bc14f4a038426290247ec8fd24a6280c36282f90d0649945b44a03a8ba2d1a47ec6450dee28d436282f911fa29748278a5889ff091c27f8a030d7a193c2948ff317ee30e4a498213165d280e27f8a0314b630cc36294932612084c5164a5b9276091c656945d1571280e27f8bef0aae24ee3978dfa8f7316643339269077e3eac9e04557848e2fda27fc4ff24a62d44ad694928aab494c5cf44ff89fe14a435e824717de192c7f98bf689ff280c27f9253208e299a27fcb41048e280c5f787b91782192476a868920ce08441cb86f915ae5494397851f0aae13fc8038cb9116a155407286a30d3a) (q (ReplayFast.packedGroup 6 0x283426e8c7309f631ec0608c3d177240bc2d687f485d7318c26e8c73141a21b461e81cb0a2a12d464384fb18f61ad4060912905d624bc491846113f206ec2038c6889f731ec25a8c870d761f146018351187a1ccc4818a8d16aa31ec3e28c03177213ec5b1821512460be435a80c10a2e4d3227dc4b5190e1f146018351187a2bec5dc82f90e661b2463d86b5018228743e984fb04e632042c88fd314b21a6c631847d18d113ee4bb8a8d096a321c3e28c0306a230f457d8c7b1772084c39980c109f624bc72f8fd318c513ee25a8c870f8a300c1a88c3d0696054c1a386ad15f631ec5dc8a1d0fa640642a4824907ea13ec634923d0a52318a4bbc4b5190e1f146018351187a21b663d87330d76240a3e2cc7b01820c045068bb915f6084c26c8c6302320c443ec885f0f8a4b741a38c81125e0984a2292411cbe0e5c1fa892d15191f1615c8c7b17722bec1098a0d09b2318c08c83110fb21f1461e8b63150a098495743198d920c644bb886c96b30be41a895a296ab13746394a9d8a2a046454e8b458faa209c5a24b49866e42fa5a3c4b5190e31ec5dc868516c64b7425a8c870d8231ec5dc892f1bc116b641387d51c0214642d64b45861a1a64a3c46858c061a1252eca5d18ad2ce65bd82d91621000e0018066941f31f45074b0b859e41045d885d3063e38aa57fc077087e427257cc2b304965012577c0db0502458c0e082dc95a71d8c84b85710b72183255fcabf15a62ecc1078b58958f28f40e18ac6945f136409449c3945e070c4e18c5095c72daca2a8bc28cc34d4c3304ad780260f52567c72f0f7a37ea2abc5430aad2b16608851518452ae693f86ad04911966290864b080e19649188fff0d421aac2b78522956b08445774aad8d7239ba3bfc5170d721c0c3ce877f19265332103ca7f040e387254fc2910439170e43d887910663ec42e14a8f82523902540c95b25a529fe21b8fb494f715c440387612402084466343c9879211a24e9ca7b13a60b644f04a7b85b228124dcc0c7224926be4dc89ae94ab065c52a819494ef1e0406190ca94df006c6fa4a6ba72a4ea2533c60b01463bc2507cc3f151e283c7678bba92cb006c18291ac86630d3c092896506612996228867c94c33ccc2228f3894bb2c8416c8b8e89a7071c5c1439589220e54269845588aa157252dc2ab00460ab252cc51f117d17be2f7929694ab06bc3c045efa05617ba529c6bb0e564e9a525c30525ed0cbe098832e89e30e5c2784a438b1a3032520d03b156d28d602a8032911f114c4474a2da02a05f2513ccdd1407145465549f99e9e06ec1cb83f517191a2e10a868a93eb27d457f8511161527d62878bd093e30b645a049d193a241dc56549d18422085456f49c18c922b2a38ec71d1382084c4e849e394ca04544f142b986020ae24dbc34f096123f629581231e864312475c401285d233e9318132915f2f7c28a8bc8914f311c28a8c528f67147c4ef474d8c9649e420383ba8e3b0854ad946e5967e27c2343cbfd1c051a0e3248efe8cc30c045564633997a4b1a178c2f11faa4a4a311c07d00f20aa21d4c26f2a810b9604c83a905c915062928bdb0a8203222e6d2dd2661172632594b9041a163632583a5080a50ba2a5c3ad19be21821fcc52d012e4942138c52d012e48a2123c0cf23610126012801307aa0fe413880490c96152c2c385851dae0d747a794750752091a2a5c09b0a5a2e6c35e84e1045216321fcc04909aa004c02483d50a96301494083f88b3f32f4004458d8a5a10cc32b92168a97136c02445238c963f7c31c91cb012231021a6c15f06990fe630086e910f6209c1fc90f707361d045b743f98dd221ec41390b524a642ba1ddcf990c7101263018048867b1014019404980260f5432580250dc20cf4024952304e23afc1ae83bb0c2a13a46d591f3090e1cdc93186d703fa00ca1ddc2711d7e026c29684d717364b4c0ca815b0f023982138c09b0c9614b42d4857910824ab40c9826d04e2476c07f82f326864e1c219424784e60fe2024c01307aa00940248c7100261b84374887b0faa152c10e833d0776185412343bb89ae0122123cdad1e36419c563850f0b1901262918049048e1ba443d83bb0d6a490c4328687167112b622f84ac848f1c042cf40498a46004c370833d0776091c60280490b3f19243e38bd928d22dba024c6e910f61ad44328c430d1236b402483e907e217322c6cac517a9148e00983d5004a117c291454b8c92152c3e34523802600941ea84ad8cb21aac11d42478dd221ec41383bb048e19245bd959716dd091e374887b26c6091c8339253177d117e325852d08be508c32c445f82c61c721ddc8a724a616fa1d1c4050746167c1dd43a7891e38ca111c4752071004e3018012802f14b4325872f250630a2009c2230d7a117c3278523004a14b411186bd08be193c04d86e910f6213c00981d703b6005c1cb83a7074a0eac98a84ad231a47b49ad884104da082c06485b326be10042c684510c7112b64278cbb004a14b411186bd08be193c04d84ad032a47b49ad884103f2400a256c10f024218cc0194017804a004c111845f125a3d3c22584d72751004e012852d04461af422f88d90dd221ec427809b23ca4ab43408193021e04845a58623072e0e9c1d284ad197600cc3e58633119e09c4747935b0af2472c22b8af90b02) (ReplayFast.packedGroup 6 0x1c40748edd019602d40568d7907be0e0c7f784bd098a12e479c8e9b0efa11240d090730ae6267407781fd14691d9e79b863b07ae476479846e59dba1df40a790591cb516fe69387108b6b1d34350918c8b531aec39588388403080462f827b0eca2a62100c6e50b5208042df85b486430c8449c81ba8b532a6483f81631bb22a6483f81630b52076c3b3834b070e09ac19047678a1a4962372d07f0b52296462f45a98b521b9450187668dcb1b943b345bf8e0216fa372c6e50a2a1c045e392431ed11d9e2d4907f0dca1dfc0248ac5114e08043728767153212b40b1928d115e33646ec810f11da06f4999820b0faa21043fa93c88eff2a649f58c5e8b7f16fc92189f48ecf180c51345a98b5241fa3b2c4ad002916a662f8a990a1a294c5b081631bb216a41a4835d2a8a2582372cca10a2a334a34ac21d05da3c42343ca4515aa04544e34681938631da323c92d068a4e22316c26f006518ae0b187668c4b071c3fd879d06d240d49c7459f8e121c1c047929f256509c6327896304e225ba2c5c64d249a09cc35680608a47258c0dd44f7838617ba25dc517022a4cd40e18a2c895320b434a44a78dea3ea21ddc7d51066428a1b7c0d520c50d6e08c8f071055077e54a804913dd065e1098e5e821b1aac356810c82f712a41d64177937e0f4c1ed8efa821730dc0098c2a811b001400a4035a36a0edc7bf85c51e61002e0ed80c8800b00d43018301000a42143e292dd273a0ae4306821d011a35bc78d918d06de1b7c1fb8335036a002c9d9848f098249e2005cd6f001612ea046c0050602421487c86df273a1f1401a92dd043a192c15c80050c1a023491f918d0c060c04842836106263b1ca05836f02163d047968ee124461fac3f487570ec214ec7058f0300da019456381851cc5042e301831302163d8c77a824b15f21ec48378e1b0ea601b40328ac7030a39e2085c60306260afc0858359035a067c2608f008217087418987eb0f5e3c0ca02408d806a180c1808005210a0c4c34e8db71b0e0cd415f808d0fd61ebc86b9404811b180c6db869f0d42192c9578275273a0d84189835906b606b40cf871313b637446ac93b30776076c1904035800a4b7415c803515c21834044c21d1ade015e0ef8acc806b4abc1808005210a53ec36f83f7066a051401a862d097500d61808005210a53ec3e2871106de1b7c19a8035028a0fdc25d939d0602001484286df066a002c9d94035a55e0c0400290850dbe0cd43e28b75091e18dc2608502800b1f149578275060254cc96e939d011a00143858705243e1dfc3348cbd006a21b41bc4035801e03ac2174005a5ba166401a808d124648cc3e292af04ee192c002918d0cd248fc36e83010d6254cc9ce92af057231b44da80571d8e1f347dc89d503b6022202bc21d0216180c36e815306de02249d9816902522a4419a80b10ba6265c2308e3907d6015c4de808117b226cc80486870dca4dfc0bd408990c2025c0818430806b02342cc86dd0f8a0c049ce80350e0e1c143588089020605dc0c2843082ef3dac09440898602166436e80350e0a1ac439a82b92466248c58a92dd01122a8c6548e350e8620a47b58aa308f627bc2508caa81134e7418085990e0a0234383921f0f8a4abc13b953302b632f40ed819701122e6201ac5990dba1f1495782b902ee17cc2b080350e2218ac923403585724b7404681770be64aac27b8561078e08749ce877f124616643e283012a664abc1b0870b0d7a358490f8cbd0a4603fc09484fd025620440b58d45006a0c8c2538d2c8a471af468b89ef29fa076c007819689ef53043234177a73a4b743bf808d1246166436e92af04ee0c04a9982b902ee4ecc0b4853d1f5e0cd400d802f0d623b9438589ef243e174c6934177a73a4b743bf808d0b321f14957827502ee34940ee82ef01d6148c2c54177a73a4b743bf808d0b320c04a99864b000a1d94a7e8091017e4d0a046d2af04ea0c04a9992dd273a02340bb877f0b3e0322106d4c9299905de49183010b321b7438286b1273a0834919873507ea054c15c84f719f62fd418e8ab7146e332c66e81c30a6205da27bc47b0b320c043018f6b154e0ca4374887b104e20cc25084f7191d08369ce83010b324abca9992330e6a0234494815b0c49077e3238b4d29822d0a046d2af246618bc49185990dba1f1413a83012a664b749ce82b90162077c38287350d624e247d7820d011a076c34084e883bf02d405892af12520c04a99939d05721c4435e821d125e05a4449855d09b6077c09a8a6f06f2003c0f5492f82be53f40ed800f01d6065c095899b13ad224e10e86bd016214f44498a91125e180c4bb8d731ada358c68b8715139125de49786bd147a25dc37a90bd21c634824bbce2921ca328a497c21d0d7a27bc4974923880e248a497cd171a4238a43234923891e4e740b286dd060216643e292af04ea54cc28186b10e161c1490f921b10da0de40078937085d21b638589a7127e10ba3e2c70d0f8a1c2445a47c58e121f14386876a90230efc5d547c5a73a4b74384877f0e1a0c04a9981691f5e006c01788110dbe0fda3bfd10724e5191e5918b4d172113ee3238b92818303046428b4718090bae28c90aa8183136450684b5190e137463980c118c60bac54681c3022e17bc634851f09f629645dc89230efd13ee1758a8d18c6)))) (q (q (ReplayFast.packedGroup 6 0x10e4000806d016a02c405980ad1af211d476e857512823ca416984c90cf23cc41f7817b1e6a12d42ae84eb1bd917462e887628cf300d479b80cb0792207c2e8d09715c913267948f05064e434c29d417b870a0fbc2ba805528ea1e1c25a817b14be13045738cf688eb00d41c78f3688db00d479b8001071a3ccc0708edd071f13047d08e9a871b12f4000c0351e6e02d405880b31af23ce421d80010ac63b7449f80e71c0e3ca40838f3305a60fa426184b907190b4e03680351e6e032c87e84ce820f3ce40838f35016202cc05a80351e6e158c76e893f1c0e01c40738f29087601b4169827b050209fc7828f271086492c79e8617056e37cc7bc8537233a2082169c0b1016602d401a8f370ac63b7449f8e0701ce3ca421d806d10ea1d8c84b8757099e2b941db8f310b720fbc3074107806a3cdc2b18edd01ce3ca405880b3016a24fc703843b00da0e04083938510e9041e01a8f3700da032c059827b050209fc7828f272496185c1fd87fd2239000601a8f371e7210ec03680011e66041c703846d1dba039c794803701d23cd41c78eb905a6403a074c03701ce3ca407480351e6e10ec03680cb08ce403c40e899d0ec221d413d827f105511b601a8f37087601b40658c6b044b06f403680351e6e425c3ab8a930efa053c72d80fd15ca06e67af8f3081d33cf40748f2901ce3b7403680351e6e089444d881f103611b441e865d037111b6036909728f5089676e8071006a3cdc03689b081d301c401a8f3700da032c15b80e908d9041e0008f331e7201b401a8f3701c603847948edd020e3cd403b82251e7a0adc4d842259e6a0e040708edd01c63ca401a8f371e7201b43288475044a3cc223ac43b007a29fc807881f103a38fc12e82571002205415883a1109a53b2112cf350702038476e81a101c63ca401a8f37087601b406582251e4e41ac6f84225809e3cd407180351e6e089486d8327933a0c9c7824225870200d479b843b00da48ba083c0351e6e10ec03680cb239a038c79480351e6e10ec036948301c23b7401a8f37087601b440f881b212e08947598106844b038c79482b11e4e0adc79e8035044a3cda000cf3908ea0002112c093082a210c798899d044911d601a8f37087601b423a881f0eae162479480e301ce381c2648a928b130ad479744cf963e28aa23ac06d006a3cdc0658466800300d479b8f3908760f7c70380e301c23ca423a8edd006a3cdc03680cb0992207c40d8757020e0004033447580da00d4a418f3687bf00d479b8f39087601b40658071098a3a6c0d58588871f01c401a8f37087601b4065846701d3206c0a08f2e80db00d479b806d07b63cea036c06d006a02d407485d10ecd03a603680b51af203a41c78f3123b20e0c2dc8b65015a0f7c703804f12c10f7e79e8f39019601c42678f2e871f00d41eb8f3681d312f4036c63b006b032c6bc80eb01ca03a47948e071dba01c401b83df08ea01b40338a9b1e0a0f1c3d88b1f006a3ccc9ab877f12d61d84793840d05623cd421f9064806b00d479e80eb1e52039470383df08ea2a6c58f80370196019c0748edd0f620f1c0368f05016a02cc6bc84bd0ba2384479c84c509864a8433c861306f60e3c74d8f350c2e13642208a8107f6396c74e881688eb00d479e80e91dba039470380eb1e52032c05a80b30ea61d543fe87610f920f1c4088e5b10da3ce423a888b1e620f6479d85d11c224a8433c837b1e6a185c22083fa911712cc1c18cde88eb01c4530847490db00dc25e935700a614ec0438f0504f609fc86c8f269057210c79347c981d23b743d887c907ca0302408c7550fd31d8472e47c99e661d643d287530ef20f7c0748edd01d63ca406587c9087e298479a84c11d36464c09c8ecb01de22940b5914d1e5d1f263a98805236a2d5c798840d1e690f7e0728e07006e01c40748edd01d63ca43be84c5098229843e483df08ea1d4a3e4c0e91dba1df40a78e5b0b97131407e84439ebe4d5a1efc0cb00d22c7c1f880c0806b0394703803701d2032c1ef80351e72172c9ab844300ce1f16260877c8887172c7998447006a3ce40758f29056e0394703807101d23b7406587530886212c0cd8eca8b9700d4280c4bd1e7100d61ef80eb1e520adc32880e51c0e00dc03880e91dba032c22481a11f3a419442590970eae1d843cf803526ae140483985cb1cb605cc65982d9039d172e0748edd0342039470380710892032c0758f29056e0f7c7988f9d0eae194484b803526ae14043e280ad1af201442628e9b0972130c2b981fd01de00cc90c827b1115140607484c9898a1df201aca930efa131401a8f3288871d4c0758f2901ca381c03880e91dba110c23ad04d1e5d110e07580e51c0e03a476e87c90eaa1d8405a80b1016602b46bc844708863ccc79a838b28ca140409a84751cba3bdc9508fef1cb6132456085cb12b622223e4c7550ec23ca429d8f048eff00dc3bf888b04f6021a3e2c07110961f248328761006e3ca44ce8f0515de41ca1efc0e91dba0f7c3d8c1a1033a1ebe79c85f189823a6a1efc3df1e66111c0758f29056e19440728e07006e01c40748edd019602c47ce90650eae1d842f8907300ca1df43728e5b02863d7a2f8c3eb01ca381c0748edd01d63ca40568b1f133a01543bf802f0be2183a3bfc7871cba396a1efc0eb1e520adc0728e07006e) (q (ReplayFast.packedGroup 6 0xad47e140e9a1420a4c9b482bb191502be822804b031245bc8bb4023800e003476e80231cb6021e0a5846c8047062474840079c0e003476e8007035e3b2c0c58e9b01d23cc40a58e5b096603e47978105016e021c069812902d6075c7d180231e4d001e0748f31020a062c74d8e07001a3b74000814b1cb6014c09781e10f0202bc0b585751d963ce407c80071e6a0e144aa412f81d23cc40c58e9b0296396c259805303f60b7c09741fb820a003476e837103163a6c6bc80010296396c79781a91c0e034c0f1816b02fe4ac476580f903f63ce421d80071f463cd4793862f052a00520fdc0d300e2000425e8f3308723e8c7938c411e7a0b0c83c92d6831753ec0068edd0362098a082c46103163a6c08281b9898a18ea082c10502d6381c01b8f2903723c144ce916321a6521a0dcc10501d23cc402a821d21c24d6a0c5c10502d6381c0748f31006e3ca4069800d1dba052c72d805302fe3b2c0d1818b1e7628a41ed94870eaa1d848b1887701063c14793827b21b1062e2598e0703163ca4038835f1baa3cf4782899d1fc9062e1f78e071e661e1c30783850b72190479a410781fa3d7a082c0e91e62041479d83ef020e050603180c0820f003476e800122e23ce421d81051e7603a47988f291c0e034c0388461020e18ec1af8f3d056e05042af84750e8905060f181e503320d846644107806e034c87e9486820b04141ed80c0820b0f1c79480e91e62381c0388461001a3b740008931006e521c3ae917107c2208c53094830abe078c0cc84c881d30f5c70380e92a4a003476e808701a601c46bc8f2f020e09ec90087690ec2208c7da855f14ee0dc4082913f033206c48328e9b0576052c14a8e5b03161c42082c00d1dba0dc413d92010ebe3cbc0438d7903ae260c08282bb05860a5479e8711256225c422b81831cb63ce479a8e451d95041679780d300e2212c0d481a51d363b2c0828b4b06021eb2083c00d1dba3cbc04380d300e20004083816b16ba1d7c17782af058a212c0d481a51d363b2c9578b4a820f003476e8f2f010e034c0388001020e207440d881505de0abc16282c9109605047938f3d0352069479c86211d363b2c4bd8f34820f3ed42af8c8281d33ca47038107072e1184074807f0855041e3b18817103e21d429d8bbd04f609fc7828f3d1e4e07e442182cd04f23cd430b94ec81d33ca403890970eae28ac267899d01d2396c0838ae51e6613146bc8e9b02de37cc79e81f30922130c439416f83561402083ce5b005e03f407f8e9b1d96068c6f98f3d03e62b9479940e982963a6c57280ad898a3cca043c43d08763cf44b88f38801b00341a481bd001a053c72d877d01fa06d43d6406d8c76119a006c301001900d684b91b4801b003470381bd0f8a3ce40d0814f1cb61df407e80d50dca2d2c26280c31d963ccc530816f088606e4797803700e200048da8807212e1d8484e8083056a09ec1778f28801b06f43e28f390342053c72d877d01fa0354025800d036a3b2c2628ffd14c23ccc0398f2f018a030c02580790d5a1abc000816b00da0814019837b006a0ec484b909d056a0b0c7948f3d0526471c13c889505be554c31a83a309d22dfc33e406d9e663c9c7d194b70022425c1d880358c76107c9ab400d86021b92000c0ad0162000435480871dba03a4703810702d600340a786e51cb6012c198400d81d2381c0718f29001a3ce40438edd006a3cdc036822503f63c9a112c075056226c20fdc0e91c0e038c794800d1e72021c76e81a1006a3cdc2b1843b00021ab435486af019635e417e8ecb1e5e01cc1b19024820f03a470380e31e52003479c80871dba00d479b8563087601b408392f90f4d041e0748e0701c63ca40068f39010e3b7401a8f37154a0d8c79740e9801a3ce40438edd006a3cdc2b1843b00da032c233881d0ec24b5c0748e5b010e3b7411280b102d605bc16940e9806a3cdc0068f39010e3b742b1843b00da032c01f8173196e0212043c00d1e7202d405880b3127e039c7038f2903f6396c074878d010e10dc76581a702e24782043c0e90ec602c405980b5127e381c01b80cb010d03a60fd8e5b016202cc05a893f1c0e003479c806d212e1d5c549814b1d361314799810716ae03a20fdc001053a0f7c0fd8220899316242de43df816202cc05a893f1c0e00dc0738f2900da032c4ce8f0514560a043aa8761010d0a760738f29016202cc05a893f1c0e01b401a8f3700a2014c4ce8f051e6228ac14090d32401089600680010d5e532c01a8f37001a3ce421d800101623cbc1a28301035a3c9c1128e0701c603847948edd18b2158c1b187a50dca0a72112c0011e5e0d1415d8f27001a3ce40d680351e6e10ec06584c91e52039c76e856307be52dc1128f32899300041a28f271e5e0aec0068f39035a09fc01a8f37001a3ce421d80cb006e42c223ac1ab08db131474d40e981d23cd221bc0010d5a1aa43578d7904fe10da006c00d1e6212f433c8f32801b00d479b800d087212f4799443785fa3c9a006cf2f015a02d4059846d1dba250479482b5086e381c01b8071000201b406584bd09823ccc74d81a9001a1dd4889814b101e267472d8b5703f604045458f3488db00d41c78f36886f00d479b80e11dba0e3e25e838f1e650e3621b8f3485a714f4765417b82ce1572000c46d1c0e00d479b838d1e66) (ReplayFast.packedGroup 6 0x5ac79b80dd03a21e9c4118035082a0e34233403587060f1c3c3401180223cc401a8ecb01fe3d7a01ac0351dba00dc066800d02d6157c00391af10fd00d601b816b001a001c0bf8ecb006a3a6c2c281b9013d00d607c81a3000e442401b80cd0ebe0212008c0cd001a004474d804302d6157c0038f591e6e161476e91af0cc90046006816b0abe001c2608f391eb23cdc2c28edd034207443d187570b962a4a006c01100ba001c1e3815702d600342098e0701d23cc4021809e801b03a4798805d00220f1c0068f35006a03f41f88f3b01e6049c025805100d6381a079c0e91e6200f400883c7000e05ac0798e07013f027c54940f3806a130479c8f3500ba001c21081851d96141c2778a24806b017400883f11d3600d479a406b9e0a4da42d59068806b03a4798805d00220f1c00383e51e6610fc0118b5700d6381c4058a2926d23fac01a90a081d301741f58010806b061401a40a5a44e464a02ecf3700ba055c00380a51e624a6c3ac87a51dba03740b58f591c0e0614765819b03a2158c1c78f38814b3b7405281071d35029600883e11f423cca02ecf3700220f1c006800700020294798805307c23ccc0749171024e3f6c79c80ef1d36017410c40e99e6e0364003816b0312381c01b91d0814b0034094800702d6062409c4011800e00040088f3101e63b740528f3725361d4c402877915ca3ccc2628e9b23263b2c0bf82a4814b03a40798edd00223cc4000803d1b4e3ccc0528753100a46d47ec8a60814b001c05240f381e6055e006812881e7004479880f3020a3cda09ccf591c0d04161eb80c081e7000406a81051d9603cc09c87530ffa3f5c23c84131e72113479a8bd31e6504e60088f31007a001c074806681e70044798803d02d6001c079410580223cc401e816b000e0614079ce07010a1d8c3ab8a9301d30044798800107ae4d5c6d38f3680430be47e59332802300440068a6e8023266c006c4d7001a3cdc2598f3107ae12640038a09007a4a6c3a987550ef21ffc010839f1e66004425a84bd1422131479c853702723a6a057cb571e6500d68c98eca801b126400384b31e6200f400680351e664d5c01088030eba029654980671c0e035c8fe8f28806b0f942d0400d9e6200040068edc80470e0421f922f1525003606a800d0046369c9ab402381aa00f400380670ea61d543bc87ff00420e7c7998011098a221c74d400d807a001c1e383e500ce3ccc3aa87ff0041001e0118e07019a01c40038f37001a3b740008585006a078c8b881991e5e02941e383f107ca0fac79d8f3314c23cc41be83b1212e203c84e875d056a0aec5158f2915ba2bc2052c00d1dba00040038f370b0a00d471c81e2806b003476e80071e6e16140118e07006e0334000816b006a29ac23c8435089a112c228852d1e663cd479e808507021d8c3af90970ffa05841fd8f3b0c2e368c00a4035800e3cdc1f58f3107ca3ccc1be83f11e7654941e3816b001a3b742c280231c0e03340388001014a133c5158f2915e229dc01a8add03ae3cbc76582bb017e05fc79e8e5b0796052c0d687ae814b008c7038037013f03348e740878ec2021201ad5251e66008c70380cd00e2001c79b800d1dba29dc0eb8f2f017e069479e85bb05863aba011c0071e6e104c79a8423001a3b7401181811d96062472d80f3031a05ac6bc814b1d362b2408284c123da3ce47978f29088213bc15a80d70e79008e0038f37001a3b7400080230b0a078a011c0071e6e107c798800d1dba06640d781b303623b2c79c8f2f1d3601cc0a58e5b23fa3ca420980d7056a3cd41bf84410eda173a003c023010e003476e8001000e15fc0f140078046021c003800d1dba06c40ab8e9b03ca052c8b391f51cb5008e04380231e6610e40038461001a3b7400080e90abe055c0f080af0c76027c01a8001010e003476e80e902ae0784057809f014a1cd41b08d79000e008c799827b0afa0a8c1508f29133a40a41934157801a3b740d88e9b010e052c72d812f89aa04a2057c0e90abe021c0118f330872001c230800d1dba18ec06c80af006b518402784671e6200d440f40af9af200040068edd000e021c07481d901b21cd41b080231e6610e4151857d1e0a0a6c15080ae81d3008c799800d1dba000404381e303623a6c0d78ecb00e63cbc0cc8ff103ca32c421c800708c235e431d80d90296396c82291f511b23ca46f982b51e7a427433e90971ecd021e0118f330872001c230800d1dba00040b581890302063472d8ecb01e618ec06c814b00723a6c0d8808703d204140748f3106fa130479c8f2f076201cc40390970f1642748858157055e3cf4277893f08ae3cd2082c1a709823ce2074c0d900e635e421391ed1e5e3ca47d182b51e4e546486e899c815f3ca44ce8fc51e4d021e003800d1dba06346bc85870e22021c2138f30810f001c0068edd03023b2c2ba8f390b0e157c0438f3509de081a043c00d1dba001c0c68d7908321c42011c00708c2003476e80011af2008c0438e5b0312012c822864f01d245c4057838b2542105c22986db0afa06bc97a8599206d03a6003800d1dba021c72d804b0312000407481b11fb613840f140e9800e003476e80871cb64114327827b0312008c798803d01b211840008d791d3645c41f48f391e7610ec0d580af082e15f40d78ecb1e5e01cc0748f291452))) (q (ReplayFast.packedGroup 6 0x524c5a8932f0dd221ec441884f0faa209c41993e710920c2c087869701ea0bec2d98397008e01ac5cf806d09562e1c4898b6f28ba0e64531873f27d61e347b08b7a80db13845b7946913c101aea69887b104e2d0426b875116de2decab289e0804700d401f805d13a20874176806b176a27c4011406b806a00fc929405da1e62b7a01fc603006900e61768a5d21922c8201ac2ed1d86087402b802386863c32008ce93029a3b62006ce2d146d001e003825d04ae3c92003cf6f04b63c4a001c0b7036e0434019400180020f1c01180031e6a001c1f283e11e6e3cc406c929b0eba208c78a400180223ce40068f31004600fc76e8007000200d47f5875925363cdc226910e802312f4011400d8046000c79a8077001a0d7c79e80111e6e036425e84c51e723a6c01a81ab210e442c79740119af20004011844d007e3b7420e857708f1003601180031e6a003472d80391e6e113402e8e9b083e381c06684bd1e7211040d5803500da1dec765878b0021017626280228073008c23680071e760f6c0068e5b0072036403387530ef2008c0b784248047027c035816b007e3b7402e81b11e66003472d803900460f4c9ab8f3b214a0f8c1b08f3d010e107c703841b010a13040ca875f1e722d2c79787e70626219a043c0cd010d008e0068e5b013e01ac0018f351e6600fc76e80071af2008c5ab8e07101e1d7457480d71e52108c216409f8c763cdc06c80031e6a3ccc5ab880f0eba003472d800715d101ae79980031e6a003472d800700d63cdc31d803901b203ca035c03f1dba161401f8edd00ba06c400081e280cb05a400d802f133d017674d8f3300063cd40068e5b000e00e4032805d16ad01960068e5b00723a6c07880031e6a3ccc1c0843f007e3b7403b8007078e18ec1e98f3b07c63cf40358f39035608648d2877b0f0607b440a880f07f60ee430b93550caa417406b80cd1e52381c149951480bb202c4078feb0eba2094212403f80ca3a6c01f84c500ba3ccc31d80031e6a0e0484b805d11de3cda01fc05d007e3cdc2b180dd00063cd440f8fdc80cb003472d803f00ba3cdc2b180dd00063cd4220846b2832207a02ec05d00ca3ccc9ab809e80cb01940018f35007e11040d08077006a3fac06a9156813f019401f81a100063cd406a936d15fd0196050800d1cb60174798804700063cd400380651d361314799935701e501960068e5b08c63fac3ac90870f460284157800d1cb601747988047007e0684003800100ce01949ab83c7089a11e42af80e903a9017601f81a1001a396c003809f00ba3a6c23190871fd61e8c3ac80ad055e02840e78361015e0192056c03f00ba3a6c0068e5b01e2000c79a8441034201dc00388f680bb01741e3809f00063cd401f8441034201dc0038d7901aa03e476581b5015a3cec26281271e6613ac1c093b301fa0dbc57f855f212e0ee42dc86130dda20e2093c4c51e6603e4765812700063cd406a803f0882068403b9065102a2c72093c1b501fb01ec00082af0192114479e82c31e5d02b61e980ac81f303540068e5b013e000c79a803f0882068403b800709de2f144ca878f0f12455c3cf82af039e03a61b080af85ae476c794405d81d23b2c03d805d036a000c79a803f001a396c0038001007203540338753100a04fc15780c9089a02ba02ec05d010d03a601f80031e6a003472d84ef0cc5027e0068e5b02e6021e20f8e06808707c4132403f9e7212f401f863b1e72010c035c001089e467a01fcf39097a3ccc0018f35001a00fc72d4043897a3ccc0018f35001a396c1e3803f89822d5c0748e9a8007000c01f85008007021c70380031dba003472d817300d63cc40238007013d00fe0018edd010e381c0068e5b02e600fc01a877b0ec2010a074cfed08c5000e0018e07010f104c0438f36814f13ac205408780d63cc400380870ea64a6a043c06b1e6220143bc8ae501d23cca001c08100e201ac798800d1cb6001c00080cd010e05c4765800308a60e2c25e84c518763ce474d82af006a03c40d58feb20ba1d6422490eb1e7a07cc79d400380d63cc40068e5b000e3ccc9ab80030ea620143bc91b5014e298421285f0810f03340068e5b00d63cc40238007010e027e9ab809e810f003472d806b1e62011c043406b882a01ac703409d80360c2493f809c81e74b8c033403f9e6e034c0068e5b007e001c96b809f0ec618ec84380e9897a00d479c40a58ba22d72043c4bd1e7200d4043877a806b003472d8007098a00d2035c00d1cb6001c052806b097a131479c8e9b035610947f5875915250296052840d1e6d029679980a501a6001c0068e5b007e019c3ae882308d10296230863a80d712f479c806b08a6103420a8f371c0e034c21d806d03723a6a036c071001a396c003800101e206ac82e8425055e1dec61d87611cba3b72035c00d1cb600e40038ecb081a105479b81b91c0e034c74d8171014a021202ece9b001a396c23187e90ef5010e0068e5b0826397470340359c423a6a008c4ef27210036006812f001a157c003816b0022381c0c481851dba3b2c0cd80351e62010c79b80dd03a21e8c3ab929a80870044703800d1af20f7201ac0111c0e107c0088e0703123b740c28ecb033605ac006855f000e3cdc06e81d10f4e208c01a8f33087201b201ac0111c0e062476e81851d96066c006855f000e) (q (ReplayFast.packedGroup 6 0x2b7c4e781190bde2c4468a820115da0b3452781cf19320e22166cadf05774eec321956285631b443958adf160a04640ea8b1904022a747208af5066e1bc45768e4b05f20f64a2942af822e13da152c6bd13250a8e00294308203040473d42a18a222eba14ec65909590a6e0358bf4801319a4004427fa6a6431a132c31f210908962cc862883c300141d741d5939e2b7c0ea8a4f03c22bd40f1c115040907560ea84d5160a273c8ea8b2f044a4a8c0f1422582322b7a0f8c4df0181078656f81e103aa09fc293826503e22cac2888b110aae136c59780c10d8242a459041f18c06089459f81f084ff1b840bac175139d099626e8b2d1642089400982650c0643ca132c6030e6a24141958dff1f7a1a7c59789db167e144458842258e0214945908e15138215248738fb71659081e35c88652ac621ec576926b05722cb2102c20509ba05d2102ca4f03820d840ba8b1903ca145c0f98b050252390468a86f10712392c32184df018232643ed87f906220c341b4820b03da1a6456584a10c4a20ba0f9c4d902e907b628b82810506538a0baca4f165a2b7c08a860303da2bd40e081751632145c3748693253a253c44286430506082c3128aca82eb2cb40ba887b217a07c68ea8b2e82eb2bd45278adf165a1e5c3ea8311061a0bdc34686e3183222143fd8369056a1eaca44817483db2cb45278adf03e22c140f681f3165e49ac43d8797273a054c84881fb822a145ca6641f3965a293c56f81f1160a07b430193670a5e159484841f1949e2b7c73a8b2c83db293c1348aec83c713b458841d183a2072c58c8adf1f8e075626e8b2c83a307440ea81e189aa2c120eac1d51622144426e8b2d28d22b7a0e8c1d1160a4d643fb887d24d6076626c8b2c83ab14fc7958a4f27422b7a0e8c3510d92126458c82010396228429785311622123c7958a4f022e4d643fa87f90f2e21243d941cf8fb612fc56f41b98c8a171a0d7cebf02d1069e4138833007d069638482f083473c5c17e419ba0aa2a0c0cd8c5d29de2fd20cdc6f90dee332c51d8cf483333a9c0a58e66831b274c4e7418b8de239c20c4c1890a861cb42eb41899bce150c28d84db0ad505ce6e183cd1b7905c60128a9482df19b449e40fd81fa2d4a0b6c115155105862dd8df682af2ccc5688abd042a2baa09fce29164a2e4c1078bea8273015c6b040358e3a00d2097c0571e35049e388810d8d460d1a07ecab5185903e6156902d013218b207ac26b04e103ce08b8115174503a67be83db07a63e5a06ece9904ae3a9a05bc87d0dd1027e90e89fc810b09ac1a5406da7d60f52035cbe700d62f74954806d09b60302036c085178e0e6c374887b109e209c7b88d09215d01ae04f8bed00d602145e386c30a2a2fbc80e859280d701ac0578be680d72f9c5f694151106212443d8833104e02145e3871b0a2a157c37080dd00d62fdc39b86f518922d040368397215e123c3a6869f116901b60428bc70a2a157c07483a702d901ae5da8085178e1c6c02486df17da505443d8833104e1454036875117aa42bc37c839718922d04074806b14e5027e05b8603010a1ba443d882701ba16640798397215e123c353809e81e703740428bc717ce1ba4441884910f6209c28a80f3093e0e6c23d8e33215d03ce06e8085178e1ba444287fb1106212443d8833104e1b845da85151266008c0748a73038e3004269938115b20da2074c03f013632e45ea40dd810a2f1c28a80e8816f02145e3851517ce004c30186e9016e0e5c06e80e997de407459a40dd910621240428bc70a2a192c919859917ee03341d38bd4819b11f42e140b7810a2f1c5f380130c061ba443d88270a2a20fc857901d091e234c2cc809f93b62fda043c1c313d902163708085010e192c04f806d21721f2c011409f810e2f9c04f80af800a004a04fc4d5010a2f9c35e86e10e6e240a043c085203a027c0438bf6813f2f9c04286bd00da240a042cbe70a521af401280af203a027c5fb8085176a236445640afa1262f9c30186e91106212453980af17aa27b476b877700da2fda057c0af0f8e28ec80e40af813e2fdc0428bb517ce234c012409fa12629cc28b9586810f180c85e887b10b6213c3608bef17ce3d142e389d0810b424c539806d09ae1b5c5dc806b0c022f9a036c9330e261cb43978bdd176a021418986030dd2220c44288490ff601b45398517038e30049c0856d06d206b415a843b01be021a036c09f010a1b649f5806d17a9027e04f80ad90f6028630186e8813f02845ea872d013e2f1c41988270df2080401f8b4118922f9a050c09f0e5e028422f83d481434fac04fc7130e121cbc3968bdd013e29cc5da848f0c061ba443d88830f2e212419489de813f2ed453981c7178e24cc5ea80850626180c37493811106221442487fb09a630041b4843b01be14cc15a8087a2ea3fd2042c04917cd01b63958bf509ae54a43958bf50e5a2f743978bb513da072c28786e9110621242b3852f0ada118444287fb10fa1be435989350e860da4168806d010a2fbc5439446810b48ec243926319ae163452181430e9101b649a85c907a901ae3748ddd1105017602580ff030a0492023c22b000100fe23e88a880730254154403593ba27ac10789ca804708740118b8f17ce0d0c01c4023807e00d410e89d100ba008c023861506863c6a023cb4118ea) (ReplayFast.packedGroup 6 0xac03c802717d2238a071c4d515060794001834109ae299c26b84b509aa000c1a081e51506415c32780e308c2037432b8c5a81c71af443584d51d122a8c1a081e5150635346a48eef01c6107c32b8be911562aa2071c529154622443cd93f30956020408788ab02fa2aa206ec31d1c81013e86f82ac804f00a40138166806342b401940038a521af436f8003090e07f4003d48d0441000e26b803109560494027823d18fe000c180803109aa121c35e85290c9e0f9c25888d9140e00cc0a18607000e026c06e8efc809f04941808031090e1af41f3864f140e1b7c7ab894a800f502c15640038c9e00c425584af140e049418086df090e1af400182ad009e03a44a54003940e080c09282930412105402780e318fe0c0401884d509b21b7c24386bd1ed64af44a58143083e026c0bb8007054a000c25e91330bd50a961808f6b0bbe0a92003c007078505de2ed85dd02ed080e2438031140e31fc092830109aa136496e86bd05563dac95e871104061cdc9ce885311e220dc0a18145117619c2101c2c504060a942f2834305e603ac39b8c7d09690a9636f85eb098a0cd2101c5db0bba056439b83530ce24e747d9859f02d1056636f8f56824b1364308803109aa136418092dd0dbe121c35e85290c9e12ac2588f6b13fe168c97f820305560a9c2bc841f024a05dca05815882ef0d0c9b482cc824b0a941e280c528ad00c6327830125ba1b7c24386bd024a00c400e801f294a168c0bb85e5066905de018804b055a0aac1358053024a281c26c86df1e16240449b861502ed00c650386df090e1af4018833d201a00cc07f939c867b04947a6403186023dac09280310b361b7c180833c824b12cc1b88143069e0494294804b055a05140a1830125ba410c90688bb128d0dc6091892d0136050c96e84870d7a0aaca52866104de0e4a1acc52920850cf67d38334860b1c3c1108a0684f30dcc39b422f80fe0cf20f3c01b00aa523c862816882f7121c1f34177845e03020b3c0332a460492074c4d906f503767488a4b036e001c0bd402d93a22e3a003ce9102ce050c01686df0626031c2a7845d08b2113c2a381e706c2257c3e692af07ee001427482791fe251642578ebf0ac21eec4de836d018200fc00380e902ee3a14161819f06b21fac84392b501b9079e2a3844f08b2079c0b386df060a1aec26c89648487090c78143059d22059c0a18343141e180c1b841678286137c1ba8e91060a059c525430589ae1b7c249814319d20fbc75f84db0402137c7488a4b036e0c1401692af000a0cd4165827904a615742e68ff106fe26f430192ab1956415c1c48ab686ff32447cd8a3686f7050c1bac30527e10dc67c68eb11de23e847c3436f98ba33749c78ab686bf2b0c942435b87520052198c1d706f10cbe68e871086572b4c900432783ee3aaa18ccfab1d820a9a17ec5b728550bee1d6804f07690bc61098a3081e727940798a79023229a2023c2df008d0bbe75f92d285bf3b041ba42d79752046c53e42d3991a144c54b42cd83ca03044e2817685770be49e78351275e092c18c42b187360d6a13fc58f143a084c2fc9338840f084c18883cf09521f6a102c9ed042600fa0f9c687022e046451f403f82ea0744517803e82eb07440ba41d981da2b7c0e8803f021e07649998aed057205d20ecc1d1007e04a43ee88850d7a03b429488d9165e193c92d926b165903b60e88af501da273a0eac03f021e38c456f41d1807e043c56f81d5043e074441c8e2f0d762c1410093ad1659074601f810f15be075458c81d115ea076459685a9165e07cc576933306a21f4c7d88f3f17fe14bc75041f383aa07440ec8b2d0b522cbc57a81d51632273c0e58301007e043c56f81d516324fac1a48b1102a6143c2989297077621120eccadf15ea00fc08781d516321b8439b89cf0686072c7188aed0602180c36c832f077907460ea821f0a5a496c3978b2d165e0764582820124d621ec3ea88271066081c0e841d983aa087c296925b165a00fc58c8121024649ac43d87d503a24fac957808d162209bc874896e83a300fc08781d115bd00fe0ec803f09b2081459641e38e0e296c08441d9807e07640ea8b1903c607cc588850f007e087c2588adf0c061ba4441884916421a0c56592ad037a15b423094b904fd07ce946876483c700fc0f989ce81db293c0f18ade807f03b4596803f040b0124590403f83aa080456f80ed165a2c14102945d149e180c374887b104e20cc9f58b11007e008a102cadf01da2cb40ea8b0528ba293c100820515da180c374887b104e20cc103c1d527d6023401f8b10840b2b7c0768b2d160a3f1c4e740ed89be03b20e8d33315d9073e6f2933281db075458c86bb139e03b40e581c315ea293c0aec733107103b64e78b0515be1b440ea8b1901da1cac54e8af502ba0e44588415d95be2414ac78b4915d903b606081cf139e2c1456f811903aa2c6435d8201165e1bd42f78b1102ba2bb40e88af50e660aec56f82f9139e075458c8a4f1fe20e2425d8ff72752190c040839701d905760ea8b19160a030456f89cf02322cbc2f78b11039e08040ae82b903c9057637a86bb15be057410287332776190c103420583aa07a40708f54839f273c5828adf0232075458c86bb1c821bbc3788e4b05622cbc2f78b11039e0cdc57a8f090409073e0ea8b19160a))))) (q (q (q (ReplayFast.packedGroup 6 0x192029c053234909660298258857b014c83142a580a62f3a14fc053292104de0298136851b014c83940ab80a602aa144c0531be509e60298ec48467014c889422f80a622ca116c0530ae50896029905c8437014c3ba420980a6455a101c053109507c6029909c83c7014c7fa41b380a6420a0d8c05320f506960298ff8830f014c82541859d6e0c620c1c6490e710496512812500c62c420c0cb3918990496666812503e2332a0bfd45d191d059e647945d154104960be84b517aa32fc4bf80490c064b74180939d23aa4abc662826f04d619140928aa702cd05f6301817997aa2dec9298cbe82cf4abc135826f273a0c04a92864f024a1a4c34483972486043c0b3852918c212c4769416795fa5174523407580ea24ea092c1c902be09c208bc119168903a60d889a6816f462c96940ad8c0627ba03bc44f211901d63978acf04e63b6c66d808f069606dc33640718bf24a9a037c1a713f22114930405380a602b4499806f00e2014c1b0812080df1f5403a806f04e63aec14f807504160af418540759322014c3018999252202dc42e4073863e52f2038c0530142255c43d885b00a62644057903280a7045c4ab807100a6244a038c0711266083c01f4071926601c416c803e80e305fc038807505121f0c8098311022a2332029c9a109b2059c0748053022e01cc03b8071024a249448d88d517ba248423e81c702f104960b38201134205f439586cd01d21aec029811700e601dc03a818103ca04a40928967192e254445e9245038e04543ca8e371c7a392480c84f504e64e6c3914125824a25d44a98a9d11810496039807700e204920c0c16701d2014c08b807300ee235c46e88db247a20ec3ce89e682fb05f40b3898882fb05fc08b80e9134201cc03b807102fa26144ac81c702f211f426c897282fb01cc03b817d248a1e5480c8f5b01d225f20bfc05311bd03a651d80e882fb045c4ab40e99342147c327873100a601dc03a88df1312266428b913d1321014e4d0811709ba16a4074895700a605f44c6890d128a2f741a882f90bf623e20bec05312ae05f407481811212250c492817f05f217ec47a4181929226941a8807300ee3d6c85d8bfe82ff250c1a8898481d31aec180818100a60054957863706be05fc35d83010da606049c48053002a4abc13b806f006603a4430939d0d76218c0c14181a73a218c4ab80530d7601dc03881811c2638640c28e050307060c8ff418580ee01c40c24181a55e4e7443180e91c8e255c02986bb00ee061c0c08711034a1bbc7b98eed06c63d720bfc0e902be292a074c053002a4abc13b817d02fe086c723895700ee01c4074890709fa3864702818586c60bb470740e9821e01cc03b818521aa3b44764825701d105fe0298015255e0c0435d863706be1aec377883882fb014c3b240e980e201d447288e9051a23ea029c17d013616a40bf80e908aa014a074c5a902fe14b410f807300e201d405880c502b637e40ca827308164f841c284e500f5014e04d817d0b5205fc296821f00e601c403a80531bf237640ca82731ff6410c11680e90692460c9fe40e9a90a4e5492f40538752057c04d817d0b5205fc296821f00a602cc723857926b62a2c11082c900f6336c3b9405382be026c0be86bb1072087c0748f4f12de0fe402981e281d301bc0af82710b5205fc296840d01d2398447f8de882ff087c037807700e201d49a18e0d120e016c135815b216e148c70c8e271f9e3a0c712417d813601bc0b1890700e601d40388df904d614840b181931eaa087c2d483ff0806136479581b31272282c81c84df19bd05ee139834a82ef08941244117822e059e26e89a0824b48f44188c14822f059c09289a102ee045c26c896c822f218c78f817b13da045c46a852d24b505ee03b8073247a20d44148f1f0e661aecab2811b107222c20bbc7330d7601c449288c110c60ae44a184bb1f9223720b3c125131625d426c8bdd192e231408c8f1e824b2684431851f24b5025e296864b285e10cc04b822e824709ec090c6e10045038e370860324a60a6a06ece6502963a8a05cc07d00fe02e405d867a805714ac01580dd0136065206ec4b309aa00ac29584d70c9e3764a98807b8136347c7a7402b89b2037403d802b0246048458b801b000631b403d812302422c5c36d8b4b02c6056c4b083c109aa12cc1ca40dd81c6037426b81250181037626a80dd005605fc0c2852b0036135c07482791fa5049626b80e30c26037453640e981d6193c68f40e3896600aa06ec003067d00ae015807b0a56121c35e815f0c9e498c04d92ad046647b4027402b80f612c426a852b090e193c04d88cf14aa013a013c34103ca3bc454180250d49006e00d8273090e14a427f8ebb291a267a00dc4d900061b5c00d8fe107a9006e00d95490036135426b802700564e54535864f01364d0c7a783a5081500ae4d1801b00561b5c24386bd255a37649ad8841024222241d286468057006c29584d509ae00ac075864f01364ab42598d1e8057006c95684b31e9d009e00d852b0d7a236200dc01b0dae000c7f0401b80060d04013801b09ae26dc03d84d503ca2a0c4b0802b01fe0372015cc6514cd006e26a84d7090e006c00f85290c9e0eac04c8433291a22ec68f40279d12009c015864f06b100ae0bd802789aa000c1a0802701c626dc4b0402783ca) (ReplayFast.packedGroup 6 0x34f40cf814d146e27b401f813d0142421c44087a30f6e097c1098b3728ba285202bc6bb00e2022405f860306460dac020869f0ac20efcaad87a908ba033c10e8f9f00ae35146968d6b1f42359a067d52500e21a8c9098982817f0104038870d0d3e1c1435d86bd0e1636aca928603019e0ba495585611956556c51b8119065e04a41bb8325017e06ea067c6bb043a04e2044c089043a44bc88380710d760cfc6b0803505ba0b1c4c3813f01ce352a044c0e1086a031402080cf077e0f1c044807105d20b9c94c85b90d760cfc51b8da101a60edc403878b027e352c6ce814706421ea20a3c0d302d62d2c0a38d4101de46ea09fc70d0e0a1c2c0a7814d065e416469940e180e24a6438286bb13060cfc1bb80d38e1a1c1435d86bd0e1604a418240cf8d7618542b0854c811301c417480410d76004c06780890aaa034c03880130d760cfc393806081a7010403882e90026033c04486bb0a99022635d80891f5615e419f8060819f1a8c56e834681131a7c35d85f326a21582038c0710d761af40678089031e30da044c07101121c2c35d833b00821c146ce80cf0bae30d48af871f00020c542608d32819f01c404489b900821a8c92686bb0e1a1a7c382870b024e3eac88a86ca819b093400040898d760cec35e821d1ac2015c55f8157031e04fc1a88d9c80e31a7435186bb00e20b1c5bc4071a196010435d802323b6457c13d80710b721aec35e83c7077e0d0ca048d4b1b4a368421c85831f420edc6cf8d33100e050c3b0899b19664fea038c6150ac2034a020c6bb0c1a0102030c70d0e0a1af43858a9502520cba020c6bb15c207bc6d5836b1ab236dc0cf86bb00e233c434f87050e16022413d82e701c2031490e80cd0b0201846e9800f153e343c6b78041019e0c7c32d8cfa863f0b0c85840e183de01c404492990d3a1a8c382898301c2493406640898d7602220f7c6bb15c2034e1a18daa819b1aec33a87b51ba501c603880d324ea07bc066869f0d7a063c386870510b221ec4138ca509b603042da95971985033635e8ca501421af40c7870d0d3e1c143858cf319aa03342da8cc283df3384069c6bb15c20c7c34f86bd031e01c43858b5f00c20cf44948dd3260e361c2e28dc325420f9435e818f1252374c16080d3185608ac59040d39b9a0f1c189800f1a1e034c54f8d6f03de09348ee91f8867b1af40c7831f0d861a7c385807116be185c3c98dc90c7210d4532845b1b9a370c1c0833d0dc6201c43d8815104e0ff4a76898f19410cf66e191a916ad0c7e34f86bd031e01c43858b5f00c20c7c35e86bb282a21ec2fa829b0e820cf45b7431f8bea1af40c78fa50bea1c2c34f86bd031e2d7c030831f067b0a446b786bb0536084c0ec431f8bea1a7c36186bd031e1c3438286bb05361d042da8b7b0dce2782038c6bd031e180c33a8dd300e2326c6b7831f067a028443d884f10b60d3c5f7821322690d3e2c782610e1a1c2c32986450c4e32ec5fb83f5072e08542188293173d0cf6672865319d90c7e6708603193635bc130870d0e16028443d884f10b62c9c65d9241072e0fd4007843080e31af40c786030cea374c67e8d8b00e233bc67086bd031e329c35d80a110f60cf418f829a867b186c301861f014221ec42785b1041632ec1cb885b0bee0e7218fc5ad156501c63018d8b0d7a063c35d831f0ca6186c6768bf7014221ec427807102e90c7e67292af15ad0c160ef832e85bb1aec10e86bd067e3584000805702ae00d4126801316023f1c56d426d84da2d7c898406f8a6201ba166c6490d150a2e18c8de881ef2194381889d045d011e2dc804680bf1ad438187dd10ca22743f086c70b1e017c9e2933306a20c6c89484a701ee197432d8149045909fe23e853109e2263a0d7c0d105020b720c7c6e123aa005c04a817b82520d0c0f2868118f101f603e807f239505be1838f4a812b06bc04a8017024102560c7861702d6005c370827b0c9a09cc46180791cc20aac980860d1652023e19d8f531c2e3304000407980f2023c04a817b02be056c0b741af835e005c37081dba5ba008a0dbcb6f01c632820d7d1d50402028443d882727d606bc301819920cd06be37c86910dee551ca96947914450666370829b192251a4813418f802e0f520b6c7210df609fa097c01b02d1016672c814b00b2066204fc16d17b9019637c828a80530874097401780ca027c01480170029006610082cc802f006403286e1067e005a070c72508ba1c8a04fc49b00c900a63708065090200668ea806501c206bc04f802900320c149a2409f835e01949b3809f03ae3c640ed8c4112e24d6a04fc1af00ca3c64745872f031e0c7c04f41af811a0192070c06500560232032c8b70e5e03840d786d520c2234439186672a2606dc03241af81c21b8439791d502d202bc76b8ae105d50386aa985592a4a156c4c1872f06f222dc36b8c1f11c203841da8c290dc206bc5a742eb955e01ac1758ca085f751d417d431f85920de2134c0130dc201ac0858aaf04d228c218cd12720a50b363019074845f4f1479f844906a20be43fd87dd0e9e0d941b394292002036c0d0822e830708040c142c58df247220f1c0df0876078a0c1c21503050a3e050887b0c061acc4328b3f0df23332123c70106d20d94147819f048d05a639786d72aa6544c45b8015183e156c032c16928c6)) (q (ReplayFast.packedGroup 6 0x201c40787ff0eba0e841088068810701046cc8d9707a20304386870b01020fbc219407180821aec1338327043a3644682827b0655019e01b870d0e16019c02080710d76357c12d817480ef10546ca407184ba015a033c771064e494202bc6bb02e900de01b86bb0ac2549404180410e160f9402b806700ee11441678071055a0a9c07280ad019101c61f2805700ce01c401b85f30d3e1a7435186a1021a38249d28edf016e3eac35d81e1004502de02087050d7616141bc8022815b1a844bc8faa80ef0f9401b85f30d3e1a7435d807680cf0f9401b85f30d3e1a7435d806700ef179c570406787ca015c167806680e349d401b4057806e17cc34f869d0d76015a033c44f2a4a1a8c49c92130d76010438283792a4a020c38580c901ca0ab4011406184ae246201bc0370b72010434f869d00c2019c1e383e507d60fc42f68dc328b236f46cc82cf06fa095c06b91f90ea61d6c40287cf0766406c2228dc91ba201fc49c80771ab1019e9768dab00821c1435d806706f20d0a033c6bb0d7a1614274406181061aec4f48d6e806f02b401b930b1b6e374423980411b32020c6b78257056a16146ac8061254213146e48d3d08820692030cd59010635bc01d8dc300c201c201bc7050d3a02b439280830e1a1aec3858037024e1e4403383c70c1a01046cc8d6f1b6e37446e980d704ae00ec15a81ad089208ca033c0ad0106010435d84790c16032c0728d991ade36dc6e88d0f1ba600ec15a81ad0502433201bc0ad0106010435d8435089a11bc060860b00ce36646b78db71ba200dc0688281056a06b485840ad810601040568089261636f46cc8d6f01ae095c05b8fd9078e01a43aa87610a76343c2098dc907ca0ccc6e140b7a616020c6b78db7015a02246ac84bd00e101de0208d991b6e0d8c15a86a31d2e06bc6c58d0f0596039403b834880e3067c0208d99056a095c06b8dc300e201a4119875b088e10fc3e78dd31b923a5c74a8d8a815b1aec7e680ad07da182a056c083008236646b78db71b86035c12b803b00c23f641e38069083e1d5468787610a75018601d80411b32095c15a8d59033e018421f840d1b9101860208d9901ae0184146408381aa020c2f980d30d3e1a7405b80ad017e03842f6911901de344a070d275010502fe0698083016e03841e380be815b54942f980410d3e1a7438286bb0d7a2b8405694590bda047c228823f068653f419880c8817f010408380bf1b21041e35d833f02621aec3018a370296041c02086bb1a46346c9108753100a3a7c2dc8ae0820f1a743519119066902de041928f01c1020e07083e501c20f1c06980410e1a1c1438581071b3236f46e1803d06fa020c2df81391a7a03bc6c380b70eaa426a077c0410e1607dc1918fab01d33ad410e40b78082366406b8dc30e1a1a7c34e86bb0d7a17b46c382511df2374c05b8d8b23321cec18980ef22fa2d2caca81de816f114435d86bd0f2203a40c78d59029e28da041c0411b32035c35e9119016e04a46c392d304f605ac84d80ef0eaa1cec3b08d8b01060a5c68741398082366406b814b15d21d4c3bc8139062604ea09cc11f02723adc6c34139829601046cc80d715d21d4c3bc80f1240a36da08fc69f0d3a516440985ec820f0fc4070c0c125da01c406992ed00821a74382870b089a03846cc80d7043a0d7413d83c50b7212f42628dd11a7a06ac08385e31b0e094408f84411b92104c15487251251047e15981b3232e061a083c1ab0082366406b870d0d3e1a74382870b1ba617a415b8449223208242df8feb02961092070c6bb0ac1035602a80410e160874110841f009d034e35d80d313d236aa069c0411b1a02fe12e803e811300f401d8d6480cf019c20f807182e60f4c08f40679a1e0f4c68640618e1a1c143858d59029e05342df81071a79015e2f68ae0808301c402085b90d3a1a8c35d86bd01120c4c02b806102860cb41b580bf098a130430a83c707de0fc406980d500ce08d401d8d7f1b0a35f46c18f8b088a485453d814f1a06564c68c40d39a8e354c6a78d571aaa354415f81ad088a036474f880f0435019e05f807101121a8c02b869d065a1aec0208061098a18541f883ef078e13041b585b90e0a019c5fd821c819f160c68540679aba35b46b38d631aca35ac22282bf00ce3a7a05fc0570d3a0184020869f098a17b2033c80f04f1018602b808900821a8c42a4057811201c41b080410b721a8c02b85d30bb2018403380cf017e354c6ad8d2b1a9e0b0c0d492ed078e0fbc1f88d511aaa036415240bf8d761af406a814f029a344c69c8d3f1a6a04a422382c3033e05ac0f88203212e1e7c1db81d3078e4622033c0570d76185404480710646010402b85d91b42174c6d78d9d06260d842dc83c728f6202c3f68867098236a2030c0570be60104044823d058e089c16886bb00ce0c8c0a2814313da00fc05f8213006a232403082710c29019e02b85f3044e0b4435d8067017f28dc01f90d10141019e35180710112033c03380be819f0dac94240bf8082015c2ec85d301120c4c2dc86bb1aa6356c6958d4f035218541e3823680cf010402b85d90ba61aec06a80671a7234fc2238d35033e0b0c30a83c71d79019e06a803b00ae022418986bb033a04f47f587591cfa019a02bc089044e0c4c038836105a21aec35e80bf06d60c8c02b8db71ab2) (q (ReplayFast.packedGroup 6 0x1bd435c80250faa2194a149333008a043c08981bd00a60d9414192ad13b1014e0e681bf05f21fdc3f987f90fc63ec4424831b20024f147c282c1044901169998113285201141a886c905f2228c3b783670a6e07d43fb87e30636014c23f82f50b4e2882052cb590232323a04ac351192e287c5db81190fa61f540108fb10fea4f1479f836506ce0b040d0844901b602aa03bc07719960094052802b01290296012807719960294050887b10b6213c3018ccd0d8233140dc8cbe80ef2f540528025002a2dec0128077041e074203bcccb00ee0294050887b0faa31345bd83110abe5694359950110ca22143fd87c1004a05ac26a8c8f023204740c08246814b02946658049197d02960ed8077997e332c0578077199632fc050887b10b6213c3018017199a1b0401281b9198901de6658017199a01dc5ea400f802a349460b8301255e4e74840800f02be135424e40898112088c1808347069209d40ad80c8811311bc475406383ae4f0a012c02500c6332a041c39b018100965ea802502cd01a627380c0804b1354012406389ba009202fc05f01ed00960928063154200946268bd527422892031cc1b00c62dec0128c4d196a2a840e38bd500d2332c01f820f219e1fd43ea84d90622046c647406380c6030403484df1995018e0ec8063144901a6034818f000605f2034c60302f2007401286e10e6e2a84034828f0c861c44035852902fd01a600e850d0f7500965ea802500d2332c00b8ccd00ef2dec3428cbe80e300747dd402580ee0094001807080ef01a40358cca80e301a40b38cca80d30ae401240618dae30a2012c0611996009465f406784260ac2030ca2500af137c020c0c100c600fa01dc2772a81009e189802518ae0c4c37080570b7201040c7803b09aa135c305802680830c4c012804119d9015e020805710d20c4c1ea864b00ae17cc18983d501522ca202bc05706260f54a49820b0dc213fc01140578d8a0c4c01286e3110a1fec02083d500ae2fac5f183690dd629c202bc313008200945f5818f15b60b6400d8b3c8083018418983d5004a010402b86e115c2232c52e406186a238ea02bc4770fee21f47d6404180820d4418983d50d8a1b8c4378899110a1fec1b282b70892185c9ac81a101b6197c02ac7f10435010602a8313004a0d442dc86c50dc22b840ea8aaf0dc621bc44c822b10f2196c60c87df0342070409b8927062e421c02040558b721b143708ae10e95010617f8218807716e4594403785ae302a00ec6bb02ea0154030803b006e019c02b870b0082087475a801d05523afc2dc86bb0d7a2cec12e82511b06361c6ba861500d20bbc68c814b1a5e0fbc1f484c11afa35fc6bd8d85087215c40d68ef280d30f1c6c385b900d235f494d8753100a15c41df8d7e80d31af46ea84151afe360404d9121025a203c0348d1880af0154020803b00c200dc35d8d971b1235dc6c682551b32185402b83ef1b2101a63ae8ae880af16e402086bb077e364c2b8880d20a20cfc1898e8c80ab00ec01b80410d7601a410e81f921ba09ec110805500ae01c46cb8d771a0a364412a920107ae366456980c107d2364a038c05700d207e41108055043a09ec86e803b006e1aec12e82511b06340c6be8d872402185456983e91afd01a635d803b02ea019e033825704a23572033c0411abe09346bb40618076010435d860d15c236646c3825102e900ee02086bb0e1600ec3068ae1260e366403080671ade0a9c12b8aca80cf010438581f701d1018613d821d008236646b7827d1b15010e14d803f007b2744878403b80ce01a4038803b008600dc030803c80e300dc35d83c70c2a46a2030c21d0b7201842e98dcd1b8635bc12b8b1280c3030434f869d07de179a01ec6bb00d200ec10e804300ce16e401b80610ba6185401e83c700ee3702030d1a907e6030201ec0890b721a7c34e86bb0bce18541e3803d1b8a36fc6b985712292018201ec03f04ae359c01e8d6480d3010c03380370bb2178c6e68dd3007e095c6d58d6f209203bc6db80831a7900f62b89097103e2ef201dc04300ce00dc35d803b1b82370c2e986151b8a0f1c01f82571b42359c0778db3010634e201dc04300ce16e401b80410e1600f42e98dcd235203041f98267055a35bc20a803b00c201c46e4403d84f6010c2dc80370d3e1a7435d85e70c2a0f1c0348077014a36fc01e8571100e203c3b0875d2402018468883271ae5029621c8041006e2cec02185b90e1a1c1435d870b053600fc12b80ad1ac2367c1939119242a341c052832e815b09ec35d833f08720c8c0568d2d1a6e0c9c88c92151a02344c052c115014902b60418d631b620c9c067408383520a2203bc04116761aec6e78dbb056e0a946d2833f064636d40d48d3a80d301043858267055a0a9c20a80691ad6371c01d901100c101a60348d731b9600ec0308071a2924482034cfab056e00fc12b8d691ac23dd41918d63035234b2021c0670b7200dc020870b1b32365c2ec85d301b2364c6cd83d100e2020c6828043054e3eac6c683231b1e34c416181a9054a3dd403b8d908087010401b85b900ce36642ec8d930ba6366c6cb80831a0a01c46af869f0e1601a40568d91082a365431c91211c12201c6c4909f008502b606c8571212e207c1e44069808200ec01b8d971b260f4406080d90b720fbc6c8837d0ae2) (ReplayFast.packedGroup 6 0x24e009800309ae009a036c01900261b84557806d28ba0a6a036c019002604ec00980270c0642f443d86e118560a6c00987d509ae02a200cc603002601b404990bd10f620cc00c80b701a24e749f58153004a334c44b813a81a301b40078018816f01a4007401980da1b842408013004e005c71180b709ae006205bc01319ca004c3018093217a220442b806d002e00fc37080b7004a042c2cb8ce102c602144b4838706b60d2c356892904821b2a05bc01319a6004c0138603012642f443d801301c619ca049c017002633b2036c6e1004601b401283d5014221ec009813b0a22069a00bc18f0dc2005c00d802280f71d1c012401382fa004c0c080f50182028443d8603031e1acc0cc936309962192024c52900f62102009c0490026000c049407b8c9e15e413780b71e9e0394075807a816f0e9409e409381a201ac301870118ea082c286818101ea030405088850ff621ec41387d5109e004c32780b7072e16bc34b830d021e024c090928d255a0094acb81768243028443d818100d6034499786fd0241024e100850d00260304327884105f60ab48bd818908061254049826b1e3a150205bc0130402034403580490c061c0463a820b06024d4c0c080f50182028443d88270c9e4abc137826b030e210415680990126062424b80b70a810626012959705a5061e009864f052603940f540d180d60124301870118ea082c99783010026028443d885b109e32ec1cb817d068e143410087010b2217dc327935304c209bc135924107ea45dc21880d1026a02642858af28303012496e801282ff14a45f28c6082fb004c001804882432c0c2d68a4c81eb135c0358049014221ec009864f0242026c18080f5021e4f9c1058fe9273a05e6296815f0c5503d618084d70a5a4d1404d80a1110a1fec43d88330c9e4ab40ca928d02a6056c01280f501ce03640bb894703d248f4238884681eb056c0af809b0c9e4d6c02780f482ef06f416880d906d23112090c4d7065201ac050887b27ce084c0ec801281c7143c0d3401381c6048400980a110f6213c30189d11e8a00145cb41758a0600920b9c91f0049059e0c78cec82bb309c5f18c55045e338a0a6ca5114e902f637a80bd0c3a3e0a0a5c149050e538a0a4c701050a4e3c3cc879b20261fe418881ed06d100e60af827302ee092431e80390b323e4a0a3c079099904fe327852926a60c0404d8095003a04f61d581328277000c650413983e626a206bc6c9042617e4115859d203e097c15b865b06ae035c0d841378312009200ec01d063104b600e848c824f00740d14125803a2c2a091c01d1895047e00e866e823b00748c64117803a4f32089c01d121d043600e87ee820f00743b540fd803a20e207dc01d0f7503de00e8b0e81e3007474340ef803a49ba076c01d274d03a600e894c81cb007411440e1803a48fa06cc01d23d9035600e8ff281a700740fe40d1803a15ba067c01d0aed032e00e86b0817f2ab4ab180fc816f05941a440af803a1cdc38840ad9482337204ac01d06020054388809b0e6e1b649f5828a80bb14e4571404b809601744aa405f8a3e0092022c049004f30ac04a8045004e017c0158b8e812b01140914077803a52348cd406788920af202fc04500d6063c05588790fbe21ec3ea83d500be019c04a827b015a01dc6058fbf188902b605588850ff621e43ef8fb110f61f544fb900514023cfca14953d08ee0acc1258258812b063c03386c10dea02ac43d87d500be05ac44287fb10f23ec404a89f7200a28544ee8a011e7e50a41b28719241e068414182db05aa112433f82bc812b063c05588850ff621e43ef887b0faa0f5403b8c4518160c6c9ac8149266501de0c780ab10f61f5408b8bb7053a2dca033c18f012901160338077015a004c00b8045012b30bc5198fc7194501160098017015621ec3ea805f0dea1b0402289f7142a38c40878bd9295e080428881dd1e120092022c6c1012a00943738044812b004c00b80ab10f61f5402f80af03ba02546058fd11c61025608c809480bf2a5402f933314ae4eb2057c017002602ac43d8201022e06da056c4d50dc2042c060801300ce02b401280af19a6005c00980ab10f2220c4248fb110f620cc43e86b3058a33b4287853117fe43b4752929706ae0d547c2846504f2082440c878f23023d6c279861909060fea057c017002602ac6448e31004a004ca588c1d2a0a14c434c82f7161902b626a80770eca09a2055d26b214d02a665084bf155d00de53e8c0b006e3d1a04ac6e11c62042a03bc07704d102260b1802480ef01a4370802b09d101a639a807080cf004c5f3405f97864ccc605404580263282012c04500ee137400e802502ba01da022cc4d008a2f52029c6f50d72017a022ccbf144a014c0e58045024a08540528c1b008a09ec01280530abe019c35c8a25024a1bd4166864900d21f4400a40698abe1bd4100943915f9019e0228a25197e014c0e58cc310120d840764053997e01145128077042a32d40298c8f056201a2022c095197e32d401f8a25012a2dec012802b0402049402283612a461bd41098c8f1836046433b806722aa190c32280c1072e022466240a585f20d443eb409589ba01da029c4e300ed011610082f906a202540528a13008a1f843fa889d063640041b283671e7e0acc29a822d01f603c4912404586a2)))) (q (q (ReplayFast.packedGroup 6 0x5549a980670c2e193c04d852d0076025409f8271003a03dc01882fa809302240e081f0805f00bc24d8038805f01bc130826b005e0a541488293006300e408b9525035e019c30b80490dae0804018840f0e5100c607680311bb205e4084403181ce0c82017c06f04de09aca9280670c2e00e4327809b108200c436b804d00ea156401788e0809b14b404d864f04de54946ec804d068a0074099402f927208c49a1802f014d01d654388410076026c135952500ea056c4d3923a80eb14b41a481950d520c243948981122238e2018c52d0c9e09bc135952501120d246ec9545061208c4190803080df4d6c3279541218600e41a386ad0d521abc1a5806700de0cec8af8c07219603c408489cd001901be30b82c90e520cec36581a515c2183472a946502c1019e01c827b02d601f432688c3028e4b74139807915c20614306931900ea023a031c053053500e603184d5007249341a3826104d606bc03180670112024c03e815b2a4a01bc28880b280df164435a920307ea04d40dd403980ce022401c847d016500e6031829b00ce0d1418082f70112054c03481af00de20d444f80bb00fa193401c8cdb07ea194491e80ef188a4f140ae40bb8d6a19142c8857904161be418587430fa6144434d80ef0d920572037c29b00ce0d1417b90130616082c2bc406780c6135403780632a4a149c0d7864f01363764067819527c207ac9a1810f072e3d0c4cd83f512c2053493f826100fa490442e8829054202ca018c067004a071c018406f8176018e03780890c9e026c07e87371dd6188c031406f80de041a064ca49034901be01580f50166143c037408583960092031c52d0136018c0448dd9010a245c19080c903ba040a0e5c1cb039a282a081c0890382078205dc0ed013614b43278089032a37642bd80cf004a040c7a740b5818a02d405d888e81c306e439a80e1023a01f20fbc0ff155903860dc80e10c86003c0d78e430b2201ac485829a83eb05dcab141f3818239b2007c4d5001e13740c4400f80d213740078480822b03ac08a80e280ff03fc03f419f837e05d2068c1af04260a6a03fc0d1033e01fa0f8c1b7013a0092060c3cd018107be1e880c083db17fc06041e98c0a03020f3c3d901810096282802483c3141c01241df8a1200920eec3ff0049076e203802482cb059401241d9881200920eac4030049074e2a2802483a313e401241cd8a9e00920e5c5530049071e24a80248383148401241bf8a3a00920dcc51b004906de24780248093135c024400f800a003a0d9d1d504a506c6326826c825f13540974169a3aa05a2028c05103cd05fe2458b7e82ab54cc0aa41398ea20092086d4d71bd503fe08684d501fd0436059851902c503fe083851702c5039612a8e4c81a704a409c8e6a800f034c003409d8aa2009203fc0d12ac6039201dc64f021900ce01d807f01321054019817f01fe02720a6c3090699052e0e3814a8027004c0a641af802633aa05fc013017d06b60098c6e815b004c0564029802600a204fc013013d0036009800c8353004c51b41a780260dba0cdc013033506960098cf08347004c242419f8026278a0cec0131a5106660098e34831f004c5414189802627ba0c3c0130639060600987b482fb004c67c4177802653fa0b8c0131345059e0098c5c82c7004c55b415d8026304209ec013163504ee0098b308243004c5c4410b80262e82083c01319b903d60098cfa81df004c65740eb80262fe2072c01316a5038e0098aba81a3004c5a140cb802629d205bc013160d02ce0098caa81574cd408a86be8153406457b40a180260e7467540938026415a03ec01319e901b60098c3680d7004c5ce4067922a0092022c489004900de18080ca804f036c15b8066802f149408e4013806e004c26b818e802701f4370809300261834022806b05da08740138017007e041c1b6936880d701f404980450dc21834009803f043a0cfc12740459f5655041224013802e09cc013807d00264d6c173858a80271b8403e8ae10026216443c8fb1110a183400b864d0126061401f833b02ba3e546154037802e011496e806c804f004c050802709ae02a4035807d0dc22b8446380368153004c050802709ae05c2050c01725ba01ac03e803f002602a405085fd1556517464e40a1814202a626b806d80da011203ec0a90dc2008c00b8019016e02aa00cc59900fa02cc0618018816f004c049802709ae005c32580b7031e02a42cc823b080e134411c851f204245ac36d80ee8157005c068864b016e004c0498027002e135c0c780250c9602ac43d8883104e20cc4248ced19a609fc65040d18026024c01384d7002e166401d824126a217cc17540b78a4a0382054c0170b3209249d880130126009c20280a905ca258492640a9802e02a49d886e1016e03b404d87bd0e6d02de00b8a3b004a16640098093004e135c4658651015200ec05b93510be62ac470f853119a502de2cc8fab048219ac48e40a99186005a049c3010125028600982ea8127005c926806d802e1b840028022803309d43194017802e00640098aae802f02a4049806d002e0282054c06d0c06024ca698b3e8127145c049801309aa334a050c0a110fa004c71186b309f61d0a049c6030026024c05480b7167e059a05bc0190026146455740a980263282049d4d300db01b4049801302cd) (q (ReplayFast.packedGroup 6 0x4e004800702f6018419f8005860209ec15c8039273a4abc002801b0dba000c00982990032035499091bf0e5e40f40e88127206217740ac401380d209ec15c803903664d4c008800500060a6c0d481af002e0344009813b027a0abc05b401b85724abc13580050606060433a827b00724e749a983010036007c00186df031204a473b8265004600440db811e80370ae4957827b00724e74180801b260e008e36f8159066a06d4818401b85724abc1358005060609bc9a9822100210066105802f0536005e049818902fa07da008c01102ca0d2435780170372074c01240178022059405883490d5e030c02f80848023003400882e704d645ea008c00d00160044357800d00be005c0ea81df02ea0d1495d81ca802f017c07d864f06121abc4b080f90132260c15581dd068a077a008c0f5249a06bc14d802f02c601f437a8645000602cc0cb803e801b004496e802f0022005c139805b19b60d1c1a586310032133473081010036039c19d8b4b0019006e73081b105e5006613984a2802f09cc32680b9249a1ab4184863f0696006400b80b1011640c40ec896080331ab418386af099a39840d882f30162014411040178c9a10140194011812605f403e81af0d6a00bc07f827b02c6059c438874310be404c414801105360444001819d016604345569411020e085c1cb80830732193c2398525151210a2008c093005e03fc0d7816701ea018c036400b80d2001e0048011053603fc001819d00d6058c03682f9000e059c00b8107031e519c0a5814901ea1be402f800a802f059c00180b3002e03d49d081a8802f073c09b4007800e1cd400b8018800f041c008806d00060a6c0ce80ff2666404c0cc86b92ac60b1437a800701e90066008806d00060a6c0ce80ff02d205f40fa4011853603fc00186df0602008c002939d054601cc0a981a903120cd40a18145206203840b18177041a041a005c0030166499437c86f7036e02740ba81db00f9001e04e95528007136426b85610006002c0158011111a12aa001c4d900060cfc25984d90032003400884af090e131c003401989b2000c0d7800b0032135c00d802b072e135414d80110c9e12bc0d4820b11ce21143c284b306c209ec0de8c4f01b200a40988b4b098205440b9809f252e0452014c2e301ba2e1406f82b500da03d405682e106ae1f3c0f140198086002a008c0190062135426c800b005603fc14d801108c2000c294864f0352061c0b1806d020e03d4014933505f21bd404087db1fc610bc42480930eee076a005c4d909ae000c30a800a80871364021401989b20064021c01b0c9e135429480ae8033000c26c81af00ca13541a081e5031e068c76c40118006006426c834100ca14a400881af09ae1354535818f0092353476c801b008501261a081af14d61cdc0c780fb1a9a3b64021c1990085006603280110092193c20e80190955012603289b70022135c001804d09aa12ac71c8c4f20b2006426c81a90a52135c07d804900960ab2024c36d0c2a3aa200cc10f09b206bc00181990062006402486f50d1e242c075404981fe0122026c4d50022103420f839709b206a403280ff0a52135c0018487009a37bc15680670dea1be4036819f03be02740a980e3035a02ac075404d89ae00440328c4f1c7213640d48003089e11442ea833f0c2a01347788f8f1f221c540d6406781fe06bc0cc80431fcd019626c8008809b3b9c9cf814f20b239a2008c4d90022034401f401189ae13640084049833202fc14d404381fe06a435a889100fe212410a8bdd2046032a018c72f0a520474097402980da041c25d8162803b558c036401982161bd403f40118c2a3c8a001c4d9273a13540838003033206bc24381530536068c00881bf10a206a43cc81fb002b00240b14011835e000c00a81a302a61354083806b0332121c28786f9053600445bb852f0e12504a00ac15309aa041c0018199035e03d400a85310a1e0a6c0d18010802b03d437a800300d606bc24381bf05362ddc00480fe80231be435c8703061e0192004c031009200bc046800915c21834005c33f00510026024802f011a14b410f801d169654940d4801500320024005833f043a010c00840498092044c0184049805e192c050404582da069201cc02f00d5007600e802f007203149ce80150692098c35786a90d5a02d48a28638807300bc2008014803b00bc00a80392a4a002c0c9801d082605bc20a83490612025a00ec0392a4a002c0c88595005e0074a92801506921ab418489610f2605fc09540399c8e0d2a005c1d700150076024802f0332045c08386f9003a02cc14d8677035100c60178022803b00740178117002a42e401892690daa376c654829b005e06640d78015007201140838215058a404ca14806c808b00bc0cc80150b3200e437c95230a56048428780bf021e31b4243841106120d147a1838501d100c6017806b053642e400e81af042a00c201cd5230a56022402281df02de23f40ec8132806314ac01786d7090e135c1a080770146182c78d401d805e045c9579353003a005413b939d02be1b641808b8b0259007608b802f006220dc00a852d26a60c040e4866d255e18d408b8e470db2024400e93430862258c4c0854a806300bc9ce808902a614bc0cc81ff016500be01c802f255e09bc1358261273a057c18081c90db2) (ReplayFast.packedGroup 5 0x1a02009c00509ce07a2008c4e70009003e1e2800327c1003600380408017001401f84df0049002600083290011000600284df001e001400880150006004c0008329001a00fc19b8069117e017c0e78c2113f630ac0f4800a802b00fc00981411375003e0018025007d003601f8011007a00340f3800500020874001801302521bc40088d711cae003c54a8183135500360028001043a000c0098129066e1bc4008801500364f6c0068e5701e62a5417e89aa801b00140008003002604a401f83370652003412e90c31c9d006e001801302520ca47294015800a004c00083370022055c00a901714790056008800300b90006002801b0002004c001812900c21ccc36884dd09be1bcc64b8015028223cc5228b09038639047f88cb10056004c0018129004600a2015c0050026000c09481c31c82062c1f189391ce5005600287330002000c011803f142e0ae402389f28003001426f803f00260004008811b1435000600287330da21bcc26e8013000604a40118011028200540c582b905be00041268251135e39942f08c9503e500560028013000604a401187330da21bcc08280151cd612e48ec8dd5018e394409180cc8053041400a91d901a5008e0028023005213746694029800a00a40018013065204a401f86090022084c0418e51170239aa014c005000600fc30480248047001401f86cf0be61824001801b004600960a08a188047000c2af82010022007400fc1411461007604182068037000c0098328803313740024017808227b200ac1ef1cd9004e00284dd0e6603f2008c00500ae27b2006c25b01c9002e002816b000604a437883370386157c0058e4b1d7e0dac658917d1d9a0162005c0050de2395c0058213010d002e00286f11c960dac860400983ca1a04547400789be00160018005002603d2002c6f501661adc0058201002a041c3f290190e26001c002806d0d920024298847d269e225c05483f502a60bdc55c80bd00f900263898007000a01b4005820101661adc00a86f50e061f7400481710022082c14d818927b9002e005829b000e00240b1816701fe00540ce94c9001a00ec083819b034e44ec168808102a639849ce807d0dee007200ac017035e191403e829b016606640418015038a1782002c0050019005e0d78017016601b401f801901ea0a6c03686c9007e066405981af0c8a01f43248a1d0fb21f4c3db88571f621f7c00d847d00f614bc15d871701ae032200dc03f00da06bc50e87db105a1f4c17c86c901661c0437d86ff0d361694252811903510066322807d0c8604e43dc829b08fa011200bc199035e191496e807c8027004c3968071000d))) (q (ReplayFast.packedGroup 4 0x27b400580170a32046c51c8a310dea16b43fa8003001a00ac005812913da00fc0078011005e00541b482d1193d005e00689ba801f07a400e400b8006002a003c009007e001c0f68003004a003c0878329007e010c016804902820112007c03f03da005c00783971172007a007c5b9007e07b401495830062003c0638047048500c601f81ed006217040a080c1079e28c2018cf2102820bc2012c03f000e07b4001821d05de2e0400d8025005339fc0a08a3101062862012c0ed0651008e01480248013008c004401b8036002200cc009003200c400d80fc806300640174029806a00cc01886ab0d5a00a48384031806200ec25b8036806b12f401d40298012049401c4025804a0022013c0a5279e24ac8d381a1004d00260048019000e00fc001852d006a010402580290c9e1efa01ac05700b200a601481410069016602181bb1e9e0e1466f40579bc60872004c003001100d610e8035009a3c32004c019001100b63d0802c800b2574002400180022e92028c00114a90136000818c80970004535404980021a52023c0011371011600089d2808700044d6404180023ab201ec001272900ee9f6800480733c3c00240338e560012018c6d3000900be00081e480570004502402980020bb2012c0010671008e378800480371bbc00240158002) (q (ReplayFast.packedGroup 2 0x324455640018c9e026c29692ad008606540288001007a3afc02782311875001e0018a31005628640b58007021e003c00c92ac801f000c518802b14322f644f08053042a1454013400786a24ccc01087d30faa3ec43ef87f5278a3cfc18d836506ce001c22482b70356036c14f80550ad2197a005c023001a) (ReplayFast.packedGroup 1 0x240068a310016081401f8001009a0124009801b01f90006001800d146227b4011800b1472001c4fd82050dea193c18080050402000408782ef1fd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36845 : (runProg 6 (evenMask 217) (s36845,get4 s36845 0) p36845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h84 h90 h93 h94 h95 h102 h107 h108 h114 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4832 u76 76) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1900 102),Z5447,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2680,(R Z6936 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨Z1088,Z4965,Z1088,Z1088⟩,⟨(R u57 Z2093 57),(R (R Z5702 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2934 57),Z7153,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4176 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5151 u84 84) u114 114),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2336,Z6034,Z2336,Z2336⟩,⟨(R u62 Z3191 62),Z7486,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z680,Z4642,Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5292 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,Z6426,Z2495,Z2495⟩,⟨Z3428,(R Z7748 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4877 u76 76) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u102 Z1965 102),(R (R Z5491 u56 56) u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2735,Z7017,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),Z3885,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,(R (R Z5033 u56 56) u120 120),Z1118,Z1118⟩,⟨(R Z2159 u44 44),(R (R (R Z5776 u56 56) u114 114) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z2952 121),Z7225,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z473,(R Z4275 u90 90),Z473,Z473⟩,⟨Z1370,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1370,Z1370⟩,⟨(R u126 Z2384 126),(R Z6134 u95 95),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R Z3258 u125 125),Z7550,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4723 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u38 38),Z5312,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2551 121),(R Z6542 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3470,Z7810,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z4906 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z5609,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2771 u125 125),(R Z7072 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4019 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5061 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5827 u114 114),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u57 Z3019 57),Z7276,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z531,Z4338,Z531,Z531⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2429,(R Z6254 u28 28),Z2429,Z2429⟩,⟨Z3322,(R Z7603 u95 95),Z3322,Z3322⟩⟩,⟨⟨Z770,(R (R Z4751 u76 76) u84 84),Z770,Z770⟩,⟨(R u107 Z1805 107),(R Z5375 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2625,Z6634,Z2625,Z2625⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3808,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1023,Z4933,Z1023,Z1023⟩,⟨Z2030,Z5668,Z2030,Z2030⟩,⟨(R Z2849 u56 56),Z7104,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4114,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1206 u56 56),(R (R Z5086 u84 84) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2279 108),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3071,Z7421,Z3071,Z3071⟩⟩,⟨⟨Z632,(R (R Z4502 u56 56) u120 120),Z632,Z632⟩,⟨Z1606,Z5251,Z1606,Z1606⟩,⟨Z2458,(R Z6362 u28 28),Z2458,Z2458⟩,⟨Z3373,(R Z7698 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u108 Z1846 108),(R Z5402 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2657,Z6890,Z2657,Z2657⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R Z4842 u76 76),Z859,Z859⟩,⟨Z1914,Z5466,Z1914,Z1914⟩,⟨Z2700,Z6964,Z2700,Z2700⟩⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,⟨(R Z1097 u30 30),Z4995,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2115 121),Z5761,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),Z7181,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4223,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5156 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2346 u125 125),(R Z6063 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3202 126),Z7496,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z689,(R (R Z4663 u56 56) u120 120),Z689,Z689⟩,⟨(R u65 Z1695 65),Z5296,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2500,Z6450,Z2500,Z2500⟩,⟨Z3441,(R Z7753 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z919,(R Z4882 u76 76),Z919,Z919⟩,⟨(R u102 Z1971 102),(R Z5495 u114 114),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2746,Z7038,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z316 7),(R Z3911 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),Z5040,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 Z2164 108),Z5785,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z2957 121),(R (R Z7248 u28 28) u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4294 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1387,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1387,Z1387⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6166,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R (R Z3263 u95 95) u125 125),(R Z7578 u28 28),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4733 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1751 102),(R (R Z5321 u90 90) u114 114),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2570,(R Z6558 u28 28),Z2570,Z2570⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R Z4914 u84 84),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z5626 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),Z7076,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4028 u76 76) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5069 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2226 107),Z5834,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3031 57),Z7314,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z547,(R (R Z4359 u56 56) u120 120),Z547,Z547⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z5214,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨(R u107 Z2433 107),(R Z6309 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3331,Z7613,Z3331,Z3331⟩⟩,⟨⟨Z776,(R (R Z4761 u76 76) u84 84),Z776,Z776⟩,⟨Z1819,(R Z5380 u90 90),Z1819,Z1819⟩,⟨Z2640,Z6666,Z2640,Z2640⟩,Z3545⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3823,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1049 u29 29),(R Z4937 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5684 u56 56) u120 120),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z2863,(R (R Z7128 u28 28) u95 95),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4127 u84 84) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,(R Z5095 u84 84),Z1222,Z1222⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5859 u114 114),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7445 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z647,(R Z4567 u114 114),Z647,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5270,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),Z6378,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3380,Z7712,Z3380,Z3380⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4792 u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u108 Z1852 108),(R (R Z5406 u90 90) u114 114),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2661,Z6894,Z2661,Z2661⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R Z4848 u76 76),Z877,Z877⟩,⟨(R u102 Z1953 102),Z5471,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6994 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u102 Z288 102),Z3876,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1103,Z5013,Z1103,Z1103⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5766,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2943 57),Z7200,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z446,(R (R Z4242 u56 56) u120 120),Z446,Z446⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z6098,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7520,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4683 u56 56) u114 114) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5301 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6502,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3447,(R Z7768 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u3 3),(R (R (R (R Z4891 u56 56) u76 76) u114 114) u120 120),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u102 Z1975 102),(R (R Z5500 u56 56) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2757,Z7046,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),(R Z3975 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5046 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2175 108),(R Z5817 u114 114),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7255 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z493,(R (R (R Z4302 u56 56) u90 90) u120 120),Z493,Z493⟩,⟨Z1391,(R Z5192 u84 84),Z1391,Z1391⟩,⟨Z2404,Z6190,Z2404,Z2404⟩,⟨(R u126 Z3302 126),(R Z7589 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4739 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5344 u90 90),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2582,(R Z6570 u95 95),Z2582,Z2582⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u4 Z976 4),(R Z4919 u84 84),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u71 Z2013 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2825,(R Z7085 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R Z4046 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R Z5073 u84 84) u90 90),Z1182,Z1182⟩,⟨(R u107 Z2233 107),(R Z5839 u114 114),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7347,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4431,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1560,(R (R Z5219 u56 56) u120 120),Z1560,Z1560⟩,⟨(R u107 Z2439 107),Z6318,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3341,(R Z7645 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z780,(R (R Z4768 u76 76) u90 90),Z780,Z780⟩,⟨(R u4 Z1825 4),(R Z5392 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,Z6702,Z2645,Z2645⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R (R Z4946 u90 90) u114 114),Z1056,Z1056⟩,⟨(R u102 Z2058 102),Z5689,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2868,(R Z7132 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z389 1),(R Z4150 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1232 u120 120),(R Z5120 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2316,(R (R Z5866 u56 56) u120 120),Z2316,Z2316⟩,⟨(R u108 Z3117 108),(R Z7451 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z657,Z4586,Z657,Z657⟩,⟨Z1652,Z5276,Z1652,Z1652⟩,⟨(R u108 Z2485 108),Z6395,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3386,(R (R Z7734 u28 28) u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4798 u76 76) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1861 108),(R Z5413 u90 90),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2665,Z6899,Z2665,Z2665⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z885,(R (R (R Z4865 u56 56) u76 76) u120 120),Z885,Z885⟩,⟨(R u102 Z1960 102),Z5484,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2722,(R Z7003 u95 95),Z2722,Z2722⟩⟩,⟨⟨(R u102 Z292 102),Z3880,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1109,(R (R Z5018 u56 56) u120 120),Z1109,Z1109⟩,⟨Z2136,Z5772,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7213,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,(R Z4254 u90 90),Z456,Z456⟩,⟨(R Z1363 u28 28),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2367 62),Z6118,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3233 u64 64),(R Z7526 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z705,(R (R Z4711 u56 56) u120 120),Z705,Z705⟩,⟨Z1720,Z5308,Z1720,Z1720⟩,⟨(R u121 Z2544 121),Z6526,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3454,(R Z7780 u95 95),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z943 u3 3),(R (R (R Z4902 u56 56) u76 76) u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1984 7),(R (R Z5507 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2766 u125 125),(R Z7058 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4002 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z5055 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5822,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7269,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z4310 u90 90),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5200 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2415,Z6206,Z2415,Z2415⟩,⟨Z3318,(R Z7594 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z749 71),(R Z4746 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2613,Z6602,Z2613,Z2613⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,Z4927,Z983,Z983⟩,⟨(R u71 Z2021 71),(R Z5642 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2840,Z7096,Z2840,Z2840⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4082,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1193,(R (R Z5081 u84 84) u90 90),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5848,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u121 Z3057 121),(R Z7401 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4467,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1574 u29 29),(R Z5241 u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2444 107),Z6342,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3355,(R Z7689 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z794,(R Z4776 u76 76),Z794,Z794⟩,⟨(R u4 Z1834 4),(R (R Z5397 u90 90) u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2649,Z6886,Z2649,Z2649⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3858,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,Z4956,Z1072,Z1072⟩,⟨(R Z2081 u120 120),(R Z5694 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2874 u120 120),(R Z7143 u95 95),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4163 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5134 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2325,Z5871,Z2325,Z2325⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7463,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4628 u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1656 u94 94) u95 95),Z5288,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2489,(R Z6410 u28 28),Z2489,Z2489⟩,⟨Z3422,(R Z7741 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R Z4809 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u38 38),(R Z5417 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2670,Z6920,Z2670,Z2670⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4834 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1902 102),(R (R Z5451 u56 56) u120 120),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2681,Z6939,Z2681,Z2681⟩⟩,⟨⟨Z268,Z3863,Z268,Z268⟩,⟨Z1089,Z4979,Z1089,Z1089⟩,⟨(R u57 Z2100 57),Z5703,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2935 57),Z7155,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5153 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),Z6050,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7490,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z682,Z4646,Z682,Z682⟩,⟨(R u65 Z1689 65),Z5293,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2497 108),Z6430,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3430,(R Z7749 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4879 u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u102 Z1966 102),Z5492,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2740,Z7020,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z306 7),Z3886,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z5034,Z1121,Z1121⟩,⟨(R Z2160 u44 44),(R Z5778 u114 114),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z2953 121),(R Z7238 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,(R Z4282 u90 90),Z484,Z484⟩,⟨Z1375,(R (R Z5181 u84 84) u114 114),Z1375,Z1375⟩,⟨(R u126 Z2386 126),Z6142,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R Z3259 u95 95) u125 125),Z7559,(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4724 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1739 102),(R Z5317 u90 90),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2556 u114 114),(R Z6543 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3471,Z7820,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z4908 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5611 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2772,(R Z7073 u95 95),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z330 71),(R Z4022 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z5063 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z5829 u56 56) u120 120),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u57 Z3020 57),Z7285,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4339,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5206 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2430,Z6266,Z2430,Z2430⟩,⟨Z3323,Z7605,Z3323,Z3323⟩⟩,⟨⟨Z771,(R (R (R Z4752 u76 76) u84 84) u90 90),Z771,Z771⟩,⟨(R u107 Z1808 107),(R (R Z5376 u90 90) u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2629,Z6646,Z2629,Z2629⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3809,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1044 u29 29),(R (R Z4934 u56 56) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2035,(R (R Z5669 u56 56) u120 120),Z2035,Z2035⟩,⟨(R Z2850 u56 56),Z7105,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4116,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u56 56),(R (R Z5087 u84 84) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 Z2280 108),(R Z5856 u114 114),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7427,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),Z4506,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1614,(R (R Z5255 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2463,(R Z6366 u95 95),Z2463,Z2463⟩,⟨Z3375,(R Z7703 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R Z806 u76 76),(R Z4782 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1847,(R (R Z5403 u90 90) u114 114),Z1847,Z1847⟩,⟨Z2658,(R Z6891 u28 28),Z2658,Z2658⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z4845 u76 76),Z864,Z864⟩,⟨Z1923,(R Z5467 u114 114),Z1923,Z1923⟩,⟨(R (R Z2713 u114 114) u120 120),Z6969,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,⟨(R Z1098 u30 30),Z4998,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),(R Z5762 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),(R Z7192 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4226,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5165 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),(R Z6066 u95 95),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3204 126),Z7499,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z691,Z4667,Z691,Z691⟩,⟨(R u65 Z1698 65),Z5297,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2504,Z6486,Z2504,Z2504⟩,⟨Z3443,(R Z7757 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R (R Z4883 u76 76) u114 114),Z926,Z926⟩,⟨(R u102 Z1972 102),(R (R (R Z5496 u56 56) u114 114) u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2749,Z7040,Z2749,Z2749⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3915,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1127 u94 94),(R Z5042 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2166 108),(R (R Z5786 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z2961 121),(R Z7249 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4298 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1388 u95 95),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2393 126),Z6174,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3291 126),Z7581,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4734 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1756 102),(R Z5323 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2576,(R Z6562 u28 28),Z2576,Z2576⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R (R Z4915 u84 84) u114 114),Z971,Z971⟩,⟨(R u71 Z2007 71),Z5628,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7080,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z334,(R (R (R Z4038 u56 56) u76 76) u120 120),Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2228 107),(R (R Z5835 u56 56) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z3033 57),(R Z7322 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4362,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z5215,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2435,(R Z6310 u28 28),Z2435,Z2435⟩,⟨Z3333,Z7616,Z3333,Z3333⟩⟩,⟨⟨Z777,(R (R (R Z4762 u76 76) u84 84) u114 114),Z777,Z777⟩,⟨Z1821,(R Z5381 u90 90),Z1821,Z1821⟩,⟨Z2642,Z6670,Z2642,Z2642⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3824,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u93 Z1051 93),(R Z4942 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5685,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2864,(R Z7129 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z370 71),(R Z4130 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),(R (R Z5096 u84 84) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,(R (R (R Z5860 u56 56) u114 114) u120 120),Z2295,Z2295⟩,⟨(R u108 Z3105 108),(R Z7446 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z652,(R (R Z4578 u56 56) u120 120),Z652,Z652⟩,⟨Z1649,(R Z5271 u114 114),Z1649,Z1649⟩,⟨(R (R Z2479 u44 44) u64 64),Z6382,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3382,Z7713,Z3382,Z3382⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4793 u76 76) u90 90) u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u108 Z1855 108),(R (R Z5407 u90 90) u114 114),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2662,Z6895,Z2662,Z2662⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,(R Z4860 u76 76),Z879,Z879⟩,⟨(R u102 Z1954 102),Z5472,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6995 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u102 Z289 102),Z3877,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1105,Z5014,Z1105,Z1105⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5767,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2944 57),(R Z7205 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z450,(R (R Z4243 u56 56) u120 120),Z450,Z450⟩,⟨Z1341,(R Z5170 u84 84),Z1341,Z1341⟩,⟨(R u62 Z2358 62),Z6102,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3211,Z7521,Z3211,Z3211⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4699 u56 56) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5302 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),Z6506,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3449,(R Z7769 u95 95),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u3 3),(R (R Z4893 u76 76) u114 114),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u102 Z1976 102),(R (R Z5503 u56 56) u120 120),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2758,Z7050,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3978 u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R Z5048 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2177 108),Z5819,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7258 u95 95),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z496,(R (R (R Z4303 u56 56) u90 90) u120 120),Z496,Z496⟩,⟨(R Z1392 u95 95),(R Z5193 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2405,(R Z6194 u28 28),Z2405,Z2405⟩,⟨(R u126 Z3303 126),(R Z7590 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4743 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1788 u3 3),(R (R Z5346 u90 90) u114 114),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2584,(R Z6574 u95 95),Z2584,Z2584⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,(R Z4920 u84 84),Z977,Z977⟩,⟨(R u71 Z2016 71),Z5636,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,Z7087,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z338 7),(R Z4058 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1183,(R (R Z5075 u84 84) u90 90),Z1183,Z1183⟩,⟨(R u107 Z2241 107),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 Z3048 121),(R Z7355 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4439,Z599,Z599⟩,⟨Z1563,Z5220,Z1563,Z1563⟩,⟨(R u107 Z2440 107),Z6322,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3351,(R Z7650 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z782,(R Z4771 u76 76),Z782,Z782⟩,⟨(R u4 Z1828 4),(R Z5393 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2646,Z6710,Z2646,Z2646⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1058 93),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z2067 102),(R (R Z5690 u56 56) u120 120),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2869,(R Z7134 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),(R Z4152 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5121 u84 84) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2318,(R (R Z5867 u56 56) u120 120),Z2318,Z2318⟩,⟨Z3119,(R Z7454 u95 95),Z3119,Z3119⟩⟩,⟨⟨Z663,Z4587,Z663,Z663⟩,⟨(R (R Z1653 u94 94) u95 95),Z5285,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u108 Z2486 108),Z6398,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3388,(R (R Z7735 u28 28) u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),(R Z4803 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1867 u68 68),(R Z5414 u90 90),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2666,Z6900,Z2666,Z2666⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4866 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1961 102),(R (R Z5485 u56 56) u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2723,(R Z7007 u95 95),Z2723,Z2723⟩⟩,⟨⟨(R u102 Z293 102),Z3881,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1112,Z5019,Z1112,Z1112⟩,⟨Z2141,Z5773,Z2141,Z2141⟩,⟨(R u57 Z2948 57),(R Z7217 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z459,(R Z4263 u90 90),Z459,Z459⟩,⟨(R Z1364 u28 28),(R Z5176 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z6126,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3234 u64 64),(R Z7529 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4714,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,Z5309,Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6530,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3456,(R Z7789 u95 95),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,(R Z4903 u76 76),Z956,Z956⟩,⟨(R u7 Z1986 7),Z5594,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2767 u125 125),Z7069,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4010 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z5056,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5823 u114 114),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7272,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R Z4312 u90 90),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5201 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2423 u43 43),Z6214,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3319,(R Z7595 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u107 Z1793 107),(R Z5361 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2619,Z6610,Z2619,Z2619⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z986 4),Z4929,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u71 Z2022 71),(R (R Z5647 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2842,(R Z7097 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z342 7),Z4083,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1196,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1196,Z1196⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5849,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7404,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4474,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1575 u29 29),(R (R Z5244 u56 56) u120 120),(R Z1575 u29 29),(R Z1575 u29 29)⟩,⟨(R u107 Z2446 107),Z6346,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3357,(R Z7690 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z798,(R Z4777 u76 76),Z798,Z798⟩,⟨(R u4 Z1837 4),(R Z5399 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2651,Z6887,Z2651,Z2651⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3859,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z4959,Z1076,Z1076⟩,⟨Z2083,(R (R (R Z5695 u56 56) u114 114) u120 120),Z2083,Z2083⟩,⟨(R Z2875 u120 120),Z7147,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4167 u84 84) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2330,(R (R Z5872 u56 56) u120 120),Z2330,Z2330⟩,⟨(R u62 Z3181 62),Z7469,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4638 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,(R (R Z5289 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2490,(R Z6414 u95 95),Z2490,Z2490⟩,⟨Z3424,(R Z7743 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u38 38),(R Z5437 u114 114),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2674,(R Z6922 u28 28),Z2674,Z2674⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1903 102),Z5453,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2682,Z6940,Z2682,Z2682⟩⟩,⟨⟨(R Z269 u38 38),Z3864,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1092,(R Z4985 u114 114),Z1092,Z1092⟩,⟨(R u57 Z2102 57),(R (R Z5705 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2936 57),Z7156,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),Z6058,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3200 126),(R Z7491 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z683,Z4647,Z683,Z683⟩,⟨(R u65 Z1692 65),Z5294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2498 108),Z6438,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3433,(R Z7751 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z4880 u56 56) u76 76) u120 120),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u102 Z1968 102),Z5493,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2741,Z7024,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z314 7),(R Z3895 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),(R Z5036 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2161,(R (R Z5780 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u121 Z2955 121),Z7241,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4283 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,(R (R Z5182 u84 84) u114 114),Z1376,Z1376⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6158,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R (R Z3260 u95 95) u125 125),Z7566,(R (R Z3260 u95 95) u125 125),(R (R Z3260 u95 95) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4727 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1743 102),(R Z5319 u90 90),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2566,(R Z6550 u28 28),Z2566,Z2566⟩,⟨Z3472,Z7825,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z4911 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2777 62),Z7074,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4023 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z5065 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z5832 u56 56) u120 120),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u57 Z3022 57),(R Z7297 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4343,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u93 Z1490 93),(R Z5207 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2431,Z6294,Z2431,Z2431⟩,⟨Z3326,Z7607,Z3326,Z3326⟩⟩,⟨⟨Z772,(R (R Z4755 u76 76) u84 84),Z772,Z772⟩,⟨Z1814,(R Z5378 u90 90),Z1814,Z1814⟩,⟨Z2632,Z6650,Z2632,Z2632⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3818,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1046,Z4935,Z1046,Z1046⟩,⟨Z2048,Z5680,Z2048,Z2048⟩,⟨Z2851,(R Z7118 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z364 71),(R Z4123 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1208 u56 56),(R Z5092 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u108 Z2282 108),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7437,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4558,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5257,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6370,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3376,Z7705,Z3376,Z3376⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4784 u76 76) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u108 Z1849 108),(R (R Z5404 u90 90) u114 114),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2659,(R Z6892 u95 95),Z2659,Z2659⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,(R (R (R Z4846 u56 56) u76 76) u120 120),Z873,Z873⟩,⟨(R u102 Z1951 102),Z5469,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6976,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u102 Z286 102),Z3874,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1101 u30 30),(R (R Z4999 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),Z5764,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),Z7194,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,Z4227,Z436,Z436⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5167 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2348,Z6074,Z2348,Z2348⟩,⟨(R u126 Z3205 126),(R Z7512 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z693,Z4671,Z693,Z693⟩,⟨(R u65 Z1700 65),(R Z5299 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z6494 u28 28),Z2507,Z2507⟩,⟨Z3445,(R Z7761 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R (R (R Z4886 u56 56) u76 76) u120 120),Z932,Z932⟩,⟨(R u102 Z1973 102),(R Z5497 u114 114),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2752,(R Z7043 u28 28),Z2752,Z2752⟩⟩,⟨⟨(R u71 Z318 71),Z3935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),(R Z5043 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,(R (R Z5787 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u121 Z2962 121),(R Z7250 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4299 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1389 u95 95),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6178,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u126 Z3293 126),Z7586,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4735 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u114 114),(R (R (R Z5324 u56 56) u90 90) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2579,(R Z6563 u28 28),Z2579,Z2579⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u4 Z973 4),(R Z4917 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u71 Z2010 71),(R (R Z5629 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2807 126),Z7082,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1171 71),(R Z5071 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2230 107),(R (R Z5836 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z3045 121),Z7325,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4366,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5216 u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2437,(R Z6311 u28 28),Z2437,Z2437⟩,⟨Z3337,Z7625,Z3337,Z3337⟩⟩,⟨⟨Z778,(R (R Z4764 u76 76) u84 84),Z778,Z778⟩,⟨(R u4 Z1822 4),(R Z5390 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2643,Z6682,Z2643,Z2643⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3825,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1053,(R Z4944 u90 90),Z1053,Z1053⟩,⟨(R Z2055 u56 56),Z5686,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2865,(R Z7130 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R Z386 u68 68),(R Z4131 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5099 u56 56) u84 84) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2297,(R (R (R Z5861 u56 56) u114 114) u120 120),Z2297,Z2297⟩,⟨(R u108 Z3114 108),(R Z7447 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z653,(R (R Z4579 u56 56) u120 120),Z653,Z653⟩,⟨Z1650,Z5273,Z1650,Z1650⟩,⟨(R (R Z2480 u44 44) u64 64),Z6390,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3384,Z7716,Z3384,Z3384⟩⟩,⟨⟨Z811,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z811,Z811⟩,⟨Z1856,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1856,Z1856⟩,⟨Z2663,Z6896,Z2663,Z2663⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3663,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z882,(R (R Z4862 u76 76) u114 114),Z882,Z882⟩,⟨(R u102 Z1957 102),Z5481,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6996 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨Z1106,(R Z5015 u114 114),Z1106,Z1106⟩,⟨(R u121 Z2126 121),(R Z5768 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),Z7207,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z452,(R (R Z4244 u56 56) u120 120),Z452,Z452⟩,⟨Z1358,(R (R Z5172 u84 84) u114 114),Z1358,Z1358⟩,⟨(R u62 Z2360 62),Z6111,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3231,(R Z7523 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z703 u94 94),Z4702,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,(R (R Z5304 u56 56) u120 120),Z1706,Z1706⟩,⟨(R u57 Z2516 57),Z6510,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3451,(R Z7776 u95 95),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨(R Z941 u3 3),(R (R (R Z4898 u56 56) u76 76) u120 120),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1977,Z5505,Z1977,Z1977⟩,⟨Z2761,Z7051,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3986 u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z5051 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R (R Z5820 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7265,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z499,(R (R (R Z4304 u56 56) u90 90) u120 120),Z499,Z499⟩,⟨(R Z1393 u95 95),(R Z5195 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2409,(R Z6198 u95 95),Z2409,Z2409⟩,⟨(R u126 Z3306 126),(R Z7591 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4744 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1789 u3 3) u43 43),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2585,(R Z6582 u95 95),Z2585,Z2585⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u4 Z980 4),(R Z4921 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u71 Z2018 71),(R Z5638 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2838,Z7090,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4059 u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1184,(R (R Z5078 u84 84) u90 90),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z5844 u56 56) u120 120),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u121 Z3055 121),Z7370,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4458 u56 56) u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1571,Z5221,Z1571,Z1571⟩,⟨Z2441,Z6330,Z2441,Z2441⟩,⟨Z3352,Z7668,Z3352,Z3352⟩⟩,⟨⟨Z783,(R Z4772 u76 76),Z783,Z783⟩,⟨Z1830,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1830,Z1830⟩,⟨Z2647,Z6884,Z2647,Z2647⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1064 93),(R Z4950 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z2069 102),Z5692,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R Z2872 u120 120),(R Z7135 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4159 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2319,(R (R Z5869 u56 56) u120 120),Z2319,Z2319⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7459 u95 95),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z673 u30 30),Z4623,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5286 u114 114),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u108 Z2487 108),Z6402,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3390,(R (R Z7736 u28 28) u95 95),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z825 1),(R Z4805 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1871,Z1871⟩,⟨Z2668,Z6909,Z2668,Z2668⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4867 u76 76),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u102 Z1962 102),(R Z5488 u114 114),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2731,Z7009,Z2731,Z2731⟩⟩,⟨⟨Z294,Z3882,Z294,Z294⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨Z2154,(R Z5774 u114 114),Z2154,Z2154⟩,⟨(R u121 Z2949 121),Z7219,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z460,(R Z4266 u90 90),Z460,Z460⟩,⟨(R Z1366 u28 28),(R (R Z5178 u84 84) u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2380 126),(R Z6130 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3245,Z7541,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z710 7),Z4716,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,(R (R Z5310 u56 56) u120 120),Z1732,Z1732⟩,⟨(R u121 Z2548 121),(R (R Z6534 u28 28) u95 95),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3458,Z7798,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3750,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z958,(R Z4904 u84 84),Z958,Z958⟩,⟨(R u7 Z1987 7),(R (R Z5595 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2769 u125 125),Z7070,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4011 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z5058 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5824 u114 114),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7273,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4322,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5202 u90 90) u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2426 u43 43),Z6226,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3320,(R Z7596 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z758,(R Z4749 u76 76),Z758,Z758⟩,⟨Z1797,(R Z5362 u90 90),Z1797,Z1797⟩,⟨Z2620,Z6622,Z2620,Z2620⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z989 4),Z4930,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u71 Z2023 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2843,Z7100,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z343 7),Z4091,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,(R (R Z5084 u84 84) u90 90),Z1203,Z1203⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z5850 u56 56) u120 120),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u121 Z3059 121),(R Z7413 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z629,Z4486,Z629,Z629⟩,⟨Z1578,Z5248,Z1578,Z1578⟩,⟨Z2451,Z6350,Z2451,Z2451⟩,⟨Z3359,(R Z7691 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z800,(R (R Z4778 u76 76) u114 114),Z800,Z800⟩,⟨(R Z1839 u44 44),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2652,Z6888,Z2652,Z2652⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3860,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z4960 u114 114),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z5696 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2876 u120 120),Z7149,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4170 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R Z5149 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2332,Z5947,Z2332,Z2332⟩,⟨(R u62 Z3182 62),Z7472,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4639 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1663 1),Z5290,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2491 108),Z6418,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3425,(R Z7746 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z847 65),(R Z4812 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,(R (R Z5440 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2675,Z6925,Z2675,Z2675⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4841 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1905 102),Z5465,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2686,(R Z6961 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R Z270 u38 38),Z3866,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1095,(R (R Z4988 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5706 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2938 57),Z7165,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4222,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5155 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2345 u125 125),(R Z6062 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3201 126),Z7494,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z687,(R (R Z4662 u56 56) u120 120),Z687,Z687⟩,⟨(R u65 Z1694 65),(R (R Z5295 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2499 108),Z6442,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3437,(R Z7752 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z4881 u76 76),Z917,Z917⟩,⟨(R u102 Z1969 102),(R Z5494 u114 114),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2744,Z7026,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z315 7),(R Z3903 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),(R (R Z5039 u56 56) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2162 u44 44),(R (R Z5783 u56 56) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z2956 121),Z7246,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4290 u90 90) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1381,(R Z5183 u84 84),Z1381,Z1381⟩,⟨(R u126 Z2390 126),Z6162,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R Z3261 u95 95) u125 125),(R Z7568 u28 28),(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩,⟨⟨(R u7 Z720 7),Z4730,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1749 102),(R Z5320 u90 90),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2567,(R Z6551 u28 28),Z2567,Z2567⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z4913 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z5615,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2781 62),Z7075,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4026 u76 76) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R Z5066 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5833,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u57 Z3029 57),Z7300,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4358 u56 56) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z5212,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨(R u107 Z2432 107),Z6298,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3328,Z7612,Z3328,Z3328⟩⟩,⟨⟨Z774,(R (R Z4758 u76 76) u84 84),Z774,Z774⟩,⟨Z1818,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1818,Z1818⟩,⟨Z2635,Z6654,Z2635,Z2635⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3821,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1047 u29 29),Z4936,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2052 u38 38),Z5683,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2862,Z7126,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4126 u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R Z5094 u84 84),Z1210,Z1210⟩,⟨(R u108 Z2285 108),(R Z5858 u114 114),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7444 u28 28) u95 95),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4559,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5269,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6374,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3378,Z7707,Z3378,Z3378⟩⟩,⟨⟨Z808,(R (R Z4789 u76 76) u90 90),Z808,Z808⟩,⟨Z1850,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),Z1850,Z1850⟩,⟨Z2660,Z6893,Z2660,Z2660⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,(R Z4847 u76 76),Z875,Z875⟩,⟨(R u102 Z1952 102),(R (R Z5470 u56 56) u120 120),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6986,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨(R Z1102 u30 30),Z5000,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5765 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2942 57),Z7195,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z440,Z4239,Z440,Z440⟩,⟨(R Z1312 u28 28),(R Z5168 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2351 62),Z6094,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3207 126),Z7515,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4682 u56 56) u114 114) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R Z6498 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3446,(R Z7766 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R (R Z4890 u76 76) u114 114),Z935,Z935⟩,⟨(R u102 Z1974 102),(R Z5498 u114 114),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2755,Z7045,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z319 71),(R Z3974 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R (R (R Z5044 u56 56) u114 114) u120 120),Z1129,Z1129⟩,⟨(R u108 Z2173 108),Z5788,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z2963 121),(R Z7252 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4300 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1390 u95 95),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2401,Z6182,Z2401,Z2401⟩,⟨(R u126 Z3294 126),(R (R Z7588 u28 28) u95 95),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4736 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,(R Z5326 u90 90),Z1765,Z1765⟩,⟨Z2581,(R Z6566 u28 28),Z2581,Z2581⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,(R (R (R Z4918 u56 56) u84 84) u120 120),Z974,Z974⟩,⟨(R u71 Z2012 71),(R Z5632 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7084,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4042 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5072 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2232 107),Z5837,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3046 121),Z7346,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4422,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z5218,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u107 Z2438 107),(R Z6314 u95 95),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3339,Z7636,Z3339,Z3339⟩⟩,⟨⟨Z779,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z779,Z779⟩,⟨Z1824,(R (R Z5391 u90 90) u114 114),Z1824,Z1824⟩,⟨Z2644,Z6686,Z2644,Z2644⟩,Z3550⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R u93 Z1054 93),(R Z4945 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z2057 102),Z5688,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2866,(R Z7131 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z387,(R Z4142 u84 84),Z387,Z387⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5100 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2310,(R (R Z5863 u56 56) u120 120),Z2310,Z2310⟩,⟨(R u108 Z3116 108),(R Z7448 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z654,Z4582,Z654,Z654⟩,⟨Z1651,(R (R Z5274 u56 56) u120 120),Z1651,Z1651⟩,⟨Z2482,Z6394,Z2482,Z2482⟩,⟨Z3385,Z7732,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4797 u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1858 108),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2664,Z6898,Z2664,Z2664⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,(R Z4863 u76 76),Z884,Z884⟩,⟨(R u102 Z1959 102),(R Z5482 u114 114),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2719,(R Z6999 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u102 Z291 102),Z3879,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,Z5017,Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R (R Z5771 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),Z7208,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z453,Z4250,Z453,Z453⟩,⟨(R Z1362 u28 28),(R Z5174 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2364 62),Z6114,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3232 u64 64),(R Z7524 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4710 u56 56) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1712,(R (R Z5307 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6514,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3452,(R Z7777 u95 95),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z942 u3 3),(R (R (R Z4901 u56 56) u76 76) u120 120),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u7 Z1981 7),(R (R Z5506 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2764,Z7053,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),(R Z3990 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R (R Z5054 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5821,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7267,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4306 u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1427,(R Z5198 u90 90),Z1427,Z1427⟩,⟨Z2411,Z6202,Z2411,Z2411⟩,⟨(R Z3315 u120 120),(R Z7592 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4745 u76 76) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5355 u90 90),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2586,(R Z6594 u95 95),Z2586,Z2586⟩,Z3512⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3789,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u4 Z982 4),Z4922,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u71 Z2019 71),(R (R (R Z5640 u56 56) u114 114) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2839,Z7093,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4071,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1187,(R (R Z5080 u84 84) u90 90),Z1187,Z1187⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z5847 u56 56) u120 120),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7377,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z621,(R (R Z4459 u56 56) u120 120),Z621,Z621⟩,⟨Z1572,Z5239,Z1572,Z1572⟩,⟨Z2443,Z6338,Z2443,Z2443⟩,⟨Z3353,(R (R Z7688 u28 28) u95 95),Z3353,Z3353⟩⟩,⟨⟨Z787,(R Z4774 u76 76),Z787,Z787⟩,⟨(R u4 Z1831 4),(R Z5396 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,Z6885,Z2648,Z2648⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1067 93),(R Z4951 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z2071 102),(R Z5693 u114 114),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2873 u120 120),(R Z7136 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4162 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R Z5130 u84 84),Z1235,Z1235⟩,⟨Z2320,(R (R Z5870 u56 56) u120 120),Z2320,Z2320⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7461,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4626 u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5287,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2488,Z6406,Z2488,Z2488⟩,⟨Z3415,(R (R Z7739 u28 28) u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4807 u76 76) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1885,Z1885⟩,⟨Z2669,Z6910,Z2669,Z2669⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4876 u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u102 Z1963 102),Z5490,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2732,Z7011,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z304 7),Z3883,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1115,Z5029,Z1115,Z1115⟩,⟨(R Z2157 u44 44),(R Z5775 u114 114),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2951 121),Z7220,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z462,(R Z4274 u90 90),Z462,Z462⟩,⟨Z1369,(R (R Z5179 u84 84) u114 114),Z1369,Z1369⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6131 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3254,Z7547,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4722 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1734 u38 38),(R (R Z5311 u56 56) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2550 121),(R Z6538 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3469,Z7801,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R (R Z4905 u84 84) u90 90),Z961,Z961⟩,⟨(R u7 Z1990 7),Z5596,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2770 u125 125),Z7071,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4018 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z5060 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3018,Z7275,Z3018,Z3018⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4330,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5204 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2428 107),Z6230,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3321,(R Z7598 u95 95),Z3321,Z3321⟩⟩,⟨⟨Z768,(R Z4750 u76 76),Z768,Z768⟩,⟨(R u107 Z1799 107),(R Z5374 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2623,Z6626,Z2623,Z2623⟩,Z3524⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3806,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R Z992 u28 28),(R Z4931 u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2024,Z5664,Z2024,Z2024⟩,⟨(R Z2848 u56 56),Z7102,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4111 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5852,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7416,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4490 u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1579 u29 29),Z5250,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2454,Z6358,Z2454,Z2454⟩,⟨Z3372,(R Z7695 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z804,(R Z4780 u76 76),Z804,Z804⟩,⟨Z1845,(R Z5401 u90 90),Z1845,Z1845⟩,⟨Z2655,Z6889,Z2655,Z2655⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3861,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R Z4963 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u57 Z2091 57),(R (R Z5699 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2877,Z7150,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z418 65),(R Z4172 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),(R Z5150 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2334,Z6030,Z2334,Z2334⟩,⟨(R u62 Z3188 62),Z7481,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z679,(R (R Z4640 u56 56) u120 120),Z679,Z679⟩,⟨(R u1 Z1666 1),Z5291,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2493 108),Z6422,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3427,(R Z7747 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R Z4830 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1899 102),Z5446,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2676,Z6926,Z2676,Z2676⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36845 ok36845)
