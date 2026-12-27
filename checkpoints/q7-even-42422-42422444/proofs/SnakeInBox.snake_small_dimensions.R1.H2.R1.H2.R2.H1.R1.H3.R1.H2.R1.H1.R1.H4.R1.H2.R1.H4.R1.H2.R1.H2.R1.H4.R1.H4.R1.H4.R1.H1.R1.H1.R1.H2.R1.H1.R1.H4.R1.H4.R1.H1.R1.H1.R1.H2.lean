import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s23874 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963870384875814966) (lf 90117) (lf 90117)) (node (lf 30239724199971) (lf 8634103141776224976940) (lf 30239724199971) (lf 30239724199971)) (node (lf 14430134419) (lf 84672327663636) (lf 14430134419) (lf 14430134419)) (lf 13577312605488510992432)) (node (node (lf 1663115) (lf 1117009264881107028) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1080973869248479290) (lf 11879702699) (lf 11879702699)) (node (lf 14564368585) (lf 7969903251635556663322) (lf 14564368585) (lf 14564368585)) (lf 909407)) (node (node (lf 117108525670547) (lf 8412670146501176623132) (lf 117108525670547) (lf 117108525670547)) (node (lf 532539) (lf 8634031099575349706824) (lf 532539) (lf 532539)) (node (lf 128108474425509) (lf 1071957878195994672) (lf 128108474425509) (lf 128108474425509)) (lf 3244331)) (node (node (lf 88521223397517) (lf 1080980466318344232) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486466157489704943750) (lf 1071964471306338372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132506789388489) (lf 3457393))) (node (node (node (lf 1335431) (lf 123154362794042) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 1116992771199549494) (lf 57727649128487) (lf 57727649128487)) (node (lf 972894631594852500) (lf 8560262109091584475156) (lf 972894631594852500) (lf 972894631594852500)) (lf 811059)) (node (node (lf 1187979) (lf 85765799608348) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 1035953265466703930) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241820701) (lf 111061412429856) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 12282224791) (lf 819749693805658152) (lf 12282224791) (lf 12282224791)) (node (lf 13624729795) (lf 9150620998433449492552) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118569510) (lf 972886383511928902) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3473729)) (node (node (lf 6375596055) (lf 1117024657037197352) (lf 6375596055) (lf 6375596055)) (node (lf 119310502125705) (lf 96766150443016) (lf 119310502125705) (lf 119310502125705)) (lf 130307900137643) (lf 3416479))) (node (node (node (lf 11074084997) (lf 116553870213127) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 7896161326730020814902) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118211661586583) (lf 1044936278686892054) (lf 118211661586583) (lf 118211661586583)) (lf 8121147447)) (node (node (lf 1140957193) (lf 819740897981153308) (lf 1140957193) (lf 1140957193)) (node (lf 12013838485) (lf 963886874261880896) (lf 12013838485) (lf 12013838485)) (node (lf 1585320401457348696) (lf 127554355527716) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195157)) (node (node (lf 12416360585) (lf 1026920777309929512) (lf 12416360585) (lf 12416360585)) (node (lf 15369543875) (lf 8855464092651374805076) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 127556503011396) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260747)) (node (node (lf 15100813471) (lf 1008900880973905964) (lf 15100813471) (lf 15100813471)) (node (lf 15772246211) (lf 81373255860236) (lf 15772246211) (lf 15772246211)) (lf 1941739) (lf 85770967187484))) (node (node (node (lf 1122313) (lf 128652189450304) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 8855473083357955145782) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 828750302701420570) (lf 66526963769429) (lf 66526963769429)) (lf 1693419988264583256)) (node (node (lf 12013707411) (lf 1116978477548388380) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685179542) (lf 1080987063388209216) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6913024035) (lf 8781623047872106397734) (lf 6913024035) (lf 6913024035)) (lf 3440925)) (node (node (lf 87421711769747) (lf 123151745286184) (lf 87421711769747) (lf 87421711769747)) (node (lf 56630151028807) (lf 9150639020528540401750) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 130856380121176) (lf 62129454227529) (lf 62129454227529)) (lf 3391845)) (node (node (lf 1351717) (lf 7896107278036934131756) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 96766418878476) (lf 6375989319) (lf 6375989319)) (lf 132507192090855) (lf 136348502523944)))) (node (node (node (node (lf 155659) (lf 1026920777309929483) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 8855473077860397006892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132995625029) (lf 91269397528596) (lf 51132995625029) (lf 51132995625029)) (lf 141303419363505)) (node (node (lf 9887652990688889487364) (lf 1053959969877868630) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 1026937269984591930) (lf 16040452267) (lf 16040452267)) (node (lf 16711950553) (lf 130852219371546) (lf 16711950553) (lf 16711950553)) (lf 17248952545)) (node (node (lf 1220741) (lf 8265105201110486532124) (lf 1220741) (lf 1220741)) (node (lf 450607) (lf 8412679177889687191624) (lf 450607) (lf 450607)) (node (lf 1062977070778040516) (lf 108863462883376) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3440941)) (node (node (lf 87971467575444) (lf 1080981565829988392) (lf 87971467575444) (lf 87971467575444)) (node (lf 40136939708425) (lf 76974940848136) (lf 40136939708425) (lf 40136939708425)) (lf 1080992019110461640) (lf 3252619))) (node (node (node (lf 1335443) (lf 125353654517818) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 1008906378532094006) (lf 57727649128457) (lf 57727649128457)) (node (lf 52232775721031) (lf 87970996813846) (lf 52232775721031) (lf 52232775721031)) (lf 2023635)) (node (node (lf 1695889) (lf 1035913683047612444) (lf 1695889) (lf 1695889)) (node (lf 1080961229026328720) (lf 1117019159478976570) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332690001951) (lf 828753601907441700) (lf 53332690001951) (lf 53332690001951)) (lf 3178765)) (node (node (lf 10805764245) (lf 954857684640038952) (lf 10805764245) (lf 10805764245)) (node (lf 15235375299) (lf 8412679184486756958292) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 1044946176573243466) (lf 135805324288199) (lf 135805324288199)) (lf 3195205)) (node (node (lf 14966595743) (lf 7822239236948668891180) (lf 14966595743) (lf 14966595743)) (node (lf 128107668906121) (lf 972878683709308936) (lf 128107668906121) (lf 128107668906121)) (lf 1071986469458690218) (lf 3539325))) (node (node (node (lf 11074183301) (lf 117656804573248) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8634031089679745056822) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 108861718052886) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986798647)) (node (node (lf 3288473609) (lf 7896026204447548293148) (lf 3288473609) (lf 3288473609)) (node (lf 101167016476820) (lf 1053958868151468096) (lf 101167016476820) (lf 101167016476820)) (node (lf 141302345490649) (lf 972878685722574886) (lf 141302345490649) (lf 141302345490649)) (lf 3162391)) (node (node (lf 14563942537) (lf 4295442472) (lf 14563942537) (lf 14563942537)) (node (lf 13490495621) (lf 9150621005030519259220) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 122059079008326) (lf 1908841) (lf 1908841)) (lf 3473749)) (node (node (lf 2617548835) (lf 1080958476085575724) (lf 2617548835) (lf 2617548835)) (node (lf 15906463941) (lf 7453178237092054122508) (lf 15906463941) (lf 15906463941)) (lf 16175177901) (lf 1080949679992307723))) (node (node (node (lf 9740205138888510980100) (lf 131950724382784) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 123151745286202) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441764553) (lf 828755800259641370) (lf 119311441764553) (lf 119311441764553)) (lf 136904835801273)) (node (node (lf 12013756563) (lf 1008892084880932892) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 1080989262411497536) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 1044936280029069354) (lf 15369789603) (lf 15369789603)) (lf 3178785)) (node (node (lf 711654513434574986) (lf 136347495432232) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217785703672605851654) (lf 8855473106447699329120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139051561) (lf 8781695132953935151192) (lf 57731139051561) (lf 57731139051561)) (lf 3539301)) (node (node (lf 11611185315) (lf 7896161321232462676012) (lf 11611185315) (lf 11611185315)) (node (lf 16040714443) (lf 1071957875780075532) (lf 16040714443) (lf 16040714443)) (lf 132507192058031) (lf 94562295316487)))) (node (node (node (node (lf 548883) (lf 1116992771199516683) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 900819985864540214) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974726248130400632900) (lf 12349243412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1085498367919587504)) (node (node (lf 10537246853) (lf 1117015861950873696) (lf 10537246853) (lf 10537246853)) (node (lf 35737416605737) (lf 1026938369496236090) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966939803) (lf 91270202834976) (lf 14966939803) (lf 14966939803)) (lf 3227907)) (node (node (lf 14295474325) (lf 9150548916650155622428) (lf 14295474325) (lf 14295474325)) (node (lf 1597507) (lf 8412724213885960978504) (lf 1597507) (lf 1597507)) (node (lf 1062977070777794724) (lf 127555160834096) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3178801)) (node (node (lf 2214846491) (lf 1080987063388209192) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745221) (lf 84671522357256) (lf 57730333745221) (lf 57730333745221)) (lf 1925227) (lf 3449251))) (node (node (node (lf 872488965) (lf 128652189450298) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331913224) (lf 1080963973643763766) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 103367511432038939215151174) (lf 91269531746326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1728691)) (node (node (lf 1302663) (lf 6715389547731715719196) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 954873077803057216) (lf 3959873587) (lf 3959873587)) (node (lf 15101321423) (lf 891813892295540772) (lf 15101321423) (lf 15101321423)) (lf 3293453)) (node (node (lf 10805764233) (lf 1035922479140667432) (lf 10805764233) (lf 10805764233)) (node (lf 55531042054213) (lf 9150548947436481200212) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 15973417070) (lf 131407143526567) (lf 131407143526567)) (lf 3211591)) (node (node (lf 1318945) (lf 8486322023603420708908) (lf 1318945) (lf 1318945)) (node (lf 1044953874296258696) (lf 8560181037701221892104) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584194667) (lf 3441023))) (node (node (node (lf 73735) (lf 123151745286155) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651620) (lf 8412679167994082541622) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1777753) (lf 118757322850326) (lf 1777753) (lf 1777753)) (lf 16712130743)) (node (node (lf 11879456909) (lf 8855256896282189807644) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 1026938369496236096) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709958062240) (lf 108862791794726) (lf 123709958062240) (lf 123709958062240)) (lf 3293463)) (node (node (lf 972865490509791368) (lf 125351036928040) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14295801989) (lf 8412724221582542372950) (lf 14295801989) (lf 14295801989)) (node (lf 57731273498665) (lf 8781623065464292442182) (lf 57731273498665) (lf 57731273498665)) (lf 3490135)) (node (node (lf 12013838499) (lf 963864884029161516) (lf 12013838499) (lf 12013838499)) (node (lf 15839346884) (lf 90169349013516) (lf 15839346884) (lf 15839346884)) (lf 1957999) (lf 4295294987))) (node (node (node (lf 1138699) (lf 963880280480464968) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 131948912050234) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930391) (lf 909828290133966874) (lf 136904298930391) (lf 136904298930391)) (lf 1121531562716496056)) (node (node (lf 1243008891726479364) (lf 1080949679992602652) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11584825526706189451290) (lf 1117019159478976576) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15772442819) (lf 118758665027626) (lf 15772442819) (lf 15772442819)) (lf 3195173)) (node (node (lf 15944730714125) (lf 1026930672914726952) (lf 15944730714125) (lf 15944730714125)) (node (lf 118210990497987) (lf 8855491123045232099428) (lf 118210990497987) (lf 118210990497987)) (lf 66527500509225) (lf 3359083)) (node (node (lf 15369347237) (lf 8855392013067104190508) (lf 15369347237) (lf 15369347237)) (node (lf 1728595) (lf 8781541968785162420236) (lf 1728595) (lf 1728595)) (lf 1080995317913796782) (lf 100064618299446)))) (node (node (node (node (lf 1204357) (lf 109960223064122) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 1026920777309962294) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400518164) (lf 118757188632596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 958563)) (node (node (lf 139275) (lf 1117019160754192486) (lf 139275) (lf 139275)) (node (lf 62125695639569) (lf 1035951066443415610) (lf 62125695639569) (lf 62125695639569)) (node (lf 14899822746) (lf 1044936279357980704) (lf 14899822746) (lf 14899822746)) (lf 3318163)) (node (node (lf 10256777031044682629126) (lf 8634103132980131954716) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13356277955) (lf 8855464086054305038408) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 13154844740) (lf 61029808136231) (lf 61029808136231)) (lf 3391803)) (node (node (lf 2080595991) (lf 1117018059967332392) (lf 2080595991) (lf 2080595991)) (node (lf 99135754527523827993837576) (lf 828753600028393480) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 13355938164705535475754) (lf 3187075))) (node (node (node (lf 1409392645) (lf 136348770959418) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 8265042165009354391606) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441748119) (lf 96767089967126) (lf 119311441748119) (lf 119311441748119)) (lf 958549)) (node (node (lf 1695903) (lf 8412490002516081475612) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 1035937872303685696) (lf 12282388643) (lf 12282388643)) (node (lf 14967038111) (lf 1071957877390688292) (lf 14967038111) (lf 14967038111)) (lf 3260687)) (node (node (lf 14563860617) (lf 100059450884136) (lf 14563860617) (lf 14563860617)) (node (lf 11953940559313576148996) (lf 8855446078252865290324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 1071984267011932264) (lf 131407143297191) (lf 131407143297191)) (lf 3457353)) (node (node (lf 10625612834976808796176) (lf 94562295431212) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12175328513094792527882) (lf 127552476479496) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7584194605) (lf 9060024331))) (node (node (node (lf 1122439) (lf 126452897726528) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307602444) (lf 8855446061760190873654) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53332287348809) (lf 8191327228716233981974) (lf 53332287348809) (lf 53332287348809)) (lf 1117028512710705334)) (node (node (lf 1543675923) (lf 954848888547131420) (lf 1543675923) (lf 1543675923)) (node (lf 828762948696850582) (lf 1117010363385823296) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6913040483) (lf 118758396592166) (lf 6913040483) (lf 6913040483)) (lf 3244315)) (node (node (lf 972878685320413320) (lf 136347495383080) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1630279) (lf 8634103164865969160278) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 130855440597066) (lf 66527500755017) (lf 66527500755017)) (lf 3440993)) (node (node (lf 15235080355) (lf 1053936877918748716) (lf 15235080355) (lf 15235080355)) (node (lf 15839297676) (lf 7231889365801174908940) (lf 15839297676) (lf 15839297676)) (lf 62129856929839) (lf 123154362794024))) (node (node (node (lf 614411) (lf 963886877550231636) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1008916274136809530) (lf 3154468903) (lf 3154468903)) (node (lf 16711885015) (lf 107762474844186) (lf 16711885015) (lf 16711885015)) (lf 761917)) (node (node (lf 10537312403) (lf 8633977032190565351452) (lf 10537312403) (lf 10537312403)) (node (lf 4362575917) (lf 7896161336625625464904) (lf 4362575917) (lf 4362575917)) (node (lf 107598678076773038304280612) (lf 909828291610361904) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408169)) (node (node (lf 51129505521677) (lf 963886874261880872) (lf 51129505521677) (lf 51129505521677)) (node (lf 7896134315035445444742) (lf 9150639029324633423974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136905372803303) (lf 3285391)) (node (node (lf 1368103) (lf 8486466138791496826924) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 8781650055176219508748) (lf 14295916739) (lf 14295916739)) (lf 1974385) (lf 100059853537291))))) (node (node (node (node (node (lf 155653) (lf 1008906381149601846) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 8855464070661142249516) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 828750302298767380) (lf 1728707) (lf 1728707)) (lf 1657386792527921200)) (node (node (lf 1155085) (lf 1008923973335646294) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1117002666804314170) (lf 11879702695) (lf 11879702695)) (node (lf 16711885013) (lf 118757591285786) (lf 16711885013) (lf 16711885013)) (lf 210014640652382)) (node (node (lf 14295408787) (lf 8486457122796149047324) (lf 14295408787) (lf 14295408787)) (node (lf 532535) (lf 8855392028460266979400) (lf 532535) (lf 532535)) (node (lf 125909316706469) (lf 7305793455477668479024) (lf 125909316706469) (lf 125909316706469)) (lf 3309867)) (node (node (lf 86322065875085) (lf 1117009263874179112) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 1071965570817966150) (lf 1646665) (lf 1646665)) (lf 136904835899593) (lf 3482023))) (node (node (node (lf 1597575) (lf 123151745237003) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 900819985864589366) (lf 57727112241161) (lf 57727112241161)) (node (lf 117112082825364) (lf 5903651740395191353366) (lf 117112082825364) (lf 117112082825364)) (lf 679987)) (node (node (lf 1187975) (lf 85766202261532) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 1053967664244621370) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 118757993938976) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 14429905047) (lf 94561892663336) (lf 14429905047) (lf 14429905047)) (node (lf 14161600707) (lf 9150639012831959007304) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 999907981276201030) (lf 128108608643271) (lf 128108608643271)) (lf 3506497)) (node (node (lf 778271) (lf 819749694074175532) (lf 778271) (lf 778271)) (node (lf 128106595147913) (lf 882806691161735176) (lf 128106595147913) (lf 128106595147913)) (lf 131407411765419) (lf 3441021))) (node (node (node (lf 13221568645) (lf 116557292929088) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981860438154) (lf 8265096208204882935862) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 122609976533143) (lf 1071957876451164182) (lf 122609976533143) (lf 122609976533143)) (lf 974951)) (node (node (lf 2214731789) (lf 819740898383806492) (lf 2214731789) (lf 2214731789)) (node (lf 12416491669) (lf 1008922871206674496) (lf 12416491669) (lf 12416491669)) (node (lf 12986944728738600517664) (lf 828759099599880230) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227925)) (node (node (lf 14563844233) (lf 1035927976698888232) (lf 14563844233) (lf 14563844233)) (node (lf 125908377182403) (lf 9150611997831264501844) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076843046387410583718) (lf 130855037943876) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342667)) (node (node (lf 10805813393) (lf 1026915279751823404) (lf 10805813393) (lf 10805813393)) (node (lf 1925323) (lf 82472767504396) (lf 1925323) (lf 1925323)) (lf 15906726061) (lf 85766202163211))) (node (node (node (lf 40134925950981) (lf 131948912050183) (lf 40134925950981) (lf 40134925950981)) (node (lf 130304007577765) (lf 109955995140154) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426865737) (lf 87971265249306) (lf 66526426865737) (lf 66526426865737)) (lf 1693419988130267224)) (node (node (lf 14161191059) (lf 900805692213428252) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 1117015860944044096) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15504023779) (lf 8560289140584953397286) (lf 15504023779) (lf 15504023779)) (lf 3473693)) (node (node (lf 10671595675) (lf 125351036977192) (lf 10671595675) (lf 10671595675)) (node (lf 56630687899719) (lf 9150666042126304673878) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227497) (lf 127558247841886) (lf 62129454227497) (lf 62129454227497)) (lf 3424613)) (node (node (lf 55528357437477) (lf 8486403088396713525292) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731143) (lf 909828289194442764) (lf 7449731143) (lf 7449731143)) (lf 132507192090831) (lf 136348770959400)))) (node (node (node (node (lf 286731) (lf 1035927978913873974) (lf 286731) (lf 286731)) (node (lf 100617059360931) (lf 8855491092258906521644) (lf 100617059360931) (lf 100617059360931)) (node (lf 51133264076869) (lf 93468420816916) (lf 51133264076869) (lf 51133264076869)) (lf 132507057856689)) (node (node (lf 10537279629) (lf 1080981567373705302) (lf 10537279629) (lf 10537279629)) (node (lf 16040452263) (lf 1053958868151468090) (lf 16040452263) (lf 16040452263)) (node (lf 16711885001) (lf 8560262112390119358490) (lf 16711885001) (lf 16711885001)) (lf 141303889133792)) (node (node (lf 14295408773) (lf 8412679153700431380508) (lf 14295408773) (lf 14295408773)) (node (lf 450591) (lf 8634040106774604464200) (lf 450591) (lf 450591)) (node (lf 1062977070778040484) (lf 7969885249331675054128) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457325)) (node (node (lf 87971467575436) (lf 1026943867054456872) (lf 87971467575436) (lf 87971467575436)) (node (lf 57730333745223) (lf 81372987424776) (lf 57730333745223) (lf 57730333745223)) (lf 1117020816129425608) (lf 3375481))) (node (node (node (lf 1597587) (lf 126452897726522) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929636) (lf 1026920777310011446) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 52232775720983) (lf 8191075027137100775446) (lf 52232775720983) (lf 52232775720983)) (lf 2023603)) (node (node (lf 1302667) (lf 1053928081825529884) (lf 1302667) (lf 1302667)) (node (lf 131953275027600) (lf 1080992560946430010) (lf 131953275027600) (lf 131953275027600)) (node (lf 6376054863) (lf 91270471270436) (lf 6376054863) (lf 6376054863)) (lf 3195149)) (node (node (lf 10134659209) (lf 963864884028997672) (lf 10134659209) (lf 10134659209)) (node (lf 8338874188302428700867) (lf 8486466160781729382484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 14497022040) (lf 135805324288167) (lf 135805324288167)) (lf 3227973)) (node (node (lf 10671579287) (lf 7896026213243641315372) (lf 10671579287) (lf 10671579287)) (node (lf 1044953874296258756) (lf 1044936277747367944) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1071986469458493610) (lf 3359103))) (node (node (node (lf 13221666949) (lf 117653516058635) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8855392018564662329398) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076770979996205891734) (lf 7969885235038023893014) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986667575)) (node (node (lf 3288604689) (lf 8264961085922410414108) (lf 3288604689) (lf 3288604689)) (node (lf 11946721428) (lf 1080980466318344256) (lf 11946721428) (lf 11946721428)) (node (lf 123710025179297) (lf 1044936279760633894) (lf 123710025179297) (lf 123710025179297)) (lf 3211543)) (node (node (lf 14564139169) (lf 109955995090984) (lf 14564139169) (lf 14564139169)) (node (lf 125908377215173) (lf 8855491114249139077204) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243941) (lf 127556637229126) (lf 62129454243941) (lf 62129454243941)) (lf 3490133)) (node (node (lf 2886000675) (lf 1116987273641410604) (lf 2886000675) (lf 2886000675)) (node (lf 13624713357) (lf 84671790792716) (lf 13624713357) (lf 13624713357)) (lf 1941733) (lf 100059182333963))) (node (node (node (lf 13490004101) (lf 136348502523968) (lf 13490004101) (lf 13490004101)) (node (lf 1062944631225090188) (lf 125351036977210) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043093) (lf 93468823470106) (lf 136903762043093) (lf 136903762043093)) (lf 1153058410315186392)) (node (node (lf 14161240211) (lf 1026906483658850332) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 1117018059967332416) (lf 2039993) (lf 2039993)) (node (lf 15772475619) (lf 1071957877793341482) (lf 15772475619) (lf 15772475619)) (lf 3211553)) (node (node (lf 1286173) (lf 954873077803057192) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 8634112179761805312100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66528037642313) (lf 3359079)) (node (node (lf 125905692565667) (lf 8265096202707324796972) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972615) (lf 107761535320076) (lf 14966972615) (lf 14966972615)) (lf 131407411994831) (lf 94567060209708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060220986) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 954863182198292534) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726248130400632852) (lf 107762072190996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153054011731837104)) (node (node (lf 11610988677) (lf 1035953267949748324) (lf 11610988677) (lf 11610988677)) (node (lf 62125695672361) (lf 1035945568885194810) (lf 62125695672361) (lf 62125695672361)) (node (lf 14161633435) (lf 96767761055776) (lf 14161633435) (lf 14161633435)) (lf 3252619)) (node (node (lf 14295408773) (lf 8412724189696705167388) (lf 14295408773) (lf 14295408773)) (node (lf 4765294659) (lf 8634085142770878251080) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 130853695766576) (lf 1892455) (lf 1892455)) (lf 3260721)) (node (node (lf 2214846487) (lf 1035953265466703912) (lf 2214846487) (lf 2214846487)) (node (lf 48933166948361) (lf 87970057289736) (lf 48933166948361) (lf 48933166948361)) (lf 59930564976683) (lf 3473785))) (node (node (node (lf 1409359877) (lf 131948912001035) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1116992771199598646) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 93468555034646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135255098540210)) (node (node (lf 1433735) (lf 774704901707366428) (lf 1433735) (lf 1433735)) (node (lf 1499315) (lf 963880277192015936) (lf 1499315) (lf 1499315)) (node (lf 15101321375) (lf 12349374500) (lf 15101321375) (lf 15101321375)) (lf 3162383)) (node (node (lf 12416458903) (lf 1053936877918584872) (lf 12416458903) (lf 12416458903)) (node (lf 46734143692805) (lf 8412724220483030745172) (lf 46734143692805) (lf 46734143692805)) (node (lf 127008828350631) (lf 999917876880851032) (lf 127008828350631) (lf 127008828350631)) (lf 3227975)) (node (node (lf 35736342749213) (lf 8633895976193365557292) (lf 35736342749213) (lf 35736342749213)) (node (lf 1044953874296242312) (lf 111059801817096) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7315742821) (lf 3473791))) (node (node (node (lf 188423) (lf 125353386082368) (lf 188423) (lf 188423)) (node (lf 90673421184014633310388236) (lf 8855401025763917086774) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53332287348821) (lf 122055857782806) (lf 53332287348821) (lf 53332287348821)) (lf 16577781975)) (node (node (lf 10805715081) (lf 9150404801462079504412) (lf 10805715081) (lf 10805715081)) (node (lf 3691307031) (lf 1035945568885194816) (lf 3691307031) (lf 3691307031)) (node (lf 140752589668512) (lf 7969885243834116915238) (lf 140752589668512) (lf 140752589668512)) (lf 3326231)) (node (node (lf 972878685320429716) (lf 126450682773544) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15369543813) (lf 8634085150467459645526) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642343) (lf 8781695123058330501190) (lf 66528037642343) (lf 66528037642343)) (lf 3318163)) (node (node (lf 15235063971) (lf 1008900880973955116) (lf 15235063971) (lf 15235063971)) (node (lf 13557596300) (lf 91268860657676) (lf 13557596300) (lf 13557596300)) (lf 62129856929895) (lf 109960223064104))) (node (node (node (lf 106507) (lf 1008916276754251848) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 136347495432250) (lf 3288719399) (lf 3288719399)) (node (lf 15101272279) (lf 12349292570) (lf 15101272279) (lf 15101272279)) (lf 1153058409375531192)) (node (node (lf 10182981046450943836164) (lf 1116978477548437532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362575931) (lf 1080992560946430016) (lf 4362575931) (lf 4362575931)) (node (lf 15772442787) (lf 127554758180906) (lf 15772442787) (lf 15772442787)) (lf 3162407)) (node (node (lf 18143888187405) (lf 1035937872303685672) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007083520195) (lf 9150639028225121796196) (lf 127007083520195) (lf 127007083520195)) (lf 132506789404901) (lf 3391851)) (node (node (lf 125905692565637) (lf 9150539918246993887276) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839167571) (lf 8781559983183671934988) (lf 5839167571) (lf 5839167571)) (lf 1080995317913600174) (lf 100059450884107)))) (node (node (node (node (lf 1335429) (lf 109960491499578) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1035927976698921014) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307415701) (lf 122055723565076) (lf 119311307415701) (lf 119311307415701)) (lf 974947)) (node (node (lf 385055) (lf 1117021359777448042) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 1053965465221333050) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14094516378) (lf 107762877497376) (lf 14094516378) (lf 14094516378)) (lf 3482023)) (node (node (lf 10256777044239291965446) (lf 8855464061865049227292) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13624713411) (lf 9150611991234194735176) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 972885284000301124) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935)) (node (node (lf 253979) (lf 1080990361923141672) (lf 253979) (lf 253979)) (node (lf 12101532535098123534344) (lf 91268592222216) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 13355938164705535279146) (lf 3219847))) (node (node (node (lf 4630683653) (lf 109960223064128) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 8633977046484216512566) (lf 129204361732267) (lf 129204361732267)) (node (lf 122610110881991) (lf 8560081966206000955414) (lf 122610110881991) (lf 122610110881991)) (lf 991351)) (node (node (lf 1695919) (lf 8486276978811053899804) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 1053952271081603136) (lf 12282388627) (lf 12282388627)) (node (lf 1008928926440472734) (lf 107763145932836) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293455)) (node (node (lf 10805747849) (lf 100059853537320) (lf 10805747849) (lf 10805747849)) (node (lf 13490495683) (lf 9150593983432754987092) (lf 13490495683) (lf 13490495683)) (node (lf 135805189808295) (lf 108864805060676) (lf 135805189808295) (lf 135805189808295)) (lf 3162443)) (node (node (lf 10625756950164884652048) (lf 900814488306401324) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1695947) (lf 130851011411976) (lf 1695947) (lf 1695947)) (lf 7315693613) (lf 9060220939))) (node (node (node (lf 1237127) (lf 126450682822667) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 9150593966940080570422) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769431) (lf 8560262110191096102934) (lf 66526963769431) (lf 66526963769431)) (lf 2039929)) (node (node (lf 1812111379) (lf 963856087936090140) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685277862) (lf 1026943867054456896) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7181475939) (lf 122056931524646) (lf 7181475939) (lf 7181475939)) (lf 3277083)) (node (node (lf 1269787) (lf 109955995140136) (lf 1269787) (lf 1269787)) (node (lf 47833655337027) (lf 8855464093750886432854) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500754985) (lf 8560262138778398425162) (lf 66527500754985) (lf 66527500754985)) (lf 3490145)) (node (node (lf 12013887651) (lf 1080958476085624876) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 7453250294686092181516) (lf 5302214727) (lf 5302214727)) (lf 7584211047) (lf 125351036780555))) (node (node (node (lf 1155211) (lf 1008922873824018516) (lf 1155211) (lf 1155211)) (node (lf 385067) (lf 1026930672914726970) (lf 385067) (lf 385067)) (node (lf 123709622493385) (lf 108861986488346) (lf 123709622493385) (lf 123709622493385)) (lf 1711431637323710524)) (node (node (lf 1220755) (lf 9150485866255372320796) (lf 1220755) (lf 1220755)) (node (lf 4362575901) (lf 8265096218100487585864) (lf 4362575901) (lf 4362575901)) (node (lf 107598678058756990325784612) (lf 12349472816) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424553)) (node (node (lf 85837127663781805736280076) (lf 1026937269984591912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 9150666050922397696102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132506789404873) (lf 3375473)) (node (node (lf 30239321546787) (lf 8634040091381441675308) (lf 30239321546787) (lf 30239321546787)) (node (lf 14295916691) (lf 82473304375316) (lf 14295916691) (lf 14295916691)) (lf 62129856946281) (lf 100064886784054))))) (node (node (node (node (node (lf 286725) (lf 1008906378532012043) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 9150611975841031946284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728659) (lf 87970862596116) (lf 1728659) (lf 1728659)) (lf 141303419363561)) (node (node (lf 80999653353768227677749252) (lf 1026938372113596502) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 963886874261880890) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930377) (lf 122056126218266) (lf 136904298930377) (lf 136904298930377)) (lf 17249018097)) (node (node (lf 1286293) (lf 8634031075386093895708) (lf 1286293) (lf 1286293)) (node (lf 532527) (lf 9150539933640156676168) (lf 532527) (lf 532527)) (node (lf 130307766132901) (lf 107763951239216) (lf 130307766132901) (lf 130307766132901)) (lf 3375405)) (node (node (lf 88521223348365) (lf 1026938369496236072) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964805) (lf 1071978764957499486) (lf 48933166964805) (lf 48933166964805)) (lf 136905372803273) (lf 3359091))) (node (node (node (lf 1335435) (lf 123154631229498) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 954863182198341686) (lf 26940786647049) (lf 26940786647049)) (node (lf 118761551593620) (lf 8559982887014198624278) (lf 118761551593620) (lf 118761551593620)) (lf 13651122103079349665842)) (node (node (lf 1302673) (lf 954848888546983964) (lf 1302673) (lf 1302673)) (node (lf 131953275027628) (lf 1080989262411497530) (lf 131953275027628) (lf 131953275027628)) (node (lf 53332690001999) (lf 127554087092256) (lf 53332690001999) (lf 53332690001999)) (lf 3260681)) (node (node (lf 118209782145171) (lf 94562295316520) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235342531) (lf 9150666034429723279432) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 1044943977549987910) (lf 128108608643239) (lf 128108608643239)) (lf 3522881)) (node (node (lf 10805829787) (lf 819749694476828716) (lf 10805829787) (lf 10805829787)) (node (lf 119310502109321) (lf 891813890416492552) (lf 119310502109321) (lf 119310502109321)) (lf 129207851638955) (lf 3473789))) (node (node (node (lf 11074117765) (lf 116553870213131) (lf 11074117765) (lf 11074117765)) (node (lf 1053936882281627786) (lf 8412670160794827784246) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9076798002144061571270) (lf 7305793441184017317910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 974935)) (node (node (lf 3288473613) (lf 7379517370382741323804) (lf 3288473613) (lf 3288473613)) (node (lf 12349489316) (lf 1026937269984591936) (lf 12349489316) (lf 12349489316)) (node (lf 1585320401457315872) (lf 96768163708966) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277077)) (node (node (lf 14564139157) (lf 1080963973643681832) (lf 14564139157) (lf 14564139157)) (node (lf 14295834821) (lf 8634112170965712289876) (lf 14295834821) (lf 14295834821)) (node (lf 9076870068535266164902) (lf 111063962566726) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391829)) (node (node (lf 15100813469) (lf 1035922479140782124) (lf 15100813469) (lf 15100813469)) (node (lf 13893198019) (lf 8781325796003048243212) (lf 13893198019) (lf 13893198019)) (lf 16175177957) (lf 1026906486276390940))) (node (node (node (lf 40134926016521) (lf 131950455947328) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 116553870213178) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769417) (lf 8191075029336124031002) (lf 66526963769417) (lf 66526963769417)) (lf 141303956299961)) (node (node (lf 10403111059) (lf 954848888547180572) (lf 10403111059) (lf 10403111059)) (node (lf 1515703) (lf 1035953265466703936) (lf 1515703) (lf 1515703)) (node (lf 15772459235) (lf 828759099868315690) (lf 15772459235) (lf 15772459235)) (lf 3490077)) (node (node (lf 10537361555) (lf 126450682822696) (lf 10537361555) (lf 10537361555)) (node (lf 56630687883331) (lf 8486529217773582450784) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738633) (lf 130856782774366) (lf 66527500738633) (lf 66527500738633)) (lf 3457381)) (node (node (lf 88255274378863047984037892) (lf 8633977040986658373676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449862223) (lf 12349177868) (lf 7449862223) (lf 7449862223)) (lf 132507192090799) (lf 94561892663307)))) (node (node (node (node (lf 548875) (lf 1080963973643681803) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 9150666019036560490540) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972254741) (lf 828759098391920660) (lf 48933972254741) (lf 48933972254741)) (lf 141303419314353)) (node (node (lf 11611021453) (lf 1117010364392734806) (lf 11611021453) (lf 11611021453)) (node (lf 1071953480082866342) (lf 1117009263874179130) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9150593986187843240136) (lf 8781650062872800903194) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3162371)) (node (node (lf 1745045) (lf 8634040082585348653084) (lf 1745045) (lf 1745045)) (node (lf 4362477601) (lf 8855401035659521736776) (lf 4362477601) (lf 4362477601)) (node (lf 1044961022799544484) (lf 111062486171696) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3506477)) (node (node (lf 86321998758028) (lf 1035951066443415592) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166964745) (lf 82472499068936) (lf 48933166964745) (lf 48933166964745)) (lf 1117024664621465800) (lf 3408249))) (node (node (node (lf 1597603) (lf 126450682773515) (lf 1597603) (lf 1597603)) (node (lf 10920940888539839889416) (lf 1035927976698970166) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 48934106488855) (lf 8560009908611962896406) (lf 48934106488855) (lf 48934106488855)) (lf 1859795)) (node (node (lf 1433739) (lf 1080949679992406044) (lf 1433739) (lf 1433739)) (node (lf 131953275011216) (lf 1117021358502264890) (lf 131953275011216) (lf 131953275011216)) (node (lf 6376054815) (lf 828759099465662500) (lf 6376054815) (lf 6376054815)) (lf 3244301)) (node (node (lf 12416376981) (lf 1008900880973791272) (lf 12416376981) (lf 12416376981)) (node (lf 1613893) (lf 8634040113371674230868) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 14899675230) (lf 128108608413863) (lf 128108608413863)) (lf 3342661)) (node (node (lf 14966579355) (lf 8264961094718503436332) (lf 14966579355) (lf 14966579355)) (node (lf 972888033719779464) (lf 107761266884616) (lf 972888033719779464) (lf 972888033719779464)) (lf 1062978719843958954) (lf 3383707))) (node (node (node (lf 13221798021) (lf 117657073008704) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 9150539923744552026166) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061472918) (lf 8781541974282720559126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712130791)) (node (node (lf 9731940489) (lf 8412535038512355262492) (lf 9731940489) (lf 9731940489)) (node (lf 12349374612) (lf 1117009263874179136) (lf 12349374612) (lf 12349374612)) (node (lf 141302345490593) (lf 7305793449980110340134) (lf 141302345490593) (lf 141302345490593)) (lf 3227927)) (node (node (lf 14564139145) (lf 116553870164008) (lf 14564139145) (lf 14564139145)) (node (lf 125907571875973) (lf 9150639019429028773972) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 130855172161606) (lf 66527500755045) (lf 66527500755045)) (lf 3359063)) (node (node (lf 11208532131) (lf 900814488306450476) (lf 11208532131) (lf 11208532131)) (node (lf 15906463885) (lf 828750301761896460) (lf 15906463885) (lf 15906463885)) (lf 15906676909) (lf 3892641803))) (node (node (node (lf 13490069641) (lf 136347495432203) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693858444) (lf 126450682822714) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564384981) (lf 828759098794573850) (lf 14564384981) (lf 14564384981)) (lf 1153058410315186360)) (node (node (lf 7748434236364146507923) (lf 1035913683047809052) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124075) (lf 1053968763756265536) (lf 4094124075) (lf 4094124075)) (node (lf 15504007363) (lf 108863060230186) (lf 15504007363) (lf 15504007363)) (lf 3244321)) (node (node (lf 18143888236565) (lf 963880277192015912) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 8855473108646722584676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 66528037642281) (lf 3424615)) (node (node (lf 15369281699) (lf 8412670155297269645356) (lf 15369281699) (lf 15369281699)) (node (lf 16040714439) (lf 108861046964236) (lf 16040714439) (lf 16040714439)) (lf 131407411994799) (lf 94562295316491)))) (node (node (node (node (lf 1106053) (lf 4295442443) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 963870381587251254) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974708232082422267924) (lf 108861583835156) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1153054011731804336)) (node (node (lf 11611119757) (lf 1117018061242564708) (lf 11611119757) (lf 11611119757)) (node (lf 62126769446957) (lf 1117010363385823290) (lf 62126769446957) (lf 62126769446957)) (node (lf 14899888330) (lf 12349341728) (lf 14899888330) (lf 14899888330)) (lf 3260675)) (node (node (lf 1237015) (lf 8486511165991677591580) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 9150593976835685220424) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 8560262124484747264048) (lf 61029942616135) (lf 61029942616135)) (lf 3309873)) (node (node (lf 270367) (lf 1053967664244621352) (lf 270367) (lf 270367)) (node (lf 57729259970569) (lf 828752500516749320) (lf 57729259970569) (lf 57729259970569)) (lf 61030076604459) (lf 3506553))) (node (node (node (lf 2483101701) (lf 131950724382778) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 7822320307239519846454) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511405016791359471638) (lf 8560054944608236683286) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 991349)) (node (node (lf 1695879) (lf 774704902110019612) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 1008916274136809536) (lf 1466531) (lf 1466531)) (node (lf 123710025162911) (lf 972878685588357156) (lf 123710025162911) (lf 123710025162911)) (lf 3211535)) (node (node (lf 14563942551) (lf 1080958476085461032) (lf 14563942551) (lf 14563942551)) (node (lf 11953940565910847266882) (lf 8486511196778003169364) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 135805726941383) (lf 1044953873154637912) (lf 135805726941383) (lf 135805726941383)) (lf 3260743)) (node (node (lf 53328528777233) (lf 8855256905078282829868) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 118756383326216) (lf 1663051) (lf 1663051)) (lf 7315742765) (lf 3506559))) (node (node (node (lf 319495) (lf 125351036977163) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 8412724203990356328502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48934106603593) (lf 127553416003606) (lf 48934106603593) (lf 48934106603593)) (lf 16577781943)) (node (node (lf 11879456905) (lf 85766202408988) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 1053959967663112256) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589619360) (lf 8560181054193896308774) (lf 140752589619360) (lf 140752589619360)) (lf 3162395)) (node (node (lf 972878684649324680) (lf 128649974464552) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125908377182341) (lf 8855446079352376918102) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243913) (lf 118760812511306) (lf 62129454243913) (lf 62129454243913)) (lf 3375457)) (node (node (lf 11476983971) (lf 1026915279751872556) (lf 11476983971) (lf 11476983971)) (node (lf 15839346828) (lf 8191102043237306908684) (lf 15839346828) (lf 15839346828)) (lf 7584211051) (lf 116557292929064))) (node (node (node (lf 221195) (lf 1053952273028038728) (lf 221195) (lf 221195)) (node (lf 401455) (lf 954873077803057210) (lf 401455) (lf 401455)) (node (lf 136903762043081) (lf 1044936278955327514) (lf 136903762043081) (lf 136903762043081)) (lf 893021)) (node (node (lf 1243039678052057092) (lf 7822320292945868685340) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4094124077) (lf 1117021358502264896) (lf 4094124077) (lf 4094124077)) (node (lf 1876069) (lf 130853293113386) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 33537319477269) (lf 1080973869248479272) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023060679) (lf 9150666049822886068324) (lf 127008023060679) (lf 127008023060679)) (lf 136904835916005) (lf 3441003)) (node (node (lf 15369281669) (lf 8265105209906579554348) (lf 15369281669) (lf 15369281669)) (node (lf 14430150867) (lf 122055186694156) (lf 14430150867) (lf 14430150867)) (lf 1080995317645164718) (lf 100064886734902)))) (node (node (node (node (lf 1597573) (lf 117653516009483) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 1053942375476838454) (lf 57727112241189) (lf 57727112241189)) (node (lf 118761551708356) (lf 127553281785876) (lf 118761551708356) (lf 118761551708356)) (lf 974931)) (node (node (lf 647215) (lf 774704900767809564) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 1080987063388209210) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510321749) (lf 108862389141536) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 12282159251) (lf 8855473069064303984668) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 8634112164368642523208) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 1044942878038360132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408193)) (node (node (lf 6375596059) (lf 1117019159478976552) (lf 6375596059) (lf 6375596059)) (node (lf 119310502125765) (lf 7969741112153366380552) (lf 119310502125765) (lf 119310502125765)) (lf 13355929156955920744490) (lf 3375485))) (node (node (node (lf 9463472261) (lf 109955995140107) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498147) (lf 8855337975369133785142) (lf 129204227498147) (lf 129204227498147)) (node (lf 122610110881943) (lf 891813891356016662) (lf 122610110881943) (lf 122610110881943)) (lf 8121147495)) (node (node (lf 7600842271574581133446) (lf 8855211860285916020764) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606373) (lf 1080973869248479296) (lf 12416606373) (lf 12416606373)) (node (lf 1843297) (lf 108862657576996) (lf 1843297) (lf 1843297)) (lf 3326223)) (node (node (lf 12416458901) (lf 954863182198259752) (lf 12416458901) (lf 12416458901)) (node (lf 125907571876035) (lf 8486529211176512684116) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394310) (lf 118760409858116) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195211)) (node (node (lf 10625756967207516225552) (lf 954857684640153644) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15772278987) (lf 8781623031379431981064) (lf 15772278987) (lf 15772278987)) (lf 16175177963) (lf 819740903416971292))) (node (node (node (lf 1368199) (lf 128651921014848) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 8634103147273783115830) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882121) (lf 8781623039076013375510) (lf 66526426882121) (lf 66526426882121)) (lf 13872496543863466164312)) (node (node (lf 1812127763) (lf 1008892084880883740) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685277846) (lf 1035951066443415616) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6778806307) (lf 127554489745446) (lf 6778806307) (lf 6778806307)) (lf 3293467)) (node (node (lf 85231410240267290920763402) (lf 116553870213160) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56629748359235) (lf 8855473100950141190230) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273269289) (lf 122060286967896) (lf 57731273269289) (lf 57731273269289)) (lf 3514795)) (node (node (lf 15235113123) (lf 1116987273641459756) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 7969759128750899150860) (lf 6375989323) (lf 6375989323)) (lf 7584211023) (lf 126452897726504))) (node (node (node (lf 1269899) (lf 1026937272601968724) (lf 1269899) (lf 1269899)) (node (lf 385063) (lf 1035937872303685690) (lf 385063) (lf 385063)) (node (lf 15101272277) (lf 8191246166121964421146) (lf 15101272277) (lf 15101272277)) (lf 2105581)) (node (node (lf 14295408787) (lf 7896161312436369653788) (lf 14295408787) (lf 14295408787)) (node (lf 4094009373) (lf 8412670170690432434248) (lf 4094009373) (lf 4094009373)) (node (lf 107598678076771388835266596) (lf 972878686393663536) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457321)) (node (node (lf 85837127663780156267462668) (lf 1035944469373550632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 9150666053121420951658) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136904835915977) (lf 3408241)) (node (node (lf 30239724216359) (lf 9150548925446248644652) (lf 30239724216359) (lf 30239724216359)) (node (lf 1761491) (lf 828747003763834900) (lf 1761491) (lf 1761491)) (lf 62129856913457) (lf 900819990092513334))))) (node (node (node (node (node (lf 548869) (lf 1008906381418037302) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 8634112148975479734316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1744981) (lf 90169885884436) (lf 1744981) (lf 1744981)) (lf 132507192074417)) (node (node (lf 9887580933094851559428) (lf 1035945571099918422) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 1008922871206674490) (lf 11745452199) (lf 11745452199)) (node (lf 15101272265) (lf 127553684439066) (lf 15101272265) (lf 15101272265)) (lf 17249018081)) (node (node (lf 14295474325) (lf 8855392004271011168284) (lf 14295474325) (lf 14295474325)) (node (lf 483383) (lf 8265105225299742343240) (lf 483383) (lf 483383)) (node (lf 128108474179749) (lf 7969876242132420296752) (lf 128108474179749) (lf 128108474179749)) (lf 3391789)) (node (node (lf 720662262378037388) (lf 1035945568885194792) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259987013) (lf 6272523563778688778248) (lf 57729259987013) (lf 57729259987013)) (lf 1117024664621465828) (lf 3391859))) (node (node (node (lf 1597579) (lf 125351036928011) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 963870381587300406) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761367) (lf 828750302432985110) (lf 1761367) (lf 1761367)) (lf 2023651)) (node (node (lf 1433745) (lf 963856087935942684) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 1117018059967332410) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510338135) (lf 130852622024736) (lf 6510338135) (lf 6510338135)) (lf 3293449)) (node (node (lf 7896026205551422750854) (lf 900814488306286632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161633475) (lf 8265105231896812109908) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 13557497930) (lf 131407277777063) (lf 131407277777063)) (lf 3547567)) (node (node (lf 10805829783) (lf 7379517379178834346028) (lf 10805829783) (lf 10805829783)) (node (lf 128106595131529) (lf 12349145096) (lf 128106595131529) (lf 128106595131529)) (lf 1071986469458690250) (lf 3506557))) (node (node (node (lf 13221601413) (lf 116557561364544) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981793255562) (lf 8486457137089800208438) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191327264458147414166) (lf 107762206408726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986798679)) (node (node (lf 2214731785) (lf 7822239228152575868956) (lf 2214731785) (lf 2214731785)) (node (lf 12349489300) (lf 1035944469373550656) (lf 12349489300) (lf 12349489300)) (node (lf 1585320401323098144) (lf 12349390886) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3326229)) (node (node (lf 12416458889) (lf 1116992771199516712) (lf 12416458889) (lf 12416458889)) (node (lf 15369576645) (lf 8855473099850629562452) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 118760544075846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597)) (node (node (lf 1008894837821505680) (lf 1053936877918699564) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15772246211) (lf 828747003226963980) (lf 15772246211) (lf 15772246211)) (lf 1974509) (lf 1053928084040663068))) (node (node (node (lf 9740061023700435124228) (lf 131948912050187) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907620) (lf 117653516058682) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709622509781) (lf 8191102050933888303130) (lf 123709622509781) (lf 123709622509781)) (lf 141303956185305)) (node (node (lf 12013723795) (lf 963856087936139292) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 1053967664244621376) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 12349423658) (lf 15369789635) (lf 15369789635)) (lf 3522845)) (node (node (lf 10671579283) (lf 131948912050216) (lf 10671579283) (lf 10671579283)) (node (lf 98530627489893313900199942) (lf 8855464099248444571744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 130857453863016) (lf 66527500738601) (lf 66527500738601)) (lf 3506533)) (node (node (lf 10773348921001831055364) (lf 9150485875051465343020) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893198023) (lf 1044936278015803404) (lf 13893198023) (lf 13893198023)) (lf 132507192058063) (lf 94567328596012)))) (node (node (node (node (lf 286739) (lf 1116992772206690358) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 100059853570102) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995510293) (lf 96766955749396) (lf 51132995510293) (lf 51132995510293)) (lf 1153054011731837160)) (node (node (lf 95118293049477) (lf 1080987063388209163) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1008923970718318650) (lf 1450033) (lf 1450033)) (node (lf 14967005387) (lf 90170691190816) (lf 14967005387) (lf 14967005387)) (lf 3195139)) (node (node (lf 10537312389) (lf 8855401011470265925660) (lf 10537312389) (lf 10537312389)) (node (lf 1441187618913386528) (lf 9150548940839411433544) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1062975421309026468) (lf 118759067680816) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3522861)) (node (node (lf 87971467526284) (lf 1053965465221333032) (lf 87971467526284) (lf 87971467526284)) (node (lf 57729259986953) (lf 7453178234893030866952) (lf 57729259986953) (lf 57729259986953)) (lf 1117024664621449416) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 128649974464523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940892388331929608) (lf 1053942375476887606) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 52232641372183) (lf 7305649325995941199894) (lf 52232641372183) (lf 52232641372183)) (lf 1859763)) (node (node (lf 1695883) (lf 1116978477548240924) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 1117024657037197370) (lf 1466419) (lf 1466419)) (node (lf 15101321431) (lf 96768029491236) (lf 15101321431) (lf 15101321431)) (lf 3260685)) (node (node (lf 14563860629) (lf 1026915279751708712) (lf 14563860629) (lf 14563860629)) (node (lf 46734143692867) (lf 8855401042256591503444) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526599) (lf 15570763880) (lf 131407143526599) (lf 131407143526599)) (lf 3162439)) (node (node (lf 14966579351) (lf 8412535047308448284716) (lf 14966579351) (lf 14966579351)) (node (lf 1044945627757707400) (lf 108860778528776) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1941613) (lf 3408255))) (node (node (node (lf 1105927) (lf 123154362794048) (lf 1105927) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 8265105215404137693238) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 9076798001593970114710) (lf 111060741341206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130775)) (node (node (lf 10805715085) (lf 8486322014807327686684) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1008923970718318656) (lf 1499191) (lf 1499191)) (node (lf 140752589668568) (lf 107763280150566) (lf 140752589668568) (lf 140752589668568)) (lf 3277079)) (node (node (lf 828750302433935496) (lf 123151745237032) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15369674949) (lf 9150666041026793046100) (lf 15369674949) (lf 15369674949)) (node (lf 57731273498697) (lf 8560262136579375169606) (lf 57731273498697) (lf 57731273498697)) (lf 3424599)) (node (node (lf 11476967587) (lf 954857684640202796) (lf 11476967587) (lf 11476967587)) (node (lf 15906414733) (lf 87970325725196) (lf 15906414733) (lf 15906414733)) (lf 1941677) (lf 9060220968))) (node (node (node (lf 900799099506311300) (lf 136348770959424) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 128649974513722) (lf 1433647) (lf 1433647)) (node (lf 123709622509769) (lf 96767358402586) (lf 123709622509769) (lf 123709622509769)) (lf 1153058410315055288)) (node (node (lf 1220629) (lf 1053928081825726492) (lf 1220629) (lf 1220629)) (node (lf 3959775259) (lf 1080990361923141696) (lf 3959775259) (lf 3959775259)) (node (lf 15504007331) (lf 111062083518506) (lf 15504007331) (lf 15504007331)) (lf 3277089)) (node (node (lf 18143888236557) (lf 1008916274136809512) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129453998121) (lf 3457383)) (node (node (lf 11611185285) (lf 8486457131592242069548) (lf 11611185285) (lf 11611185285)) (node (lf 16040845519) (lf 8191246158425383026700) (lf 16040845519) (lf 16040845519)) (lf 1080995317913796814) (lf 900814492534374444)))) (node (node (node (node (lf 1138821) (lf 9328656442) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 1008906378532044854) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102762974726246480931749908) (lf 111060607123476) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153054011597586608)) (node (node (lf 6346382602072256233604) (lf 1080990363735162982) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446953) (lf 1026943867054456890) (lf 62126769446953) (lf 62126769446953)) (node (lf 14899888282) (lf 972878685319921696) (lf 14899888282) (lf 14899888282)) (lf 3285391)) (node (node (lf 10256632915856606773254) (lf 8855446047466539712540) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033746499) (lf 8486529204579442917448) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 891820490707484740) (lf 57731273252903) (lf 57731273252903)) (lf 3359031)) (node (node (lf 6375612447) (lf 1080989262411497512) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745161) (lf 90169080578056) (lf 57730333745161) (lf 57730333745161)) (lf 13355938164705535475786) (lf 3539321))) (node (node (node (lf 4630585349) (lf 136347495383051) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 7896107283534492270646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311441748167) (lf 828759098526138390) (lf 119311441748167) (lf 119311441748167)) (lf 958565)) (node (node (lf 1433759) (lf 7379472334386467536924) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 1026930672914726976) (lf 1466515) (lf 1466515)) (node (lf 14967038159) (lf 1044936279626416164) (lf 14967038159) (lf 14967038159)) (lf 3244303)) (node (node (lf 12416376969) (lf 1116987273641295912) (lf 12416376969) (lf 12416376969)) (node (lf 11953868501719538221060) (lf 8634085149367948017748) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726941351) (lf 1071975470918910040) (lf 135805726941351) (lf 135805726941351)) (lf 3342663)) (node (node (lf 53330676293661) (lf 9150404810258172526636) (lf 53330676293661) (lf 53330676293661)) (node (lf 1486230763019452426) (lf 122054918258696) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 7584194661) (lf 85770966892555))) (node (node (node (lf 581639) (lf 125353654517824) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 8486511180285328752694) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 66526426882133) (lf 130851950936086) (lf 66526426882133) (lf 66526426882133)) (lf 16577650871)) (node (node (lf 11879587985) (lf 900805692213379100) (lf 11879587985) (lf 11879587985)) (node (lf 135801968320663) (lf 1080981565829988416) (lf 135801968320663) (lf 135801968320663)) (node (lf 1859683) (lf 111061815083046) (lf 1859683) (lf 1859683)) (lf 3195163)) (node (node (lf 972878685320429704) (lf 131948912001064) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 8412670170696942895236) (lf 9150593984532266614870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243881) (lf 127556905664586) (lf 62129454243881) (lf 62129454243881)) (lf 3408225)) (node (node (lf 12013854883) (lf 1035922479140831276) (lf 12013854883) (lf 12013854883)) (node (lf 129755929673868) (lf 828755799320117260) (lf 129755929673868) (lf 129755929673868)) (lf 62129856929871) (lf 117656804573224))) (node (node (node (lf 352267) (lf 1117002667811340360) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 963880277192015930) (lf 7449485359) (lf 7449485359)) (node (lf 14564384969) (lf 7453367395972985421850) (lf 14564384969) (lf 14564384969)) (lf 892989)) (node (node (lf 1243039678521843716) (lf 7896107269240841109532) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 4094124061) (lf 1117024657037197376) (lf 4094124061) (lf 4094124061)) (node (lf 107598678076773038304280644) (lf 891813893100847152) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863)) (node (node (lf 51129505521685) (lf 1117002666804314152) (lf 51129505521685) (lf 51129505521685)) (node (lf 127008023044291) (lf 8855491124144743727206) (lf 127008023044291) (lf 127008023044291)) (lf 128108608659657) (lf 3457387)) (node (node (lf 1026915284114751620) (lf 8412679162496524402732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1745107) (lf 127552744914956) (lf 1745107) (lf 1745107)) (lf 1076488969238724782) (lf 100064618348598)))) (node (node (node (node (lf 1204359) (lf 123151745236999) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 1080963973643714614) (lf 26940786663433) (lf 26940786663433)) (node (lf 118761551708308) (lf 130851816718356) (lf 118761551708308) (lf 118761551708308)) (lf 811091)) (node (node (lf 81605370723245044590002182) (lf 819740897712603164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 1117015860944044090) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510321693) (lf 8560181050895361425440) (lf 6510321693) (lf 6510321693)) (lf 3178761)) (node (node (lf 14429642899) (lf 9150666010240467468316) (lf 14429642899) (lf 14429642899)) (node (lf 15235326147) (lf 8855473093253559795784) (lf 15235326147) (lf 15235326147)) (node (lf 108203214755541699262988326) (lf 13289062470) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440961)) (node (node (lf 253975) (lf 1080992560946429992) (lf 253975) (lf 253975)) (node (lf 110514274869385) (lf 828759097586614280) (lf 110514274869385) (lf 110514274869385)) (lf 13355938164155175485482) (lf 3391869))) (node (node (node (lf 10000343173) (lf 109960491499584) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 9150485880549023481910) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311441649815) (lf 12349259798) (lf 119311441649815) (lf 119311441649815)) (lf 8121147479)) (node (node (lf 1187857) (lf 9150359765465805717532) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 1117002666804314176) (lf 12416606357) (lf 12416606357)) (node (lf 53332690018337) (lf 118758262374436) (lf 53332690018337) (lf 53332690018337)) (lf 3178773)) (node (node (lf 14563942549) (lf 1008906378532012072) (lf 14563942549) (lf 14563942549)) (node (lf 14295802051) (lf 8634103163766457532500) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394278) (lf 122058944790596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244363)) (node (node (lf 10805829789) (lf 963864884029112364) (lf 10805829789) (lf 10805829789)) (node (lf 1663171) (lf 828743704692031500) (lf 1663171) (lf 1663171)) (lf 15906726117) (lf 85765799510027))) (node (node (node (lf 1630343) (lf 128649974513675) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 8855464076158700388406) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332425) (lf 8781695096670051434518) (lf 53332287332425) (lf 53332287332425)) (lf 1693419988264583272)) (node (node (lf 10403094675) (lf 1026906483658801180) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1053965465221333056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 8191327237512327004198) (lf 7181492323) (lf 7181492323)) (lf 3391773)) (node (node (lf 10404224882845061103626) (lf 117653516058664) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 47834058006599) (lf 8855491115348650704982) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 127557845188696) (lf 66528037642341) (lf 66528037642341)) (lf 3375461)) (node (node (lf 8338730055520019054755) (lf 7822320301741961707564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 828759097855049740) (lf 7449731147) (lf 7449731147)) (lf 7449960551) (lf 126453166161960))) (node (node (node (lf 1400971) (lf 1053958870366240852) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 1053952271081603130) (lf 7449468967) (lf 7449468967)) (node (lf 136903762026697) (lf 111061009776666) (lf 136903762026697) (lf 136903762026697)) (lf 2097388)) (node (node (lf 10537312403) (lf 8265096193911231774748) (lf 10537312403) (lf 10537312403)) (node (lf 4362559543) (lf 8486457146985404858440) (lf 4362559543) (lf 4362559543)) (node (lf 107598678076773038304034852) (lf 1044936280431722544) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195179)) (node (node (lf 85837127663781805736230924) (lf 1053958868151468072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489772093574) (lf 101166881873968) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 136905372803301) (lf 3441009)) (node (node (lf 56628540153895) (lf 8412724198492798189612) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430134467) (lf 7453178241490100633620) (lf 14430134467) (lf 14430134467)) (lf 1657386792662171752) (lf 954863185621057590))))))
set_option maxRecDepth 524288 in
private def p23874 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x104a32fc6350cbd198e31a8662882318e420847799ae622f23bbc2f91ad513fe31b84fe89ef18dc27b44f98c6e13e23b6c7910ed91d3e3c8874e8df71e4437d47638f221d8a3aec7a10f3d1c1e3d087068dbf1e8436f46918f121a42361c7890d851cee3cc8dda8d1b1e6434647278f321cea392c7270e491c3e393870e8dcf1c9c373475b8eba1d6a3a5c75d0e951b963ae86e48ee31e0c3bb476f8f061dba39cc7830e711d963c187648c4b1eb4312476b8f5a1dc2396c7ad0ed51c6e38d872c8ddf1de4377468f8f361a3a394c79b0e511bc63cd86f08cf71ea433d47a38f4e19ea3cfc79f0cf51e763ce867a8f0b1e9433d46958f4619ea312c7850c49004e34a80128d231a44009468f8d1e004a346c68d002538ae06380511c5537ce06e80531be536d63428db484230174108421580ba0852109c05d0425085e02e8216848f01fc123423f80fe08fa120c07f0481090e03f82429b1301fc6c4424580fe09121bdc05f06f5049e02d8126812f01ec04b406f80b201ba0b4c07d02d10df602f837c86ff017c1bf437980be0de26dcc64d1b71366e1908d9a81ab010406a4e598b9619fa715ce2b00cd395e278802e8e171e0c3854e058192381272ac5cf04cd394e23a87018c9e19aa366c7010f121b34712c19b00aa0b4c712438180be0e02728c4bb1c9f0ff424d4e4d82560b1a3a1c71b0e851b563cc86d49c97036408b4e49839a07da723c3750895362e03f8d8a9c8b0164020806e943f29c41838a308ef70c0450f46b98aaa1dea04fc6b9013d1b6602a86d8927324e449d4e019c020222721c8c106062352362c7790d891cf60cf86d08d2f0b4c34b47338e5e1a7a38ac07b01020f5235bc79b0e791ace04f87150231001e04f86b30d6e1e643c4869f0e6601a400383668ee71dcc3d08e418f5e1a0a368c2d30da138fe05482aa9c7b00c404446bd8d7a027a71dc051023138e605280b7054538de1a0850e9bb71acc04f47879bb6081a37bc7a10f0e1892358c6b10ded24e61808938942b0c0c50a4df780a2086c01a80669bcf031c10f82730da11d4e17282dc8da3014436887530dee081400780051bcd1b4602886a70da237da374c09f0dd206f271ac30710291b6606e819900ee0bbc169815d1c4a379436c4ded8026027c6f6868e8e071d4c381472b8f121caa39bc71b0e6d3806700809e8d6b1ad404f4e33850a183a718c03300a2031c0b680691c5f1b040784e139c260c3a716c0d1054538ae70381b89c5323ac18088de9c4f1a8c3564e2581ba045a11bc2ef046d375e02e8dd69c4701dc11b4e219c1608ac70fc6fd0f25382e31a8e0a9c3b0be4148830e9c370b941634e1985060a8a38cc7a10e31385e38186b18ea61ac270ac0d104c20a8a701c07b01a209847014e138f1e1c7a708c1e10595383e32f8e0d8cf61e343d0879e8dfb1e0c37e469d8d3a1d2a6ebc2831bad36b66d684c29c1718ec32f478f8f221e3a35dc6bb013d1d463a8875d0f691d163d087449c1304141634dff8a9a361a360c6c10f361a8237fc0cd1bfd08e611c809f1bda1bfa37ac7890de9381e37686a38f121a8a702c055043e00cc03346ab8f361aaa701c045012d380635987990d5137fe03d803d012d37f635b809e9bf7027c1b486b71bf31e243994df780ce000c08b4df58e2a027a34bc697013d37963c486cc8e2b1b343c486b68d2f1a5c35c46998d321c52364c7990d9137660298035018e019c36dc09f1bb21a7a367c7790db51a5e34b86cf022d1bce6f286f29be7066408b4df182760b1a6f7c7990de51b5e3cd86d68e5f1e643974ded8f361ad26f5c0cb1bd306e404f86e99bb21ba26f3c11700ce1b246f2c7990d3d378e0dc80f10dd637863cd86c09bbf1ebc6eec7a10ee5376e37b809f0d321aea349c6ad0d261b0c0784711813e1c446ecc7990d65375e0e682108f03180434dc69b0f0136c6232856b1b6107661a2841c83af075c0ec86329bab15f4335469d8d3a1e526e9c1c3031d374632383630861373e15982c69b9b1944173866e9b731a146dc4dcb8246112a6e4c1d3005d371e14b8a029b8b073c02281f68e2f1eb438b4dc3817612ea6e0c2eb058d36fe2c2860e9b7b0fd42368dbb820e107a330c6350cc11d1e3c887469b7315e43354db781ae0a8a6dac5850cd51d363d6874c9b6717043d5c3c307a11dee34185ff0f561eb43bd4db18cba36be2608dad8f1e1e443ac4dab8c7211541f984109b4f369c5da4da98d0e19ca6d3cbb907162eba6d2c7351b471de436745238a4614a43194da1815e02d40174d9f8b6e18dc27f8d9d8cf61d8c3c887a283a707440e98632888f194c223805f07ce0dea6cdc05f07ce0de26ccc64d0ce1365e24286729b2b0aac05b81c681ab016406a806e9b27035c1554d9181f607a40174d8f850a17d2226c44d0c52111a6c6c1f503da00ba6c5c289048536260ea823e9b0f18d432f84f91b0b1e343b0c7a10ec1360e1288d818cf61c2c3c187a49aff173c33f4d7d8f1635ee3d687aa9af31a1c17484890cdd35de31686290a8614f4145821096ab35dc59c845716a935de22d8461165d35d631a86410cc135ce17d82fd13b522f647882f9117935c61fc83fb005d35be2da899e9adb35b422d845d156935b65598465159d293e6b68a3708ca293a6b6c45b08ba28e26b5c2950b72094232ec6350cb9) (q (ReplayFast.packedGroup 6 0x1ffa7c6c05f00ba3e2e27185429c2f12741f98dd109821d343aa478784e61e1a381c62d0c62077a36ecda106f51b3e1f6837a8d5f02a405385f682bb075c108400585de092c002815d0006003c70b40058dba1b3c38186af046e00140424e1784e2385a7c4c0cf0302025a194c3290c65185605180a10636012c01746118c2219f430a4f8783063bca25bc3bb096d3e16066806e9f071e343b084f69f03195c3194f7f86623df626d84f69ef70b946e747738ee6165a7bcc3c307ad3d7e2718f5e9eef195c2224f75856e040c1654f738b9e02541344f71867a0d340174f6f8b760be40f1829104b13db623e8eda9ccb020403f8e649ed7177c28e4f698ec61dfa7b3c1ff19953d9631a8465093e3a527b1cce917ce092c67f4f618b960d5a7afc5770a113d760f184fe9eb719343364f5988e23cca7abc08100f617041ea4f558c5e07dc1624c038e9610425fec75d0f1a198a5dfcc0317fa05bc5df4f538b8e1c527a0c07b00fe17347a04f5180f601f4088818c88cf119c7614e959d2a1a527a7c0af0156020403e8f39097612627a6c4db09f13d2e2b6865e9e93020403e83f709353d1e2bf866a902f1fec40b47818f021e127a2c2691e8702b405082aa9e8307c41354ea789be16d411a8ea70b313cfe73385aa9e7b18bc16547fb860e1fea79dc1cb0d191fee18087fa9e73020403e8e4e9e6f01ec03e81c50315061e08281869e6b1a742094f338c9e19ba798c69b0f093abe75786949dbf3b7c2084e9d8c6a3a7240bc81706061fd2797c28703aa084a796c2831e513cae0ed81dd0c653ca60e682129e4f01540e4868c9e4b042416643c9879219fa0d4c0d7035202f2791c3ed06fd3c86140825b1e3f073c11f4f1d8b6e3bf278dc55f09fe3c666c2865e9c47016c71144fd89b613f278bc6011e2b1a6c3c947338e660d9a360c0f10d8201a2711c05f0899385e12580851c2e388a1dcc59507713c4e2e085a89e230e4c20680690d8203ca787c68f0d411ace02986b29e1b01340174f0b89da3c2632a86329e0f02a405385f29dcf0f8c28a83689beb02ec0548213003601ba0d5c43f01cb06ac07281268eb30f9c7734757832637d408d42ad893a13043ab87590e8a1e3c20c8413070e187432e42a5855a029c1524f05812a063a781c5db0aae1802780cd7b0d0536a62448da89dff236417d8a649dfb136427c475f87e6114c209472d8a3a1cb43af4efb8eb61ed277cc6510afe3bde342866c9deb0ff424b4ef381be05a2778c4a709813bbe20e862d0a1107661fb81d89ddb0fdc20e446b88d63b6a775c6851cd53ba62de867e9dcf0c841bd4ee58ec61dd2771c6850cfd3b86317850e9dbf1d2c3d14edd8d0e19fa76dc3f7083d3b661e18e809d3716cc74d4ed7865a36ca2cdc5b10b353b561fb84229da707c41654ed18b021422767c09507b13b1e31d84e50786125476385a6889f048c32b844e9d9b195c16e4ecb86961092764c68909a93b1e2e884a30d053b163c287710b393b0e1fa841e9d830d3c2124ebf85660b2275ec34f0a1d3aee32b812305b9166e2ea859a90b71a2433f482d90b620b275cc4e50b4d216e180885a9d6f0f0c24a4eb58eae1302759c34b08393ac6274802e9d5f1d1c2094ead8c761982755c61b09ed3aa627484e7005d3a5e24f8e969d4f1dac3ce4ea588c2104419683d89d470fdc24a4ea182220b2a74fc14503113a76706865c9d3701e403b8e929d331e3c3ba4e9780ea01cc17d81b702f53a563c786609d27136c2ce400b9bfa002c1034e9186320e741bc4d0b82e60212683c4eb0b4d1cce39980689a07341c68583931a05341e1c4838d1a0d12de25b8e8f87fa1252746c1ab01ca05a2745c5cf07ad3a2627585f29d0f121c2684e61810a39840dd4e8581d205a221cc1271cfe056421c84949c570c340ca8e2a9d07067c16981169d030ff425784949cff049c21e81589cbb07dc15a82c69caf16fc72e40eb82d203ac24a43a980820ea4037453589e6395a297c52f0a6a18ca73ec07b03191bce19283230c6508160e48df70de6081273dc2b3058939e61f583809cef171c73ac60d0cfd18262e386090cfd39ce30686670b1d39c62e085ac9cdf13942844e6d850a0a8a735c5c70cfd39a6177819b02b9399e2fa85f31ccb13ac2d6446988d20fd40ec4e6386260d9a2f1c5e30179398635586ea9cbf0c7c1ab4e5d89ca16b272dc5bd0b59381e70381ba9c971ab40434e019c0203c271ec6a10d56021a71dc5f90b1138c60e981f69c031b2435f40138d8a004a6f3c3190701376e2db875c9bb3170433f4d959b3a13f26c8c50706ad35ce35f80f09ad71a4c04248bd86320d5a18fc31f063a18ca3d6c249012d0b863d1875b09810b6616c862b05c11ea60398e008f0f01543c347a783263762223c44708911e960848d90846f01dc11b47a181b638c23cfc5491b4d1e6e06b8d948f33064c7254791832638ea3c4c1931bcd1e0e0398e3c80cf0144033406980a201a227dc63709f513f631b84fc82bb01d40ae420580aa0812044c0730111057e03a815e86d7015c1b5436980ae0da2042c07301090ee603c83b886cf015c1b3436f80ae0dba1b6c05706d9082602a8208840f0154103411980a6046208dc0530235045e0298116876f01e41db408780e6021a20ac6390829106631c8418882f18e420b44138c72) (ReplayFast.packedGroup 6 0x87c13983610f52301c124850703ed202e02f8c15006a1a760a287568837216441582ff1015080e2ed851a827f1a7433140358eae00d420d8c10806b01643ab81570706017402d804f1f620f846088ba7187e331c1c781a1085e34bc3ea813f1966325401a821b018e019c34f872f0d92046c3c880090022080c1b74ba397462e941c98d1697470e341c28ba29b4f18fc3304bb1836e131a3abc15700b21d5c3ff8da71ec22ed47d284a31c4601642148fbd110604f45d84fa580be01645d74f618946388c02f805b1f4a36447dd8c491a1210ac7b04fbd827a13427d2c4a31c46017402d838d19b231447d28d0e8007032410f82730e761acc34f800300cd3e962178f61843e1f5a6d3c05f0da230541c68c18976312fc5c947ff80be1ffc68f838d1a551d5e02f80590eae1f64306878918361e7c5d8478980be01642658da68eaf19fc388c5c70fb1132e1c68710898b01645da41578eae3d842658157098a1e241c68fa51a553d862658157098a1d5c3c4805f1f4a347a3c4c6890f123d8402f87d91a113d86344838d0fb2343a3c4c05d1ec20e3466c8d5d00b613346518c5105a61e227b0cd9104e6087c3f080c90e791f8602f805b18911d5e26281570996017c02c8baf00b22ed43ff805f00b21e7c7b0805d00b62e6c5c6842d05862e5c7d286890d0e13343ec8b93174208643f080cb009e18ec705878b1af61a0c1f1830d0f761d5a7d2c13d09a91bd62e4867e86c309cc0e4824d0f5202241b086ad0dea081a3c3c2190f0d3d8602c8bb68fb302cc05182aa898b1f6402c84c509951f6626587d9065a3ef23ecc15709960e0c3ec84c9028a11f45c58d189cb3008c00a8f609717008c00a8e5906ad1f660a28d2c82af055c2658b8b1f4a1f6402c8ba7099605147d247d9871e1f640a28d2e8fb30e0c02e8fbd028a106c3ea87d9198e086c6594fbd80be05147da4fa59f4a3ef2780c65d1e021e2a7dec1570a2a224402c887b08c62ed40ab8515112221ec2318b8b07060e3c7df8d5f00ba1f547de4fbf871234f2410c30110412e2e0ab8b8b09953ef67de87d89f4b04342654b8b80be017402c8d1f19a22ebc1618b8b1979364602f805d19a1306e6a383971a95132e2a286d1071e307436881570996306c1c18389071a304c60c80b5016236446038fa50fa9364602e8c091717086c3ec44cb87061b441c4838d00ba008c00a8c1b1812304c60c84cb180a031c23e87d506ae301c27a8d908da301645c5415780b212f40ab86d1171537e639a8df91b4637f400481188da312f43684fb9870e2eb27d7c4db0b6613e2368c1570da1221e271850a901f18b4313844a8da3145402e805b00b22e6c5c686d1176a119422f845911022234443865705a6203a368c059098b05145d342ad8b1e1634271850e854f02cc051860b0b1e1734153415782ae0ab40a28faf0a920ab40ab8fb9071a3efc33187950eb61314161805d1f7a1b427e0c4d909ed1b46063805d00b6314466c819304fa1b427dfcfb9071a0ab40ab851500ba0b0c3f08fbd997e086c66c4fb9855a14547dd846508be04344404faf855a055c7d78fb9028a0e5c7ddc05f1a8d3ee602f8d4a9f5f0e340ab82ad028a1c461c78d5e855b0ab42a2838f1839151602f8c148a8315143138540855b017c60a81570706145402e805b009e00540108389071a2fec6048c1318320ab41a78faf180e07dc2c782490b9e17e433f860d0c0a052c6078c1f180a032410f827305360f8c0c987b90e213ebe02e8c0900b62fec2a4851504363ebc60787b90fc2163c33186070f2a307c3ad83e304fe1e9c2624faf9832017460482730192086c02d8bfb029630140c986d0855b0e341c183891826017460485150faa301c10d82ac82af30440ab813f1a56017c1c68d1e82af016c02c81571f5e0e0c28a848d08363ede02f8fb59a3e3ece1c48d189f5f0e0c02e8023002a11b47d88389071e331c64a8d191a5e031c1ab87d509ea32cc6c8c0351f5d1f5601180151b210ab63f082ad0fa93ec602f8d1e9f5f072410d8df70d421bc40f34fad8d3e1b247414fab8c761a0a7d4c3c30b4d1d5e169827d0ead3e9e21384ba9d9f173c7674fa588da12ea7d1c317076d3e862e285089f3f00dc03483390e521a827aec5bb1eb93e761f98dd09f3702d405884ba9117064c39d4801911615e44004f998b9a19fa101cdf70d3e080c39d4f9787e610427cac65105ce200a744c297061d32ae02e8059173632ac1128cc49a47016c1698c5099c702d4058805f00b6338c25d488780be016c1fa844a8fbb146410c87dc8a2b0bac28a8d231a592006443880103fe1f5a691c0b50162017c02d84bb0c9e338e1fe844a8fff01645d345158a2a19a405a80b108f21d5625d8d2c8a2b0bac23c8483091611447c987550a2a1ffc40545158eaa02c405a84790976120c24584511a46338c744864906c61452744c3031075338e18188588eab02d4059805f00ba193433685430a8a1a147444515816202d425d805d1106221c43c849d09821d546bd86830a3214546714d2380be348a7c9c05d00b60b627c8c05d00b23e447c98cab04462e5a7c9c05d00b208741138b9a9f23017402c8bb919ba086c6604f8f80ba01645cc8cc3044a32a2770c21f043632b270bc5cd03e23b84162480380ba016c15982de8fff1ff440188011c2e))) (q (ReplayFast.packedGroup 6 0x1a8c3dc8dfd0d920d7c3c84021818e0e0c01980d9009e31141e786bf0d8a0d8436486a50796019c7028d0d00f203ca00ac38307120e3c01980d900ba008400a8beb17a62fdc62286690d8a1a940ab8e0517c100561c7838901b20e0c02e809b19ba0054667409b82e601cc063803301b2013c04d80671c0203ce0c980c7006603643cc879103fa07ec1ad835f1bd90086063838f0066036402e804f040e03cc66e80211981081e06380b5016201745e98bd11bee1a7c364827d0f223e9c5fa40f38cd2031c1c1803301b205cc103824d00ce1a7c35086c91bc21e440798427080e1232126c1571955081e33480c7070600cc06c804f0042026c70281bb82ae32ba04dc17300660364717402180e6008201ac38307120e3c01980d900ba013c64d8c91194a026c5e78073018200546478021839200d46fb835b1e1d00560608033002a00842838c4503ee1b0c12486ad0f05026e02e8c910066026c6478c45079e1b141b086a51c0a324a04dc05d192200cc02781c9079e0f2c1b08ca1192601e418b8f0f1c0900d60e4821b00e603046fb869f0d9237bc793811906ba026c1034023891211f425e838307120e3c0a5824d004600d40f28d40806b0e3c05980a300ba00540f28cdd194a00d40b5817317ee0f2c04b8e151aae09747c88cc100f20f6c13c8cf2806b064c0638033016600d40dd8f910dd63854355888117ed07961c18156804700cc051805d004600546498d111a0a3314063819306ae1f5427a8caf043637dc0e480350d4205ac0b986f117c21eb40f2424d88fa0e3c1c48383049a119e147805d043e337465587d5199d0936064847d071e0e2401980d90706019c34f86c904fa09346a08d63072f39641cb424d819200cc03386a11bc21a7c239847d0712052c06c838300ba013c1268c450f721f5c6678c9b06be09cc445424d819200cc033869f1bde1b2406c805d08ce0e246678c9b197609cc126446781b2032401980670d3e1b2413e838300ba39647418cdb072f132433f424d8f2207241b18206840b000c06c808901de0e0c02e805b00b20e5c1c6803307121e2466c8d3d02a2093468780c91c0a087c13986a11bc2311465f8d2304090936059824c872f022400180ef098a10b4233839711061194252829a88cf0224262838500b22eb402e8b9b0f12000c216829b01de0e0c05986a7099a1a1c26a846705d2212440087d70bf20a5c6c98ba088cf017402c8b9b016a02cc011801508ce1f541ab8b970afe15d46c985f517421f745dd44cd80b203bc02f805b111a05442268467099a2e2a353c089098a000c21680ef08c620aa34ec78f1c151296175888c872f017c02d844d1d86128c28a880b08be118c448424d849a0d8214dc05905362e9a100c03900e603640c9888101861ab43548de50d221cec1008116853702241c78d2f0536032467d8e770fb10a6e044838f00060e0c02f805d002a008414d87ff1f6a331c6978df71c0a32cc67d850703ee098c739867e85371a7c364800300ba016c61f87b7198d09f60d0842f023102260448fb083cf03bc0aa408984fa3e9402f869d1a1230bc1c1871100063e94019805f0046005406487e101b202241cb8d91043e09cc702869f0d421a9c6f78de10de21a646228cbd0392081c289829b06ae13d40f3429b81460054203834f01e605ac04b82491c760a6a1cbc05f183502263f080d900be0174044873d072e129466a40898fc2036406480330706017c6c88e050d3e1a8436486ab1bc231145f68089182531163ea840701e930be0a5827c9827017c02d8c2f0f6f0364741471184fa3e9434e805f00ba016c0a58d0301921cf41c98c450e22333239ec0c900be017402d8c4b19a61c4610f82730e791a76388869c8f4f34ec1ca8d4a8db3171c2e782a88d3b0d8402f814b183509f613e805f193912967d68e0484fb304c13e81951f4a000c06380330706017c02e805b19a2312468480d91c0a087c139869f006a1b2425e87910d3a351c3dc84a484fb09f400180ef0166028c78282a284fb304c7d2800301de0e0c02f805b00b21edc0a887a718f6016c02f8c4900ba334436c827d09491b6602d805f1892017466880c71bee32f479086d919d9305e3348156894b064c06c80c70066013c34f86a10d4a1b2439d8de10dde1e4407981bb084e101c25e84a50a2a1232609c0030162017c00f816b02da05a463d47a7803e02c40b4427984f21e9a604ce271c091a4e0b986931101301e05980a3054522060b98880974b00e4440c0c3010d21ee32b82e290f306040a8482b88a2017c02d8edb10f2113425184af0a2a202e43d846511011ea63448e6a8eaf1424368c62d08451a76215845908ba1454448460b80b22e4a303c05f00b22ebc7dc8bb8849b182c6c94003800601641268ba68a8b017c02e86530a850a9e02d8059171909360018757028a1b4201ace0700cd000e01a80030d3a1512001c0031f6d0226126808884ff138c28440358006017c7da875700060e240a28c12800700d43ab81450005055e15383608007202c0ab805b000610bc5fd400382ae202c1f0805d00b61b441c78c1d17f630240d0827f17820f2c1e78c1706c2303c03c804f00050d8673a87d884ff00c40608361181e017460480b30146013c3ec82a30c0e092460f827f0f510d86060803100ba302402780150042) (q (ReplayFast.packedGroup 6 0x382a68bc5db0aa617fa1f6c5430a7e0fb41bc4b938b962e4a505c48b1b31280650585b90b6e2802505cb710b76282a686c65509de18ca1c8c56512b50e2e1c8838b1a75342e6d686609a0b0cb42114d039b0a197266ecae3093e23ca66dc5c509c615cc2844ccd8b66333266cc3f7009a012421146d98c1e1b643084cd79b5e198a66ac5b31e323df2601cc311bbe334a3b3c5bb0eb91a5e198869718061d9a38fc7630e3d334e2ef86430d0533460f18d868ce71a142c28672999f118452a4ccd8b6a27525fbcca517ed33162c2848b0ce533062538682997f0a8c3084cbd86c6156422e8cbc919712744654cbd8cc21e4c65dc76f0a3532ce26c8caf8c7a37fa655c5110a160d4c758430f836e0c3a652ce330c2d32863ad8ef085bf195416f470188f21c02648c64f0d0a3d1a647c6391dbd313e32b8123089105fe041817e989715e43364c498ca60dd42224c478aca1a5a622c4851b69304e31e8c1286530c9c194425d8ae6305c2a0861104ba375a5a8c45708c22d42618c4df0bbe165a617cd8104ad306e6c28662982f138c2b9850a9827153432f4c098ca614f25fbc3e90bed242622b890896a7115c5a94bf589b616cc5f6cd9d09f12fae2b8855913252f86329854697a73bec2604877800621da41dc003107521d6001887497a311845d28662979f15bc2ff4bc3868e3b3a5ddce130cc12ede2d98e92976706fc05e4ba58f1a1d147524ba18ca611125c4c4df0c7a1bdc5c4474b8e961d9a5cdc1dd039e142a5cbc553111a1a7634e87b097270d1c7af4b9188ae3a525c6c55f0c012e2e1f485f297131e3432f4b0f8aea138c440427f8aea09fa57ccddd11231df42ff488d8c86176c341488b8c0e180410c851c9017202c5a548838c9e11d422248818c9a14f2415caf30bb62bb2405c5db168920062ea85df168d1ffe22d846515f1081e2008632840b081410347e18b662b6a3eec4df0bbe167a3ecc301154d1f5e1988daa8fab151c29f857d06f11ee602683d88f6f0d4c0f9850e8f5b069405e479f86a60f623ccc75d0f231e3470547898b6e19ea3c3c5b116e91e0e22f846116351d7e31d8d868e7b0a0415547339d32166a37ac6370de91cb622f846108a62c3a388c5b10b66246a37ac5b309b63b12378c63b1d291bb65be85b716e5001613a80048dd7030c73046ab835e39fa354c5c11d8d001e01d8006809f152c027400b8a9a002a101c64304051a9e2ad8f6684f318fc13c46a3871e3ee234bc5b31efd1a3e01c8d0a8c171a2430b423784f608da27ec5b309f9181e2a58f1c8be312743af45ef80a61e62266c6871b2d132e2df8eb8898b1a1c7ac44a5820a3dea01ec03d1f09119e1438d8888770fbc14480bc886b0fac21d8e90872f0734108436f9b0209521b5c70704a90d862a881e30b763bf21afc55103c616ec1168efd0ec21be2003c40d01e900060038001001a1cca1aec1cd04290d6e27285bf0a150a9e189836a85373bfc17982f711c909f617982f711cd09e622b83f3086907f62b081fc84e7195c32a837c84bb1954271853c849b09342a9856d12e509364bb855716410816102879e840f2ee4102c4cb183508060fe8b1b0ada25c20fec56f0ad626620fdcf690c0107960e781f6839306b477941bb89de00ba0dcc63b1e01055e34282eb0cd903ce2e084f10782169a04ec6890de9026e01980c900cd02262f780bb0be1013e26c8f1d0bb61cb201ac2830425008e0238096801718f426c8f830cbd000e02d80890016000c153838d18a1000e005829b0006016c0a58c288007016c005829b0112000c1c1805d006a00cc1c78023186231545e1866902ae22046048c3880470e3c02d805d004630c462a83cf07960d846278c3907b60c5c702869f0e4e0eda01ac0590016016c5c6402380b60a9c1c48c46803f1a0c6be8660802b07243c3400b840a000c14d80890016005400f83830296036402e805917662e6c5c983db062e064c0118ba1006a0464369873706de145c60b8bb8806b0164213842f176e3e6c23e83968047064c02c8bb307b601e402e8b9b01b2013c06582730d2d007e102801500160a6c0a5800301b2022402e8059009e0f2c011803517362e4c0c9817301862e9435686ab1bca007c08c809d06b6080201ac00b00b22e22011c05900e62e22010c19301961aca00fc6cb00461ad200ac00b00b200845d082050536000c01a80150296182c065819301b202c402c801f1d06379437681b902d605b40b48b90806b016400580211742081414d814b061a182a011c35f02310086005829b040a181c33481e4802b017402c8b9a801702241c78389000600cc102829b029603641c180b5016201740118035018e00540058cdd199e19a4010806702ae33146558467188a11b435f86c904fa12ec66d40218712017466780d90d3e1b24393879106b60d7c1e583b719ad002e06383830712013c0058021013619a40dd80f302ae34120ddcdf7037503ce04d804f001600cc06c869f0d921e441ad83cf07960d846868caf00f23c9a04dc0c7071e0e2401980d9009e35047c88cc100ce072434f86a10d920f2c3c88d5706b601e43474021809e002c1c780211a220984603400b8326031c06c8e05043e09cc34f86a30d9237bc3c8836306be002a010c193018e0e0c1c480d9009e19a401081571a0a381410f82730d3e) (ReplayFast.packedGroup 6 0x1ec02381db0bee0d3c1e58ab503c20cb401e86110ba20d0436782050dba2c542528a1186060c0450846dd8dba2afe17a82f914c52ad6228807b008e278c12481db0bee07b424684a5156a034415180b30682405c0178e591c1128761808a1c956b076c30885d107962afc55a81be957f17447fa8ab5803e128c74745f78b8a142c81084e5014602cc05a85f7197d1b7636e8a83957e0c0454146dd810618ec00f866109461e3438387451abe2bfc36e841107e2125236ec675093a096455a829112dd076e2e28e750b8a076c34490070c25076e1a789e30796076c72b86dd20362b8c5668a7315e22bd431c849d05ea177c753501b962a409a36ec1db0dba21dc283804700f6406a36ec3cb1cae141c2a48047204e11443968105094a0b2c80586310c560ad415b84a3088a0c6436e50278a920f2c72b85070373041425282cb037218c42518494a02b0c6480b41db8796076a49cd015127106e680581b89fef1714122902309953b867fb8b951dc232a2728c46514e9279e56683011519278e023803d00f6171404a8e51051e03441518341016602ec1bd9027202e40840f08d8d01fe0b1c2528e59040a269c4f1892713ce40a60ff855b1c4139660b28e58a04f39442e28e74a03b195c1034e51879640742e280950c2e1a243088047007a01ec3f7902103da140c811834f068236343678e51094a3a3c2468205134e0c1c4dd50259fea2772811c5ad0bca08fa810c50b0c5e139c27482cb203f03fc0174e5182ca394280ec507012a011c03d87ef20370d0480ccedf202f0ad415b802e8de318d437842bb85720aea0edd017012a09140ed85071dbd2e2631a8b88a02f171426590078c0a19fa7fbd0071fed0aee15d802ea02b0c0c18389488fa7000c3e950138516084a728c3ef1ca202dc2fb401f8c76007a808ce750a1506fe53983071465058601780bd037e05840c4500f82ca126a806c343020e3dd416582b5005d06e60dc900f060e4032807ca2f0bbe28b2806ca6f0bbe29b2805ce0b0f160c041818d7b143a334c50d50098d0234c2803c22504322e62802cbab19fe087c66541019ae200bc080841ea007128c34e5001812a0f527ffc10505993ff631882da889f113c2464a1586022852593cb2714992c5658a8abf159a117c5714b15962a118c2308ab49ff707142684ff988c629da7fbccc31dc22e7a000c05700013fd6181830114413fce5128bb3860e299240cc3011031038607080e30c65070e0e18bb29fdb3fb46618223173d3fc61268975163e156c5924fef85d20b6a7f6c22104522e627f5c1f10a1d1a7634e8faa9fd318ec205c63719aa102c3cc4fe7838a3a1a7f2c1b109a90fae1f583b096173f94231845716153f96580845d16593f8e558845d15813f86329853e9fbf04140c4806f01ca05423f7c0030fdd3f7611983b50b393f6e18c837c9fb3136c2cb4fd78aca159c2af89749fab195429f4fd38ace259a7e8c5d51e2e198a7e7c4871d913f360e284d49f9717547c14fc9828a1352622c651188910ce32284330d053c6678c8258882b03bc20a4dd58c9a37527e3c1c51f8d375634384851ba93f1e343848509a9166626f85989f8b0c0c4d74fc388b62ca27dfc6530c6606ee27681ba9f7734340174fb992c20c0c49f4fb78c8233427dac33f08451d4601681f688671d442194fb18abe1a746c84cd189b616cc6684c1b983613e27d6c45b08c227a27a6c5b31e993e162d98f8499a3159c6684d738d1a35ca7d3c5d10a813e962e383d89f370ffc7854f359e6a198a6c2c56712791c6e0f18d850cc50cde38d83369f2315342b3898c9f0b159c7a64e2b843e38aa7a6c65d1b0b36147a64e118ec21d147a68e1108253e0e2d98563052e07ec7a64f7f821e3da6048818e9ecf1d8c30347ff88a61ffa729c57d1ca5312e342865105ce312a708c0ef1c2136d632784751b693d860248e489eb30cb41eb4a03852e280a7a3c4750ce1280e2b18600940328042d885b50b66280a793c4db0b313c7612b8f198e1e1da21b7c29506dd0d7e0ff835e9e1f137c32485d30a3b07fc28e4f0982660622780c3451af93bfe379838097eb18dc5fa4efd85160572778c0a909753b7e08282ca9da30ffc6c64ec7852a0a4c4ae4b578b72154c2ed8b569d8b0ffc1b8832a9d730a4c3004eb187fe18ca752c5d51a453a7e1da832d07a13a561738dce9d27043c0fa82ca9d23129c4464e7f852e24c273ecf710a1139de174867094932b241818a489ce70a5c3004e6b852a1802730c34d0a1939660a58e9e9c830a5414989609c771d747204c0989c63022719c5c51da138be14582109c4f138c2864c0986ea30225c8c63f1721384e2e28c169c0f36bc330487b824621ea702c5d50bfd37fe2718f0895ff2bfc2ac855b12d52bfe57f857112f937de320863d148d1e7e2e580910f3d2d5e1498d2296770a4c1284b2794b6117c51f413f827e105258acac308ca2ac2583ca4308c628e257dc3bb07a11ffe1f98c8e8e5b2bec39687ff1bed2bee57d8b0716292bee5938b3b08ba2bea583c45708c62c1a58acb1508aa2d5a6fbcb3108b22c126f7c4df0ba616626efc6351d2936762ea81b89b3301f473e4d978386063c06681509b27190431f8a269b2317547d54d898b6a16c44da4d81894e116c5e98faa9afb041c24084249ac717147714d239e2e)))) (q (q (ReplayFast.packedGroup 6 0x40b62b48b74a057037408c50279e5608fa811c6c301ed1ba613a86e8806300c4034501d835a05a280dc68709a90a1e27185750a1507560ea8287042140665b28b3d08c22dba1f3c3e706420e026c7c2851c7e363a7efc5bf1fbd4046029805505a940361e1849a842f0a2c10b500b821a0b32238c68708e13d1e3278f46a00f405c01780fb058d3bde1738ef69e6b0fcc22b8f349fef0acc75d4421821a12042104ff585660b6a7f5c1f905b53b4617b875c95f3136c3b287711da213e22cbcaf90b2d3f8e02684649d770b9475d4ebd88ae3af475641a5834a05a27f0c3db062e0d9a788c0331e213f7e27285a89fb307fc2904f9f8e6a368c08c4f8d904221ac28a864f19bf129c42447f186021fc262cc05d00b6337c1698c589f03120476d4f7d87e610c27bcc5d1003d3dde1c48d409e4f0d2c7194d0b893a11846854f159e2a197a747c4811d1d3c261578624989b176c6264ed19c2a07841198266904320844274ebd8f1a3ac63a28f9690071954401488b89b216dc3d787b10f661d843b6869b11153a9e2b682930b72348a747c34b1dd93a2e1898f9e9ceb3cac1234e6d8a72404a027c643009d11c632784708c0b16f43024e59812a3a2a728c5b31fb138562d98f268f6f173c3db4df98b663df26e9c5cb1d7935e62e08f788d1f030c34741eb8b9a07aa699c6511af132fe0298df8989f064c0994c17808237223b3c6370ecd2ff631b875c88e311c433541a9850a06a25cdc1b7093e130a1ebc07b01020f5a593c07d0102126a583c2bb20392bfe0918c4f0c623b3255dc4e706861422002c0c5000921de55c85df157521ce317862705b914de29b863282c319542a1411f82c22c9a080c11f020207c42e2826d10e60a7c1358e7510ed07ae27481eb0a1521de5cd824690e71714272901090e3195c75842e1894e0b820dcc2b31e1504060dc84510b8a2bfc0888ec310b6040443b800310e6116c4384aff8372171442d8b0703722bfc58a4b07962a12941818b2695ff0c042004ab58bca1d643094a3f846a094243acfe308ae118c5594819895e3bd2141c06f02a104062e281111b320a0c3f7811f0202063a141c4230c5a2062080c355201a07b4141814b020120663f784230a1e0fec6c647ef86860fe421146058bc216a2103c653040d06e608f85c507b206e443b811f0b8a1fbc30283d48fdf0d4c1a0811f0b8a141c1ea80812031106e4e5830113b906e608f81b9083618142e283d48d5f298c1838a228cb31abc30846058b8a28fa20dc83b000620620dcc11f0b8a106c0dc850707ad06e620d85730a9218140dc441b823e171420d850707b1106e1da85490cc61e346ee85730c0a171476f862f056a0adc159850f0f3e119443a87ef156a106a232c08108c9181627285c50c0a19642854ae3820a374a302c5c50cfe1814265c3c309952afe1818301134529fe24e84c68547028405682a2947f28fc27383410a1128fe04089e31b1a32aa4f1c0ff02ca06323fec5411fc2366a3e9c3fd1f01113e2278f768eb30a0414285a88bef013428445e9852208c225cc1cf0489119618d802e8803100453c8463150d10062308e508267036408c411f80f61714099811f0222108c31683f907f6143c6c684a5000620ec18187fc82c32c1c2328160851b17a480e8ed083b72ea467e821f1991047e2e2885b0bee100409985c514fe1f4c228872d162a278c1fe813319b601ec2e281ed048a12dc1bd81db0a12189c407844519c6047c6c641db8b8a19fc1fe813319b61404302860d0bd20d74146854900f6022c1e884b70eb2076c25184b9201621dc05e41db87fa111471181da8fa729fc2fb8401026617144f1807b0106078402287d31b1a405c07f8165080a28fc16347d38fa620ea55ac5b5186129fe20081330b8a13942878659878619623e9c7ef00061f4c1488a7e947f3c240764a3988a2113439649e38a1e18bc76f46cf8c6a2ff232cc4e50b8a132c2d681cf204517de09985c50a0517a61598f808a070efc1e84401880218bc0f88ede880317140998fea84bb34cc3408d3683b70d7432c828d017a12e40b1849682c328d451c8461147d04ce2e281db182e15cc099868903e2140a099c3cb03b615cc023807b0682100409980b1016a3e3425d8629092904ce2fb807b008e076c12e82490682100427185c5182e07b404585731b1a405c07f81330c520fb40b08e190c2104ce07f82c71bfe3f7c0c0813301d9100627185730b8a305c2a286531b1a405c10342839b1a405c200425d8d9e076c27185c5182e15cc1a0808b0bd2385473680bb050609722f4c6cf0fde17140ed8c1700f615cc0f683411b1a03fc023808b0c2205862f485e702c1097612e8fe106f117de1a785f68d9f1b3c0ed48798caa0aec31946cf8b8a07c460b41bf9fea06fa2fbc1db09c615cc2e28c17091a194c2fb826101a20a8c2f482830a7d17de0ed848d0ca6138c2b985450b8a305c023807b03da129430885e90422150c18c8437040b405c31941db8b8a278c12481db040a1a24281c617194a38b2200c0ff058d08164f1824900f6011c0ed85f70a0607b41a783cb1fee395c55a81e1007a020c367828f01a20a8c05980bb0682405c017837b01fe081453f872d0802047c43c80ec94ff29fc7568a8294ff2afc3c6870704b216d455d86dd860229fa367c9e30492) (q (ReplayFast.packedGroup 6 0xd644f0858313ed0d6630383591fee1dfc2c18fc48c0f181c3b683588eff0c0c4d3476d9fee2afa303c5b708a615244f0892b05d615f44fc84d90bb618043be877f0ec21db4303851d03c239ec4d54359939a15f457f89d6840726dc44890a508a215244ef85830afa27b449489ef09b216dc32185db11161804660888d0efe27a4251876d0c9e080c1fe8358936f26dc23089fd13520c1c4de49fd936e3fdc7d649f18b7e41724dbc9f308a627f47fb9024912342944f8846108a622444fe8e7f1fee26da73fc9f108c2429444883071395249e15886f6912322442be89cd052e249a448c453112224ac14b89d09123224473f89d691232bfc14b8549124e160c49782eb0b6e176c181892111221d8430390a783c239ea57fc4510a9227342c189d5124a16dc26c82eb0c86176c445888d09462bfc2ff89a50efe1db428e49f18bf227c44e750a588be42844e750a39b9e3d867b08e7aa1430c044de45998bbe166284fc2e91e6711e4799509d88b6369a72dc5351cb5090627290690b9641746bc81cf008a097c12042178a4e085a84dc3472071426684c88b505e622ca84cc2f905ea235284bc2fd05f6274a80ac05f20290c561ef83148d9b1bcc1bc404b8096397a023c0471cbd0f7620680f6876f0f741db423783961b3411b5095846a37ba7ddc2b303723eea0e4c1c91c9d424e75481f120e1424620284031b19423e3448ee89c8f11dc7234a27942a289a7d4c5c11f5103ce016823f048a0a24079508d88c23a72845c4f320d107ee2b185b90bb607ec1b04f199e3213e2844c2f71bbd387e24586510ce117962b68f4b1c3e08b22f1c5e50bc5421e80b82ca9e7b3cf4286435186a2108a730c4e30aee3982164c2b305ca04241645085821e0b2a1bbc12308e621ec106908120fe0ffc1bb844aa1030b9473d507f85ca420483f508389da0ddc29e5081809201040aa507f805e03ec7bd487b856621ea83ecce905de31d283dc3751f1541e615984e3051a384a83bc6290c620b7283ad0130b51418602e9060a0e70adc07f8ed29bdf16c46f750718b9a143a837c5d11fbd41b61968ecea0d70be43b35069878639c2833c1ef02260b2a120c097014e36cc12050018cfa0f426fec5cf20010ee60658dfc862b0c541dc43e9811217d41f485aca0cb17046835063814e0842830c1cd1e19417e22d8461158137d60ea8dd704d5075e0eb8212844f01bc6fa82269bfb09dc6fe505d89ca143a29bc5330a7618ca298c5310a6d32fe063806886cf32fc1b350338da61cdc1b65005956e0c0453d4317862e0da27f6c3a30a5a37d41bd4f0d863e3c322f9c3ef0be52ed669e838917692f3623089a8977f2f345df4aeb860225323ecc7d915d53d565628a8986022a2277bcee314563b9e1838a6a9dc70c0c1808a18910340cc181888099972afc4d28cb7860e26e2654ca2917330c1c5344b9586263b9a4b7c193085a046a113c01d06f5088e4b5846112dd00463598cbf00220d9a10ec21d196e332c10d8baa843b089c111821d1729089e6548227173107060e084d09d7f3fb48024e678602286e1818a1692973d3c05e48b785f60bcc46b489982f23dba44bc3011295224e17c82fb116d22061808a1a8087010c037401b803600b41ab486f8b7a3b8a40dc301103520a60828d9881430b9475f40179ea6028400b8301105121a6040807f1cb5104e1f984570825215e2e5834f07ad20d623d8eca802f005c42b855f10d120a600b88290abe20d23fdc46d021a3b0a3fac08100fe39c200bc0171e9d0e063fd87f4802f005c05780270a9220e423883791baa0e023f1c6391c751f7e2e18e648f4f18ac317853c8a9716dc2d88895209a226a134c549071e1e9a00bc0170143172c38a40258ca23bda00bc817002e009444988990142225c2b187de814319442a48ef6804b205c2a480250aa2152c3f186511dee21a41808834804b20a41808856802f20e440b864d015e02b4050808100f6005c03f80250a920b9c336867d0d0a399c155888104d23d5241cc839060221ba655c5cb1955416e2ea8ea6a0b3172c28450578b923b8a368c34f0da2374a46cd05711ba127446c5057893e128454350558056100c80ec49b203a1252427cac3093e23923e0c84f093e1f02681cd031bf1414e2b28c60a0a317542af863b0cea19747e890430f25240624f849d12010cfe19f8502a09f0eec2588494a09b01fc0408e56a09716c46ef504985fa127c3ae4b8d8b6e2e3278dc46f095e133a588c5b71e350d661ac84448267067c099478396221e0c57e41a98352183a823c03d02a1192632a82e28a3b192428e504585ce3be2821c28f15f141060f18faea07f126c0e4c1c9092928fe17a8a3ea07b0ad4162503b854a40d62e681f1110d30ae2e6850a960f2c1c01741a987de06a20cec1990322067461549f192520a5c4f8409f80a20324138809e9b970fd432b8dca98c3311c2318d02883b012c20e460589d618125e6d03518c22f3281cc5cb0a21038e06f80e3092d40de2f08d06a06b05cc5e64ffd8c523ff2819ca6d060e28b2627c42d189d091e1448246a06318e4250875c979b2f340b68bc698c305c4630502f96da40bc4cc89a10a96267278acf150c052db65b69031132e154c4c950318a9a157c4cd4b6d8ab6159c2b68b6ca05f40bc5ba855716dd40be2a8856316f5) (ReplayFast.packedGroup 6 0x6be0678c95182203345d3803301a233ec05f80a50326304406c82c71d0a31cc0b681ab861a378a07acba702d6018c07a80c71929068e74280b12002405a0c0c0ef1b9e00f406681a302d606040f486fe83470ea469780d9074a0e8468c8d1f007603c435f872f0d922e546988e831d5e331a0c0c059008a01ec0b586ff04ca401c01e81738676140a04dc0d9008a01ec04d80590dfe00f40f48383200e0c4419d8d190076001c20683370d8d026e228811503cd004e608816b1b9e0b341638131187e03640098be5013600e412480f10d7e1b0c36486ad010a0314033ccfb1bae019a009c1491a5604c461f80d900a6034c7228383056e0744020816b00b201ec0c0802f18e60c4403a801304be339c04f8d191fc640546938d1f085a3f846d28f16813f01d401d80070d7e1b5434681a30396331a009c059008201ec017831103ee3dc45c980f31a320854673803b000e331c0e5801280c72e9c0b98c1100660b1c15b82cd03a2373c0b5805b102e03dc0728181026a109c5f28d2b00c600c434f86a10e5e37841ee8d191fc6013480a809f1a4d05ce6088ba70066373c0b58c3f01b205cc0788c730d7e1b2436a81a31c4a331a0d1c1d51cd2339a0b9cc11006605ac06c80f10d861ab40c08be50182021a07bcdcf102e016c6088c7301b601d40198051058e0adc16681d102d603c435f80f7017e03040648be519f601141308e191e4200bc6638ce706223cea07bcc11006605ac63980db01e21b143528dcf102e0b1c166806900c634ac09a818880c70e4c031804d1a3103d65d38c11187e0364360409f9fc2347a04dc2c7056e0b3404f818d01ea30445f281d10c5e01f4020805902d607dc7b88e3301360a9467d409f97ca30440b582cd013e03d661f8131031d027e06a8cfb01370364062803901e21afc36186c90d5a02141258ce708ce019e7418cc6801f373c16682c7056e0e0c0f481ef001e000c1248c1101362e9c01e90ab02722f9464a8d2b007205cc206845f1a321bac23281911bfa019a04dc003058e0b340f78dcf102e405c18882b703d23044030803300c634ac04d8d1f071234642328d271bfa3a34639809f026a325204fcc1101b606c40b686ab01e234b435f8727076d026e0318d2b0066000c80b8311056e10fc0d58321024e04d46398d27035e325406d8d2d02da0edc07886c50e81018e1c683931a3e405468c400f982209241c18063174e00cc00780f701ea05ac06c80db187e019e7468c72801f09241c18063174e00cc36186c50d5a1a940338c95001e2f94060808502d605c40d28c72801f09241c18063174e097c1308ce719f6003c04d40678d8a1a9436186ad04920e0c0318ba70066031c347806717ca097c1308ce7001e33ea031c03d21562f9464a868f02e600e481186ac801f000c0318229043e34bc6638217042a34c42968d1f071a0e241f18d2b1a3211946938595001e066c0d1819f18e634b461f843d01c9003e064805104e2027c11c86c5001e03d24a3c93f128e118449e4fcd8cfa3f3230bc6890c2e0f54068802283e717342c081f303d63dc278cc2f90b760a440f18f18a16f18ac317853e80470f5401183d083bf08f40ef50b5878641922a3c6cd0a8d42ce24081d8a16318dc2db8ed0a15f16dc5bd50ad868e39ba855c0d31c8942a631e855b0cbd42962bb8886a10723a423088e483e707cc284505d847616aa55bc5b30f31112e32b844a87230e442b38571156d0e461c88962a0ab17b468341f39d5207cc2884e7d83d639f281bc05f076220ea225d0770895390e7218301060e230a815c71905e12366427830111b1324e64985fd194d042e1fe810a909f213c250849d11d12b7e56385df15911f863f08ade8217042c24a5025895e133a223cae90b662bca085c3fd1dea3a3422340fd81fa042c0174e6b8b7239aa4dbc643136d328622a8ca09c8f194c7234cc18c8a3302800c3bf20a928fe2da8a3e813f01dc04f4fe988f60762002c19b00093e8e1ed8fa29c3f0ba470f4fd98ca6420a6e2c25f1b893f460208e489f8b171c1e84031818200c26e5c46d1b9536fe2e38dbe9cdf16fc7374f6b8b7a40da686c5b31fd1305e02c8c16972318e45c84cbd8c7e32f23eac64d0fa92ad62de8ab485730ae46864dbf8d0a36fa5f5c56517d537260248dc89e2f06648154bb5a00213525cac38717292eb678b8bb5071a0e145d64f179a8e34ec1c98bae9d97172c1a383d0899f1a242674dad89023b2a325c55d0c95369e6d68da6848f073c1234f0f8c9a2c3c7c588871d5f0a2c1cb4e7f8c7e118424e8e069bcf0ecc6f383b09c6311fc0ec4ca1893a3282680c5d10d391c0634287008e3f0d8438f8e1c8be7138c7c5853d051617ca325c64b06c63f62675c6431117176c445888c8faf18e4757474b86621d2c3eb4be99e2e197a5bec5b90f3318d43cc4b7b85f61a523a5c74b09ed2de634484d2941715f45054b3b87ee33647184aff8b722cea55fc5b11fa127f66758be9049634024fcc9f916f6177c5be49f98baa176c5bc49ef8ca6112a4f0c5b30b7627624efc2e5200e04246e749b789be3daa0fdc29303f524ae272810112530d1c71948918b5a169c14485f4835306a430b423980ee08e23bfc5571e1d1db61738e7a8c0f0c044dd4359858a18ac337428d85660a32101d0a5112226dc10184530c0e))) (q (q (ReplayFast.packedGroup 6 0x65607b819186ba06060958f7a82e303dc1ae8f7b039a03dc8098f2f006a00e409d812b028230f461380570266315c61c8c3307c6032c03b81950dd104ce1868c3681ef14ac07b813302db0b9415982dc82c7314425f8c2882bb020406d89de826701040e685250a56016410880ad026604e616081348267073410880ad008214942958059026604c48008204826b18cc098c405026104ce0e68211015a010407b852500da14ac1d480590266051c61f413382a6062415e81650c6604c6201802e81ef04ac09b800281db11844c040db864e06e206ac5cf07b1031608a8193033a06846324021874e03140e68021006a0d7480986111c3e0d1c81740cd8ab6259a010c059074e031400b8021019a0e940e6833b20fd00861cf83a7039a084414587a700b235dc06a80cd074e03ec01080ec81ab073402083a7018a005c02c80da819f051c6f840cd874e0e7c0e6812b019900861c18021019e2fec1cf8c15074a306421681cd1ef607546eb82111816303c137828b00ee307c0cf83e30022032c60281471821008601080d5019e03141d2839f039a01640f88f7b1bae08441ae8d770516391c30887a7058e37040a38c2919463274649842d16b626242b38b6281eb268449b829512d1008601080d5868e3f42010cf7b019e03141d2839f0706073402c81d51bae08441ae8d7704de0a2c28989ef0c22035407a8c5719ea35846a680d900ee10b401083e107b635942488d5881eb0c340ca80cb049217f414e87130d321bbc0de8edb10c6219c56b8acb0d76114c1f18d4681ab30e46878d091a26313c21680d481e32ba47e98af6819f0e7c0e680cd826e033a062c0c5019a3152067cdcf058e08441ae828b0f4d033609b8d2e818b03141d2839f0706073406780cd04220d7414580f1193e051c69240f18a2630746af8d67085a04cc06ac3e32065033e0c980c5074a0e7c0e68c1d1abe352c06c842d019a07546eb821119e63444137828b00ee032c35983e31acd03367bd80c581f601640e68fe301aa033c16780cd074a0e7c1c180f1018a01f40568f290a26352c6ab83db01ea1cd46d1896f1be6322a07ac36d062e10b46ad40f1819e010402c81cd0caa084c05680db867600ba06ac12b05863102067c0cd074a0e7c0e681e103f2018402c8dd704220d740958d77051605045058e4718aa34943088d11019e10b469a40cf861a257c56c8ad71b261792066c13b02823262062c2c11e19030e2c190ac817f139404fd0551121026e5b384a716b502162e184f3047a16a2034c19f0336065461140678b063d1a031c6351c1d015620280ec80730e8c7f6852d005a089c0538212806701fc21d4013a0c601ba007c45d08c627a2003c3fd0891000e608800300c63a3463980db00ea016c6e782cd058e205c0e882b7000e33ec7018f211bae2f946738cc7007205c40e580550026003c0198ba700ce0c44017804d1a320c4c68f8e39024e10fc7888d2a80cf036c03a8d728067304403180031d1a31cc03a80db1b9e0b341638817000e33ec7018be502e2375c6638f2119ce072c02a8013056e0744315863100b6010406a8c17027239741888d2b1ee2027c68c400f8186003a009c03900b609240f7901706221a4435680850d1e003e0608ba702623252003c2cd1822000c0318e8d18e6036c003806717ca00e40b880c50025001e16382cd1b9e000c0318c11001e07bc7468c730336205c06d8007174e04c464a816d01960c3446a8de305de00e4673825f17c9001e0cd827501b601d4028803301921e840348c950d3e1a8439d8de101e204d40b88d2b17ca001c68c90150796347c1ed8d2680c7000c6088c3f00a60364031807b017e33ec6e782cd058e011403381d10492097c0d1809b19ce31cc695807704e206640c08ba70066032411b82ef198e08441458d31019a1a8436586b500d204641f183df0706109c68f8d9b1a4d033636b815e817f018c0018e030599018e1668c1117ca00e40318c3f01b2000c05f8249058e0adc0d28c7302e2033467d80c51ad503360318003017e0b1c15b81a518e6373c1248c3f04c6096c6fa8ce7046e331a05fcc1117ca00e40318c3f01b2000c05f8cfb01ae38646638e830d96378406680f0817f30445f28039187e02fc2338f1f198e02dc16980cf18e605c406c8e011be5033e0018e85058d02fe5f28c1100c6000c67380bf019b05c463981a501d20b1a05fc24b018a304401c8c3f01b235aa033c003008a02fc04b4063982230fc64a8003059a018c5f2809b1a5606040a7406381b200e4349401381e21b0c7254003982205ac6e78013059a32540338c3f00062f9401c80c300c5000e0338c3f00060b340098c110302054a033c013031e004c16382b7059a000c318862b1b9e205c60b862f007a04e40c480e506e21114248833b0655000e16382b7059a07440098c951b9e05ac6088ba70066031c0ca800300c630fc07b8817031e011405f901700f61aac696815901ca10fc68f83e1084e32545d380c702c610e47f183c51a3202f41c4826f0001018e0ca80d901e2378c35f830d0d92019a001cc11174e00cc02d800301e9004e0098062817f304405380d1019e033467d8c95174e00cc05f816b1b9e0b1c318862b02ba38ac66340bf819e325460880cd174e00cc0688cfb017e06bc61f8e8d18e6036c0b681910355) (ReplayFast.packedGroup 6 0x17c02c87a91042057c421834509020eb20afc4611e9a197442e815d8f1a1d8476b84fa80b7016c00a805d05b21fdc09c86a70f9d04e641d886b0d0a00542c284cd1f1a19b205ac5b31c2102c622b8f96802b20ec09c8015016202d423b8848816b02c422888210c8a129c28a886b02de1f0470340b1904202d4058805d00b6057442484bb094e1454435845b003e31642ed87f7032621620aec05f00b6388c40784a319c605747c64015827220ec00a884908de057a00ac83b090e00520c9c2b30c9100560cc8139032621ac2fc80b50166017c02d819d034a005428985db0bea35442178c5c802b12ac256863b10b200542e8819e834b01642a49036802b017c02d801518b610bc6a7401590b219843c9869b10761eec02f805d00b215dc42987cf171a0a641d6832d162200541128b9c833f20ec02f805d00b215043e785490aee214c2db86811a462ef410f8ce0833b066409c819310d618ec330878b1af622343418d9110b2174485a885c832717e441d80b50166017c02e805b1baa121442c85f502be190c2ed88491aa23174670842f0a2e064c6b44199827217e441d80b50166017c02d845102be21240ce886b1baa066442c85f5085210ac626419d827211440af884908ae210c0ce8fbd1ed9067609c845102be2124251819910d6115c421819b821a3db20ccc13908a2057c42485f9107602d40598dd510b217d40cc85570f9d06662ed864500be016c0c98d53085a317a0c9c58310a6222c3e7415f9076017c02d8e23101e128c0ae886b08e21a1c72985490b061f3c42c8ceb10a505760ae8b9710b1057602f805d0a8a2f842a48d00827321943d4813910ca20ec0af886b02de0574424416f904220ec2538e7f1e02210a0afc8211b6a337c28a413990ca04e4424883b02bb11dc41d8db510d618ec02f805b00b240dc1d68e23101e15242c0832d0946214c34e8cd50ba23ea442e413990ca1ea441087c1094e1454435909d08b636ba08dc11b02722dbc2b48b20827315742a88b1a823725dc4cc854f133904665dc8f771a95045e317862b0c62150c77e87a681ef169c2d68289204d039e2e5834f0ead03761a39058818b160c1a5847f0cd619f4777406f8bae17fa036c62908fe3aca029c4e9039a142a020cfad13ea115c4f5403f807e01ba01cc473038100d603e87ac800b05bc0024021859201ba009c70f147d00360068fd704022c642b88996801b0034592902d134100360fe82010ac625da001c1cd0082000c009806f014e3ca400680f680230e1c6a3400d8082000c0e681810025000e0368115000609bc79480f7072d000e0ce800300a605040068527201100360ce803900da014c0018141033604ec0108383039a00d41ae9013059e34c467d8d1f07ca0684217800d0236026406586d31bca328c39b81a4801b0044006836680d301cc03c8bc880a7067401c80030282066c09d806d0042073402c805300d2031406e90131a6103761c181cd0a4e35846a68ca71a26350c0ae842d0326032c1898d5907b60d9a062c19d000601040e6805904220d74056852b0a4a04e2034c06d022a3cb407b8dd680a7000c020819d00d20b04292852b0072066c09d806d022a00841c1805901ce144c0e6805300fa04d2029c0c501ba066402940dd990631ac63d8c79085a0f8c319836d091e1cc40af8c7e80a7014c03a80dd023233b469d8c9d0c66123c6a283df062a1cfc3a18de50d7a045c06582cf1bae342208cc3e3023210b469e8cf10c660c4c24783691aaa1cc40afc6b7062904668198118818b35246ae8d3f190a031421682a701ba3e7a034c19b000605041ae806d022a067401c81cd0426112c83b80bb016e02b41678f2f006a04ec01083830082067c3aa84d1092201a467d815f190631ec63c8c63085a0f8c18980cb06cd057e029807501ba37cc36586d31bca1b5c39b815f03560f8c0d283b9194506ae1778cec834b014c1f1842d1cc60ee464d419f828204544398059065600bc06f849a833b000c0a0819b00da045401081cd033a0d7410980b720ee03ec08282c11d7605a41d583e709350676036811501ee010400181cd004203ec0cd8059042202b401783730755066e0a18002832b115c5ae40038006066a0c8c6cb0e520ce20b1c291052e2832099c6370c722d0a073c0f703a9033603b807300f22f6a02bc31300ad000e02c8041039a0084066800305ca0844056814d057a0eac29d8533026903367bd80cc819f21c458340cd8006073402082bd0a4a14ac02c8211015a04d2036c1cd0082016403680cd025604dc0c882c701ce0acc1088817200e02dc1458fd9024d033603681cd019e058c01a835d1e5e084c8098e1f016e067409d8141094a3bcc62180cd186a30940ca82ef14da176c53840cd8266033461b41338266309a0cec16303373dec1ae4195985a0c3461d40cd8bfa2bbc0668af682c700840368163032a0eaa02bc05707c637ea0cac1cd01ee01640208211015a14ec2998373202e04d20b8c07b01020f4a0b1c1cd00da0e840a1814d02e1033e03681cd019e0e840a1814d02c605c61638f7b1c5e1e9a0b1c1cd006a404c30840f78caa05b2067c06d004207341d58e6d0c223cb46eb853b02d901b603681cd075203dc1ae8213016e02ec0b884bd032a066c31586570976033c0b18c528337065407b816d06b9)) (q (ReplayFast.packedGroup 6 0x2e6a2f6c1130a9207d481c45eb95f612ea073c0170a922aec1a780e70a1213a627480fc8bcf0b940aa45e585f20bec45c45e38d1217ac2e38bf70c2d15064ea82f514d514fe4eb82f514d914ae18d80fc8227044c29c852b0ab62b941808aa08a7315342b3895306022592236c46108da4062298c54d0ace3e44297c46112f913b6572855b12c50db684c836d05ee0bf44dc44ad805a00740fb446d8ab625ea1efc98b0ab62d920f3cbeb03ce2fac1ef8970883b0fdc81f4403814a3bc21fac5bd0bc2183a1d8c2fb11b5044e08982e5056619540b682db07ea0ec4001812b01410fd6106837308d90ec608e82b3002e15241d783b120c204bc05043919d621eba1c3c141076108a61968f96841f3f0c59941d185f227020b0cf61058d044e1598113021a386a089c113041e0acc1fa84ad0caa179c11481610a620fc417284a50cb6123420e8391002e3ab4690878d0602179446c874508061044247838703a1058600b854902c213bc29743f5856619542a483f5041a11b427686f30a7911b600b83a087eb0acc32a80170a92150429f86f309de0e82107c46d041e128c2e884ad003e11442f642238b8e185a107c4ad0d120acc08986550a920fd410782230a721b3429e446d8566195423682e5058e159609782dc8a73083400b852f89da0e82236c4cf09590f1625d81ad093507461e281d114f5010e021815084471a24111444f894e27da023c3d1008e0f5220ec565083a159c221cb0908ae2bf220ec96d08ae25aa1fac541216e1b3405d822381521b62089c2230226372c29c887a86db0bec84c4113844611b4089422384460db42518f790a923f641b6801707ea0acc32a8549088615021b6c36d0cb6005c20e852f041a14e422783ff074114be159865b0a9219242f1852e883b15247ec801710f60fd610683a08447005c228836d04460fd41598edb0fa6107408181ba822715247ec801702263b0c08181bb035600ba089c1131d850db632a801706d9107620e841e8447196c2b287830ace088a2b2c5710aca118c4bd45ed8d12005c2a485c7099e06a476445eb8d12171c30745e59eaa159453a444388860b8a2f1c62d08820582297c52f089d0ea61d48422895b196c25685d78abe03c42b3855f0b2b0c044ab4533894e39fa256c5330959151e0778f7a8a8b195416d405582ca015229dc4a70c6a14ea2a1c131062d14ee75a875d0bf6360229ac4a708b6007a299c56d0a57258c28ac30112a112b6552830115d112ae48084a11225123e1598f7b05ca0a74162447f968215b44bd44719446231451a846f85f640c2232c3ff064d113619681e10331112e0f7802e800f12bc00342378b662be20e8c1d1046d061e04a818688931a2c33f444583aa1ff2085c819095e3a040858e8d0642113210ec5d5043910f60e284af09a10eae1d588f4887717ac2f680bc88732844357442d9e560912215c1e31965101624f806287c70b941ed43df8ab62c5a1eec10d01410f6e0868dce878b235c24f8a788777108c09c83fb07f207bc0f4802e84c322dc1308a628773402c16381ef03d218c47da82d2838f11f40e340d181a20aaa0e8c1d114c60be44dd43b78c5a18c42a343ab91f6115c47b40338c7e018a00ac015006504d600a81348263005409840cf802a033a1d4c0151b9103f600a80fc83e700540f943a5802a39f21d0c01513bd06a600a81a886ef005472d436d802a0dda1b4c01520f10d9e00a9086867300548484337802a424a0ddc01503750c9e00a8fbe840b00541024317802a3eea18ac0150bc50c4e00a8f0c8623005443c430d802a3aa2177c01512950b4e00a9006838700540e142c1802a408215ec01508c90a3600a828c8577005480b42a9802a0aea153c01519550a8600a8f70853b00543d24299802a363205ec015017900be00a802e84eb00546b84271802a35da137c1b71d11099644988e305fa2732131c291147d098617982f711c5096e11a8afe81d703ac24c424b991e18746ef4239820a3c1211bc767137508a615986cc844f16ec2d989e48027004c7d742258b9e0254135421d8d3616dc8218600840308d43bb401380261da20fec1e10ed9079e2b3854d12e5074617a82f31399072e3ac80d10551070600a8534837b08cc83741b9821a3b6a0d7c015021e407a01ac015012a028c14f82a11e0a063401a83bb1bf9035e06b873c835708347ea41a587e61f5a0cfcd211992146469b419d87e6249a09cc1390595066608881391d41064e0888ea10c62107a0b7c2f72061057e2a88fc0827318c4211405d8b8619fa00ac05d05ca0052059c45b1b4d02c63208062814702542e7826c80bf1284058405d9f26005600a83030fe1016e2508ebc80b3057c6584015907604e442c819310d618f402d816f0b0e21943e785570166028c155801500be017402c8ee103e21fac2dc829319ee330c28c8be8832705bc059805b01460aac3e7813910b2219400a8f950b061fdc42981ff1f1e0784027416f80b6005405980a300ba01643e782ab1d7d04e600a88030fee0c1c409405b9076016c42c857b02de07843e7805b10b2017402f883b0af615042f0885d027218ec00a80591d7e301c81a83b110a611447c2416f802a017402c821d0f9d057e28c8cb880b7016c00a88131cf60c1c3fb405b9076016c2c081e110a613642a481390c7a) (ReplayFast.packedGroup 6 0x15b408789430d6e2e4c087801f0ada157c073894081db1754660405583d641cc1508336803f04dc00f86c5026e007c35b8b930bc5007e08981030c82015409b86b70a92196c2a0902f032616bc33a8a010d923c0404a8b4101da35d43c58ba50e2e0fc431183f304da11dc1ba8e471892045425182d5003e07e47d341938c823c042a080ed0d821a9a089c1030c821adc00b847f03262e4c02a81370225064e24081928227044c2978dde8207015435b8103032a42cc13841958d7e040e02a8103088e18d423f813709a6015413a849f0eba1e34320852f0cc1015608781370d8a043c09b86b701ce178c1088054821f10d409b83030499015631d86b70a9206540e2810f17261adc00b8549068e41642e58054832b04dc31a847f020610d40ca84d30cb219842508e0c822304440cc842303ea0fea087c34d0d1e043c79e434b8c9224d213ac9910ab62da2081c6b7069614340f681f5002e09d42e5810288ff04dc35b8549172617cc0f8909a84db26242b38b5a82ff19845dd878d051e1b7c0bf826c886b1adc5c980f0842311fc25585490ca63024363828b0422073416282cb027a10d2078c0e701e215b42af86d792820c0c4b146a79682159c4c040f1826e196c07883030d89111e35b8b93088d12ae00b85490dd111fe0fa8e60888f12ac09b80e704e215b42af898b132a11fc4a084610dad09c625581370d8a19040768ddf088e04dc138871081db150407684610ace2d022a0c54116cd111e09b8b710ace267a138c1370d8a1adc073854914021b2423f8b670d4e11846ba837508ee1e54138875b1742128c5cd84468d4f04dc36286c909562d546ba87950eb61a9c22346e9822e0dcc15d46c9826e159c2d9899e89a71b242a9856d115112ae09b86b70dd2134c5c9855f09551c9e463845711911ba626985530dd2127425089148dd32cd424f89028daf190482546d594aa127c46646c9915a156c48e45e381ce178c4a246c581ce297c2b389448d7f04dc5b646a796ce2ec448d44d389a6241c24f8b3889a712742508916832b134c2ad8195168d17965a0845716b5178e2ad8a608a83159c4c8419d89be06721efc46108b62cb209bc1370d6e005c364838783e607c41ef80fb059509c608b827103d20b2c1c382c48a7f14fc17c82f3138914e6353854089db2b6c24e8ac4841f2d4410743df8c5e0ad415b83af854238ca09bc6c907be171436b86b7002e15241a380f992521e7c02ac62f061a03e470483af076604dc02a43af88ee05341d743df8a921b5c2f183de8843179435f88ea87bf0f7c35b872707be1adc2768f27069618b421041038206108a276c6d70a7213b42f286b701ce0c0c36286d48d871acc45182f911391a4e2f688bb05f223b22f6c2fb05fa275a236ca5708c2291a1efc6d70d6e1524236853107bd11b636b86b70a9211b4298c693008a426a236c36d01ce18ec36186e8808b01142f643df8a62196c2368f9107bd1c9e22881d88e270bd4534470f858a0b3408782ba8ddf06bc15d82c68a6714cc53346eb8dd60be417989a28dd7283c17a89a48dd3377c36a86ca8db3230c2508a248d5f1abc521849f118d1b0e427830301ce1abc36146d78d6e2e4c36446d586061bc4369c6d3135e16cc4d946d38b6a16ec52e46cb93c2333457346c981ce24e42b38ef68d8f194c83d44ab920212ac59946c581ce2334250849f0d863fa452a46c381ce361452243a9947616d44d3410382060ea2360c49d1bbd1a8e57685b513ad0fee0f68274832704443f78193083e0fec14c426984d21a8c5d7438f974e0e3c68f46bf85fa275235ec6bd05e60be44e446bd93b60bd453846bb95c2296417f8a9c8d6f039c35ac9390ae210e2359c2fd05f62492357c4a111951ab6098816709351aae22e846316511a9e17982f913851a962e681f10a211a861a090588d3f02341ea46598cb2156c5a345f38be6156c2a9868c8d33083416d468f808a01240c741c38386063a2f9c68f0be50936126856d0ab62bba349c5c5068e0f6229dc49f0a751a461968ebc875f0ebc1f383d08d1f16c42dc8a068cb325f42a9898089a7134c2a9897d08ae261a269c98108ae262221ac8870cfa389c1ad84d5086a134a324c55b141114be32480ed0aa614bc4c640ed81da2642324c56d0ab62da42308b46849b09344b3450d802e15242868f3d09d3139c274424d8aa62592089c68f0ada156c5a3849d16d1039e0738659049a044c1a3865901ce093408985490c92426a347c68f0aa6263424e897c8d1f264424e89808d1b35bc49a46498a92044c82c84e70c9117ce5bb85b5141109362f9865b049a25d42ad8b1e8be715c42b58559133510d621a85f28cb3044c27180170a92172c82c8887068217ea1d4c5491576005c284862d0c4e0ea2073c7a90226196407346839e5e41d232cc5c5002e1524172868303ea07b432c8fa1067a0b4a341c2e50a92142c16486588cd70d2c6be4659802e21cc08e830c8c93005c2fd439f873e000c7c54617a0be2b3c22b8ac28c23242447f45ed812e380c32c40e785ca005c08985ed06820d4c1548ff70cb61714073848d0c2e184408e82988c23171400b82a90c2e184407d82988c2f005c2a4850b054e189c08e82dc8c23055485581528bf707b41d045ed822615242e285090c4e18bc00b85ed061a04743a945f5894e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1414180b395b6043c0ba84a701650a0e42786170c8202d632f878d0f1618d405a829a833b197c3c5878d0c6a239c47580b511c9056e47188e711ca0b44476406f914623c43bf88ec808701bc0e2865b0086041479b8189032e05467b4810102ca023c0a8850706a905462e582cb055a041e1a082ba811f178c14c82a680d704042e681f11da619fc047836705820ab431884c906361252021c641003e010c203806b10ea19743c687610872311c77b406b80de010c08281c50312190400f8fcf090e197c3c687611d0e3f34251806b15a2115c0ce406b9bf20cb424883d0808701ac03781c50c82007c082818902b603940a88107008621d432e8a650ca61e34158902a8087071423e84251b2e010a0a8c1c51e0a3fa439b4111939e3edc4ae4107838a3c12035c06f038a190400f865b1e6e197c03581070222065c43a8101020a063c0c480e5007a0544141837315ae274482d895e86e7062432d81010f1a1d1433c8f97065a0cac1aac5cb02ca140c14c432b8b960ab481c4283a0e63b4c04783370c620ad415e8f99099212520cbc1c5020a06240cb8eca82232ecc083c1c5020e11f46d68189084a03941aa8d97050501ae00f806f038a04440358105065621d421c8f05095614e2195c06f038a007c320865f00d61e2c6bd8fcf1d0e128c19584571b222b5a195c4a30c82007c32f878d0f1619e431a819d016a0c1c533419d9b3a2ba2035c01f00de190432f878d02223774562806b10ea1894240406b8c82197c3c687611f5e07846fc832d0f261dbc79b81c51f9e121c5658105031203940a8806b05962574318862f05761dfc56383730656065e2488e868223041c7b6406f97320674226801f0c82044430b865b00de065c24e8541209612a40808ad6895316bc32d83f30c22040435041978c2e007c320865d0f261a6c32d8101159616c4301828f1d8e273c0f880a280df0674226801f0c82044430b865d0f2a1d6c3c587170f261a6c0b5865b0cee12a42e58101019602542cb862307e640444258ad700de131c2ff40cb8cee007c32e87950eb61e4c34d816b0c9201bc2ff86030d1e29fc2ec80cb05261fa43f68196898f180c2ec8a7f0196065a254c6790cee05ac32d8ac1108a2104558810109522b2a0cec44d003e190408886170cba1e3431a819d15862b3c1f98b9315ba137c26343a58e26274a0cec44d003e190408886170cba1e3431a8b93074a2ecc2a08bc30b6a1a8c4e8819d13710e962268b93003e190408886170cba1e4c3b78677178614fc360868e85430ad4150907083e71734423830d03e60e94565895d0aee1dfc563444d8222113400f86410c2e19743c6863515862b3c56d83f309b6131e4938a68889b007c32081110c2e11342638ac515a215041f985af199a184604a8596898f007c32e878d1bba16cc3128541139e1c6c347444d803e185c32e878b0f1a18d433c844d0a72120405a8a6705ea2742226c6770cba1e346ee8611012a173c5628ad107e6165a088c1111e0235b2088c111003e3bdc320844c82230d3c08844a980de36c42ff8603098e12a42ec8dea889b3d342268cd4895f12bc1fe8c49148e382c3c68ddd18620ed474047378c82273c5628cd112b91cd62c0909a8e631dfc569472f932a16dc4cf47298b960d04281471b8b6a1c6a388c09d0d5d1ba636488d08da324f4237889e8d4f24fc353889e8d930a5c55f46c785760b12362d05b11691af64478e970f91065e24e8a7f1c0e065c6f4468f92c22574492894905ea1502324cacb0d7a1a3a06bc0a301ae0892276c4ed0c911b060ff89b689d318d4451896109d2249235fc4df03fe0d8c28f46bb9d9e0af46fe46b7916a078c45146a7893e1b3a350c5b50b62276a34bc68b1afd1a3e00f89db0d7616d42a04661939e2b2c563909514c91966031904b0b6a276a329ca65046a273a324c01f0a72018a312c5b30c210b461f9864105a104fe1f8813e85833d042e6850b0c5e0b02308cf4d09b6340c269c1e1065a134a21ac43503250b4626f8b8906c6147c168827885833a4c16045f385f60bcc460450d85f60be445844ef93a2239c56784e98b6a41220f3cdd310ae13a436841958c62065208dc1e7023512d6321850c854f178c15341119ea204420d5c4ef035500e625a80388bc7139c350406980ea01a2099c63502650fe61fc8fb48b2f12745e84541893a4232297c5b10b2d14462ba8f0e8a1b158c44541c987fa072219fc67d067d0cde7a0833689a708947ee8e5887631844230845b11f909f613e83b1081112ae33c8c610c3a1a5a240c481139e0bd4532448185f20bcc4de447f91860bf44d24447a12e23a221ac9d105fa239a05ac4db0169108e50782f71185102613e8a66816b0fcc78480b487f7273c17e88e486eb3bdc1a8c5bb199502c674e80b1149d0d2e31a84db19aa1024312427594b2127452542719e720ff4193426d83c20b0c68284fe844323ac24f8ada8423291424e8a54833322c424f89ac832b0ad407e83510575064e560903111cd04de25088e6822726a481888b081e31ef424f880680ab088467e401f81e2007c09b86b70226173400b8549206a07c4126851105f60d3402a84d2822703c400f81370d6e2e4c12682f90696154c2b689308207040c46f82fb14d5043e56884131589040e17982f711d5007e073801f0aa6) (q (ReplayFast.packedGroup 6 0x2e4c23642719b12018a12dc5f3084508865e689ac83a3143423f4103807217cc6c990b30205064e6678a4482eb1284721414580fe01ec7a24139803e1e6201cc30300720c1c53740cb820a0502021c07f00f609aa01cc30300861fec01c80cb028a1a841b68641003e018c5d984a10271051600f864100861fec01c80cb04c2213c1b681748197010c14180390cb605140828d99033a03e4350804303c21fec320801f0d1e197c3c687070326032c2a089d314d2096c57040cb80861fec01c865b020a36640a2819d03c203e400f86410d421a3c32f878d0e0e064c0e880cb032d064e4e78acb0902194c57f40f9820a36642e5810117260d1c2c080f8828b00e402187fb028a0db43658641003e197c031878b1dce2ecc250834b056223520a2c043050600e436580430ff6190400f81450d1e3edc66541458d9613b201cc0430ff6007c32d82a700723d040f88141021203ec047833706820aec1628347027a05140c98ec904e216320c9c6410cb6213c58a865d0f1a1d140c98bb2828307c42e782cb028218bc71b419381de042407d8221083105060f88f4105960d9c31787b68073010c0a0801f04c23bdc320865f0f1a1d843fd85cf03260a848298faf087200e40f0809300f6173c40c81731f0e0d9a130c473204905060a0865b0d2d064e320865f03261e4a0a0c043054e1fec4278641003e18d432f878d05363b9c320865f0f1a18d466a9053065a1fec42785b30eba1d847d781e11bba173c6bf8f392002098423b83d907a2024c1da836705762edc16282330282395430683b285371fec56285b305361d72153c105054e196c1148696855b41b466a42a7806a07a40f7809513c61aea150ccd5065a03520c9c19315890a0e239843c83a312042308197874a0bcc0e840e5838a04140c7818901ca065c823427d8b66102a11cc1b11d0d08a60e2823883e7097c1e9419d8b963b7c31782b7056a143c1a08353005d05d603185b51995010e181804282b73d4408683f9032a3824782814b1db5043e53a845d150902d632d88fd08ba0eaa058cb2f08ba2c0a037c5cb090e2e4c1a38ecb07b20f9c37f83ac80af1aac22140438c82010c02b80b1021e067400f865f0f1a01bc35080b502b60db4818415b9596273c82d895c816b23c436288a280df01bc43a86410cbe07c42e6815b016a138c287832d1fe6128402d8ad704fa412a05ac7930ede02d4114415b8b9a07c47a088750c82197c3c5874d0f261dbc3c6874511ce23940ad83f309c6143c3db8341065a10541b3406f8c82197c3c9876f0f1a1d14243806f03e62e4c350817520621de4359877f0bd907ce0f885cd214a05d425081f304532b5c398895e836b07c47a08e17058a0cf41a682ba80df239c47288f1114601bc22b8577206a22d415282931a29067623e810d1d8105d65658ac70efe257209cc30711a902d60f887930ede1e343a28641016a128402f8413065a03bc09c90708223171434484870b0206d43058ca51b6e1352087c0b10b8a216c02b40b19dee136c2d980b10086190400f865f19aa361c3c6810f022210d40ce840f02e906763a2841309421ada087c641003e197c3c980b100ae043c2e787a90872414c0c9c21d1595043e32084db003e16cc6c381e10cbe1e340588057008618d40ce82cb055e1bdc04e810f03250676320801f0b66197c3c680b1008606740c9c4090325067632080570162007c32f878d09b616cc6c381e1013a18d408789270dee0abc162813d1d0e128c7d88a70821f007c32f879307e6043c56540b18336015e02b8d6d0086190400f86350cba1e343c9878b0f2a1dbc3a680b10166213c0ce84ef0452018c2da86a1116a273c4e6805b05a20cb466d86a284530fec2238ca104c90676021864100ae007c6b6865d016202cc42787930ede067413e822920962b5a114c1f11c262b4c360895e84430cb419b419d816207c4021864100ae007c6b680b3109e196c0ce8221209623c4565805b065a0caa110c1f1109e35b432e878d0e8a0884769862f053608a48384221909e35b432e878d0e8a03bc209829a833b02c42e681f10086190402b801f1ada19743c680b3109e1e2c3a687930ede1d14709815b016a016c209832d01de143c09cc62f1da502d65588ac70d7e2572059c10d069e3b52058c01f0c82015c6b681390cba1e343b080b115662b446238ac08163010c09c884f003e190402b8d6d016602c43f084a71c0d02ce3208d6d109e067432e878d0e8a02cc42780b48273190402b80430207007c08682211ada040c09c42219daa0cb466a82208273007c05885b31ded040e08681030cee136c66a8c1b065a078409c405780ae010c320801f0c6a197c3c687930ede42cc30b828305422b5c27781f10b9a257c85287308543213c320865f0f261dbc3c6874503e619643a2884f03e61de4274877f17261a4a0f9cf4103e207cc769862f056e0a820f9c0ef021203ec20981f2850706d42c08b930a6106d67a0838682eb0db4031410f8b9e087202bc3830086190400f86350cbe1e343c587451af61d348598617109e06740ba875d0b661f845688855021e2b14077805b07e60a0c2538d0b1efa33041858309036a015a141c6410cbe1e4c3b786fd09be2e2415782cb03c2258c0ff822d0456147c0648e8a82eb09f432090b30c2e213c0ce865f0f1a) (ReplayFast.packedGroup 6 0x1e1a07bc2cb0b8218c4315862f078603da1c7cf670d290aee2e5862f05760d4c287438b87d6379a1c4cb3116920d8c58243878c6e36521c2c2fb05e62382070c0e1005d0a6e18a85a881fb3d2476d829b01f90dce7f5804e816302c422b846316190dae30d82a086cf0d9c2db85bb13910d9e4e185b915490d56534849d14c90d3e1a785b90b762ba21a7c9db0b6e27521a6ce6719510d2e59185df16410cf6196831b9c860ac415f805b037d09d613a8a0d0b6e2812168c31b05a10cde791860e855b10e477b8881055a0ac41ba82b7057e13643a5432b8de6368477f43278262125a18dc2f505f229ca168c9cb05e62772160c80110150afe5138307142a299a008c01107160afc6a040119abe004469e42bf870a352a15bce4309420ac67f983010606284a0d4c5c11ce206a42d342af8906107a141c0a7012d03ce15d80f305050ab6440854f1ded0a8631b8bec85370f1c20e42838c5e09f415d4281a0023d3c017423f847e080213ec3c11ce109d62dc85bb16e909c638781e903de1bba134c5070b15098e76981f10c5e30aa103c4eb040e119401742618b6616c44cb425b80560d5a110c5e11ed6111430241d583aa085c7ef414b8576052a09fcba3027d08463028fdf0b1508061f485a883530a2411f419d8b7242220ccc017011e046a01fc03f059906565858b61169a1154591418996023cd4591417f8ea20d5a0bac6f31b421b3208cc2690231056e1c78d2e82a3347c7d98ba6829703f4163413f9a362ea41c48d20827b34bc5d383951a3104de31c87850eca0cc427b861f191d001e32b84730246001a08fc689099e171c764857b0351044e26f85df19a610a428d4111958a115c568410b826e2b02081c7611bba37e474f8e5081f32ca4250890a81e34004154406b9e1606ec188405f814608941408e7480731a5403187631d55004e0f084fa801f003c01c8a1d145d003e009800f08e6017c035810a80bf040c01c8013001e03e400f805f08e619d40ba84ae80bf03c40098b9300be18ec01c801f1fce128c32f878b1af6334c6c88a60820700e402f800f01f203c400f806b022604440e881028223196c7a08141020e03bc07d8109057e096c04783370f32163419685b1064e292c088813e822703c42e5806b0072017c00f83470c760f6408981d104e1044e0a0809301f60cda088ca4b08c628f2035c0130506003a02fc01304c2003e08880f1002603e401c800f003e01ac09e806f0db2047c52589a900be044a09ec6d90cea050407d81090c760cdc32f83470f1a11c4368813d0942118c374413d9496017c364411181e2004c32d81c5020a03940c48f37090e0542035c00f01f203c40098039003e196c34481111afe040436c81750cea19e452089a9118e24f402f8a130c7e0a4432e823517761e340bc836a80bf290422e8a34801f01ac07c80f1002600e400f805f03a2003c081cd890f31003e00f8039002603c407c806b00be044409e81030b6a0ea445889ab001e016c31f83f30cba0cb43c58cdb1f4a3f143a689b10dfe366c1b18dd1175a347c251814b16f1040e0e8815b020628da0adc1d1172104f652089a9118e284c51a863f0b6a1174844405f827a050431d80fb0212096c32f833700c61e3419685b10e8a2344525805f14a504f63448141020e04f47e4406b81e2004c01c801f0cb6071408280e5031e3cdc2288487020201ac6c486eb0d9d047e25087270dd2227a089c295157d040e23186ce81f302cc078c039002603c40cd80f90206291425088cc820700e400980f1033603e436c86750cf2007c31d865f0f1a040c0898cd10da1040e32f87930cf2173c3888103094209f482888d08207087452540f99dee03c400980390336007c26d81050cea18ec32f8d870f16078416582af069628941808a1281e300e407882a7003e2ada078c0130072096c11486ea8027004c0818039003e196c05986af020a05046cc819d01f2078413a80f10e121e3c331829b0cbd03c6078849d145226b41008a1681e326a451282011425004e08186790072007c078815b023e08446868039023e0adc00f865b1352284c4a381e30522004a0adc01f0072040c078815b042205fc24e89ad0e3624fa0bfc9a90e3624f20adc01f0072198c3c6810301e219d433c815b0daa066438d86a682b704341fc87070ec23d440ca8ea103c23ebc5158941135e098c50c40f181e2047c35782110c760ab208fc7fb021a3e0452740f18cc6047c3c6810d02b61d8436a80f11bf20cb41dd411f8cc61e346ee87610cea1abc10884db1836134c6fc410782823d040f88e17058a042408341038072007c32d8103016605fc37582a1023e2e4c236863d00c616d411042a18072007c081817f0dd602cc32d86630d9e1e542da8d890eb626a44d289ad01f222c40c9c1b714fd05fe05985cb0cb605040f880ef020a03ec084833704b60cb41a3811f0cc61b3c3c685b10e8a10645128a43118e292c0db817f1c2637da081c2a1020600e400f82b1156e064a15bca2908c22892158c1030072007c36785b3054f3b8c51542a1820600e400f87fb021a3e0452786630d9e1e542d986d30eb628ac52a8a5102b617d446641038072007c3758103054228a41798a1685430a8412d85cf0c2218741568a2b05e62862150ca2505e6284a081c7fb02b6040a14dc11f0c7a))) (q (q (ReplayFast.packedGroup 6 0xaba21ec5b91d710a7e1758e950eda0acc14f8f9b05390f6e17583da82a711e40a943df8c9a0f7a1cbc4e30aea19341f6839701760a2c1bc8b0e887707c40b1434b957a0c045404227886a40141a580890ba2036c322811b09b2107c54185351b0e089c2d9809d16250d2e2c5811b06960b9469c443595720c0453e434b81b6191408d834b0cbe1e343b08435162e108c58e443590ee177c36e40db81b62aca0abc64d0af2055a219c2b30caa138c1738e7b03da07d409a4431803e1d7a070c5b1003e3a9206dc30114ed021617384eb0caa373c04280db0eda012407044239f5e107e0f09080883b18c46e043d387a62ba44b1829313a90aee15d8f5e871f16dc1c741f7878637f20c8c5c1017102fe72b80bf1e3d00ee1f98643093a129c2298cc103ee10cc3d787b10f6a1d143a7875b0be210c4261803b0bde0d940c844199b363f6c1e844158aa2136428f440f8c9e19c20d3cf2f034e1a0a205c89712b510263428588880f18c41fb8046855702dc05282aa87f702ec71f43f983fe22ea1f8c6871afd096e00c825a87d7043441a428d802e221443e88951e6a1f142508f4910f904966e7804903da049414643df8aea19b21e9c3d30522371a1e9c92f052a265a1e0c96906022562154c1f11cf50a861508dce824b139c32b82a9024a00ba1dec45b19ad0ee61198dee87570f0c80e43758b72155c2ed8374873f160c70f43918b720dd67988eb886a7129c2608efb11190d462ed86b8867b1a844ec85b915e50c6e34685b90b6224ca15cc34106a60aa2156c33b07a50a8632886850cde04bc0b6429fa14621ea14dc48307ee3bb476d8dbb057214ac81f42298d0a161433642258b8202a41de8022844318dc2db81f2826f16dc09b41f7872233020f9c6470bb6129c71d41ad9d6e3ea4834900d080606b400a40eb81d6115c231896c838b10ec78941c38b7a0a6a0d7c33b018b03141e081f282ff097c1bb40db8b86036c683411981b63daa05ec0930692035204fcf351111022e593904f017900d6005809f012a022c0078dfd01020ef41e0817f053e18240428119035e00d20bfcdfd07820ef4040809501463dcc11d811983d206bc0e140f789d60882079c4eb0bc23ea204fc00f0b82002c27a810501ee027c0f2908b03ed027e04887b88117002c04582290449022e005800f044a027c0e28f5709a23dfc045409f844a121c7eb84f50cb6163c21c800f08fa3d5c239800b038a170404f8f7f01e605fc76f409f87a2366c08c408b8b820f0c25884b307aa022c05e809f0c5a07040b2900c844b003c2e0865b0891062e1e0802e81bf02542e080d7044a028c782818b047608f406f82ab07aa18541ec422387be0eaa07ec3c1067613c47624039971637f2009c5bb0541002e32d84f50016175c007801309d6196c1b583f707fa00e2009c0130cb6002c34b800b0026003c6bf865b0b823b6405c862d09e63adc2648db301fa0cf2009c65b0016003c009868b1bb1004e32d800f1db2004c18a8039867a36ca009c00f1db213d40cd82ac8017002c2b389388017196c00783c31ed6004c84783151b660cb400582ef0635002e0078db3065a0c541118303001e0c54427835100161a4c01c422389ea074435783750071004e00783c31ed6088c84782ef087218ec32f878d0ec20afc44084d9001e0f0c2e08cbd0ba2004c2d34223801e0f0c7b5863b0cbe1e343b0839f0772088c36183610d250ee61cf8303196e0e7a111c3c309ea196c7b5858b0446197c3c68761060616ec1dc8361157223b47b28adc877325841dc88a2873f003c1e184f50cb63dac2c582230c76197c3c6876103a20e7c665863b0cbe1e5c392878d0ec216ec1f583611c3a233c0db8a5687d724fc1dc889e873f28b44d2836112750c560ec847b073d0bbe1e18f4f0b820ff425b8e4f1d6e06b41ea808d05de0c5482e43a989d617041d483c320024194834823d005e02ac34f843a8773127c3cc43b79c161e4c34d8e048753024c1a48d78873f0f0c2e083f708d20d14751900d035a17aa009c3c30c5a135c317903f1b660b2c196801286d73ea475b85d1200500e631a8038823f3d4c08f40ab803202aa05fc5bf017d09f63448f1a818b13c413e406d80da03120e1cd9903850aee1d3839e815702ac35642b7821a0ee205fc0bb017d068e03e81a2829b0dac031411982320534697420b80fa020424c410f821e115c7fc42019e920fdc18841df81523c1c1db41d5852e0ea2092c12505b9054e0918152834f082c10040eb92d611744bc40b987863ea444883ef017203aa0acc2bf08720d8c440415582b205540d3812682c7058c7a081d50c5e41c41a082ba83ab0b140ef8163058a07544f841df85ca003a0eac34105ca0d6c27282cb1e8207540ef83e882c7058c252810501ee003a0b1d08102c5079e81888a282c7079c00789f1065a0d1c0b182b1056e118c21c42b78562382c3c58d7b0f1a1d1400782b708220fc435443c7a09a003a0b1c54906b6007a07ac16301e90986130872e82c7058c57b8163078d0fa607d8109005d0f1e14989dc877725645578563154d0ece2bb9034875f16e42db892e8543078c1504215842a0d7481e414ba0ce0b140f4814a87572d4c59b430d80560c341d743a9852a248a1d2c5491cde007a09bc561026d0e161c288f305ee29ca1cac6ed0b66) (ReplayFast.packedGroup 6 0x6b43148406818701b417b8259028e00ec2fc849f02d6129c32285c11cca42d418a83a90ba204cc13a406d80760bdc24f85db044209fc802832f00da0c547aa406d84fe3a443d7849f05ee08842ed832f1bba00ec802851304b217e40b584a7084e12f4044806d0b62425460181f3170a40047a78e7917060d947d1873f0e560cd45c0834513da123c221406d967e38c45b9403b8bf20bdc24f84f50b9600ec1c1834717260ccc061858300da022406e862d06b2176c197835f073e29221afc5db094e109c25e85b118060d8c0f943598b06037426b862d0bf22e4c0618089068e172c17b849f094e191421384bd06b233043d7835f0b621dcc3ae8363876a2e1457d83c486bf0c0457643598bf22e4c061830106a3175441543378b6217543f1433380762e4c1c184f505ee09640a385db065e0bdc12c83011d1e2b3201dc301060e0bdc12c85f9093e00ec22c8387088a174419984cb15e90cce2e884cb10c220ac2198a2e80770bdc12c8301060e13d4541883f087210cc1ed8ab91562176c01d4259893e129c12c83bc865f0c1c01d427f88b209fa15dc2f90b761c1c44c8bfc856f18dc6ed406180c20d7a150c1f10ed90a7e2d88591003e0eda14ec29701c10a6e1e183c51d6d012e173804a84ff19142538350842f049416240e5894a0392029c21700a503862c880e084f30aec852415385d2054a13bcf490535070e43481c2815700a405540b98b8602e2089c6430225096622d853a845316544b342058912406a0dec2eb06b106862528034832f039c705417985ce0a8209bc6850af20fd206cc65f0f1a1e4c383869b0eee06f473540658b721e8a018ca691436253c03280d9153e039c705878d0f2e1c1c3928031152e058c21d81e11382065c1488e1d026e1e6412c80a302f219ac46e413780ca16e42da8a9d08e22a6a018c4a511ba0bec4a780d9153e039c705878d0ec242040f08faf15360b9415980650706209401889c11b9e0a74077810d09e221c411880a31e6a2a3a018c78d052200c43b340d980ca0b9c06c876d03c2282c54b806505ce19441148a9d05660dcc54c40d9929e0194173865104522a7414b8825036a160c21982a51532155c67f4065840a2a7c53c8065153a15ac13f80a3026e058c0f889c1032e2df2032c94f040a2a7c13f840114f20a7c54c85590c7a19743c5874d0f261dbc39c86fd0f1a1d141cb80a30462207c41182b7151e12342098363088e36ac13c832f066603640d080650736285c08a80ef00c2179a032c36303fe192c116822b0a3e09dc1f2806509c237b215bcff706990a7e13f8205153e028c1188137104a336c1968ebd151e0da41a64205826e0a7c2bf82b71532411410242b794f20adc2898137053e15fc34285c514f21c04547833706c6125a14fc49d15322a7421b89c10b72253c1498409072e09fc1188639014604dc2548a69032e0a7c1c88393153512a64a78a9d13820a4c15282eb19fd127654e894f086e27041498409026e15d424e82a505d233fa239c575206910de09b82eb020d102653c856f129d0e761758ffe872f0784840849c856f15744a7429f84fe08c431c80a3026e15fc4a78a9d052e174c239427f816604de24e8a9704fe2a7c1cb8a990caa129446e82e5104a04dc1ee82b7167504de53482fb129e29e42b48e0b0f1a18ec11880a308020cc4829805b20d604dc54d829f151d0e5e252894f14f215a4705878d0ec220941b08449138109fe13f834c853f27041778a9c84ff0abc53c8a970462028c1738a69104a129446e82fb04fe2a3c22a82a1026e2a7213fc2e7213e0a7c204840e840b36e42e28cdb0a220e7418c8205072e221a102c57f1922193c2e2882509c609fc2888483068210dc102449d943629a21c3c5d508890d4e26d838686a30d4c33a835081a31d64068449785d63492241c5f70a15043e43a8301021d11fe2e2885a88fb16d43cc43ad89ce143a002cc75193233a467f800517cd016610d805885c3114c31c82e086d70cb41d2432b82620daa18bc01f19a90c4e488836311f5077e3288e76827f0b3c77b4085894e0ef2025ce7b03de07a46e782b30ca20a8407d804b0916282c3378ff702da0cac33e812b028a0c4c1d6404b85421944154847f0cde19c433e8589028a0a7c73d81e903de373c07d82a105661944154804b02ea0c5c23e847f027e02141458544827f0784241813f1c8a000c0ef448395fa0d2c5588fcb160111fe6e782b30ca2159223ec6510aca19c223dcfeb045511de10a8cc688e716c43c0423184622b0a238c4e512510e4e0de8d828067007c019423186022a1a018c5bb0f1a1e4c3cb87610e0e1bf43928f5d04b208c470e803702f200c2060cb4f0aae260a028c0510726031c36d80c086ab15e41aa44658b46362a060c037197d00c601880c11c79014e0298e2e848f3bac49540a3848e0c1c051824686ab1a147ad424786aa11941808355048d02fe1e180be88db18f432f84698f261a6c68b44659426127450b444d8262403c0174355894a2362142c6511fdd091e512849d1451028e18183548073028c14280388147028c1238f7288934004247444788aa3e72166c3f70755051e5788301155104ee855813b028e0b32145c52705163ca2222c4a717a63302221c639056109d613a8e3a883b1704011440f88f2103a157c10d083a)) (q (ReplayFast.packedGroup 6 0x25604a80d6807300e406b8039012b0c040c84039812a00e4248865100e201d40398e9501fe0b9c159876d178e0ca414c8dc4812b00e4248807500ee026404a80d7902a0c1c3fc409980721244180818b00ea01dc04ac2e918d101a603c80770b6a167430c867a80bf060c74a403980d200e40c180951d2a024201cc039012a017c0484095860638d2048c7f906021fca01cc069007201cc2338465012a090c05b8165092610b432786510c9a049c1f3882d013202443408bf1178a10bc15f40998072060c04c4095807211942d28fa880d300e40348465007201a42338075012a090c12280bb005a077477a87d5105a0f9c06b813b094e065206bcc8d18ce146463e409580ea321403485a50b4200e403a80731796322409d8095019a072c63785fd190e035c63181850cfe0f2c6008667084a31e4641840d04060a5442240d780ea12fc641866918e502563428613156a38b2034c07500ee31aa02fc07300ee0ba45eb4039a0ae025402f80390b9e0f0c1ea405f80e2061c0c6806901ae0efc0c7403980e2415c01c89e31afe06e424983bf04e2199402f81d3089506e603c807317e6066c2ea80cc833720bc180885e832b212c180881c831f0b0c138413b90a20c0401840cd90ce0c04419400987e20022048cbd517f214645f740098d0e05ac76e81051f8e1704244809900120f3401e83cf012206547c48bb4801305ac039818f178204ec00440998972091415a82ca801303341e48099001201cc03b8b8717ba3c445ec41958132002403a807919022e3c5ff8f1118ed064640a818b86061fca0a6c16d026704bc6e7412d85ca33fa085c03507c6042a08fc0e70069044e2b3855f0451042e085824902260be417a80310a661202089c1130069042e085803502260be408f82f50566039c2dd894903c6306c26b87d2823f1294841411381ce028c087c5bb0f31042e0b5800b0b76042c17e80e703c2043c3cc410b82d6092427a810b0016039c17e85bb029a043e1ee80a282170bf42dd800b01ce053465984ad1c16127c05185bb0f1a1e5c3b0872509f2135c087811102162b72088c2bb1c39043e051898d0217336410040f98a2e3482075c07f010202b40578f3e81bb02040c540b1802e01ec03f807d20fa3d8c3f3401389b21544009405795220c0456840418b1e162c2f08210806703e4075863f08ae02c40208451003e197c3c9878b0ede35ec019805702222cfc4bd8113053a047c59e4033801e0b9408780eb08ae18fc00f865f0f1a003c252804101ba2b2448282fb00660adc2d7885b169503ae02080dd001e1294075810b15aa24340cb82fb0f1a1d9c15b89fb013a2d7a085c0eb0216003a087c4db0b66429c21840eb801e1294058804101ba007c0888b59130a242c14e82fb0bca1e6434485b51afe27da05ac33b091d02c605880eb008211fc228801f025a115c31f845d016a2c044828b93159225fc16082fb1e961a743cb84a30e4a13440d88e88816b04b40758041021e02c42d8863f08ae03ac0c880b4825b02c4075812d02662cb20c8c0dd003e21d417d806282672b0414e8978825b0104231810f01b502c6075804108fe02c4087c43b00dd03ae075804181f2043c00f8223001e12948408197076207843c682fd0ec201047d7843b041d043e06e801f021e10ec07c8223156e083a087c0f901ba007c111847d008103e60868f7b001d037606e80ed894a003a075c45101c90376228865b01f203740dc819481bb03e422880dd0c760c5c1968eed021d037607c80ed01ba03ac43a8057053a11fc05840f981da066c07c812d08ae04cc07684510322076459e829f023f047c2f241d988fe2e4c14f8b468323007c2ef84df001e18fc0cb869d0f2610a465d413381da19d400f8b3f08fe2e4c5a5846d168904b607c84570016042c56483011515042e0cb878d0ec2007c21140f981da19d433c8451003e076408580f9001618ec0cb878d1bba04b46868317053e0cb45978fc5023e0ed46188b2a825b24342508b2c8217114407681d908fe04cc33a801f172618ec085812d052e2fa416085d509422432099c90f09422cba096c8a7094225e2076c0a301bb11440dc406585ea0192061c575207501b6720892c808f316c69a812d184100ee036804705ee096424f84a70c8a00ec31b85b71c760c1c18085d501862bd413b8a2e8187127c17b8047007616dc31b84a70c8a0c0471d85d505c22b2201dc04700760bdc06e80c3093e129c32285b10baa38ec31c8f5481bb011c01d82f704b217e406e8b73072a175407687b30d3626645e790b320090376023803b093e38c48028459070e030e1808ae680db0c04061806d05ee09640a38047007617e424f84a70c8a38c406e86370b6e0d4471d40dda00a2dac22c8386818701b4023803b05ee127c253864501862cf419b8b6a818717e417b849f094e191431b85b71c760b84160404780da00ec17b849f008e030c18083151b660cb45728ac70b6e1ffa061c301008e170473284eb007617e417b849f02d60f0c1d490b520d217441198cc107aa1ebc0418707056e0d3c4ea83d304a9011e06185c1007617e40b58427097a0f0c06e81910c5a18bc3138eb707560a6c20183ef083a0f5402385ab04be3dd206ec3c30b8213ac32684070359030e2e0806d00760bdc12c8427097a051c27580c30786) (ReplayFast.packedGroup 6 0x11a002c005005100ae1598655063e001617282a905660b1c84085fb0252141c03e807f00f6005c151800480530b9416c816d0caa194400e82b3058a09a4001815a804f039c0508146803b007418c827302da009c00e831904e60acc091811d02ea01341644027803a009c18c827305660b9409186991fb5009e18c827302d900760148325003a0acc013802d0642033c015832300d60dfc05480210de60b9409e8fc5013100a61728028814315542ae811b08fe08a2014c27301420084054837b06f20acc766802905b50286159813d0172028406682b30b160df41bd80af042d033613982b30d0a312c6e6837d087e0b7205cc13d017203342c4837d06f602bc092876c819b04f415980a18142148a05cc13d056616342c78dff014314b47fe40998ca214a42c6409580ee1b1c0f482d280f30ffc1b8888280ef07bc792407587be19f414340738d0a3312038c557087901a60f4820d047a1c0a02fc1ff00730bac23b4029888214da010ce45004100962da859880130024012878d032e0252012c0250052017c01c85c300720f0c03c807707aa3714677405f807201c41e1805f00d241a411e80730c6204c408482ca80e70f0c806901d207e03a416540698c5a18bc81f82ca80bf07dc01c4029804a10ec004402580720094272805f00e9009605c8707005201cc0128f6f00520c043e64025804a00a201cc0690012003c01c819a80d3066c004800f00d21dd43c7819680d300240078069019a00240078099105a01c42e380a109ae02e470985730906178c19c831081430264416807900ee167c2e880a1017300a418088268143171c004800f0caa01c4271857319b6120c0d582b90269026603c80770fb901962d8875c80bf132c83482891e3d00a6004807300ee00a443380d700be1fb42dc87d10526065c3c6870704a607840f1806480bf002406b80e70052219c038805f0f86026440a82f7056610ec42a863b032e16dc031878d09421d8402e8845067e0b341fb814b04da3dd204cc0d70052219c42f8069801201e403b8733032d017e00480d701ce00a44338071056610ec42a863b0b6e017c0f081e903de32cc6c3882d09ae195409a405f8052219c03c80770012035c0cb878d1bba166c06f885e805300a423f88550d120024774800f10be00e60cb8e991d3500a600480290f8601c402f81e100d2026442a803501ce0acc1658ea1210a03bc07f884501463cd40e080388133078403ac163001101a602f81e110a200a43e1800910be01a43c68ddd1d3601960b1885480bf214401487c30012196c03c807700be217c00f806510aa01a43c68ddd02021f745c9882c80d3002400f866308c200cc6de884480cb3ebc7728e9a80bf002402f8855006a00a425287c280bf00a412387c280531f440048071005221540b1843b08fe07b40fa81e10fda214417e849f00be16d442f84e5125220f42b8832a80bf002431a807300ee30ba014c16b0012002c02f841f0051017e004816b0016065c3c686df00ea01cc33b86750a8e05f2014c00902d6002c0cb878d0e321d843e8856700ea01dc27c8621102a0bdc17840098012035c093802900121fb417e805f00ea01cc69982e910a2127c032817b02fa06c4077815310961f4440a803b10ce0d5477c882d00262152032c6e30ee21b843a386e7024e002402f8d3310a2127c01487ed05fa01a442f80990012017c1ed88450c721b8c38586e5024e34cc428849f05d200a43f682fd00e601dc050881503c2019412b88670b763be442a409981de002402f8d3310a201c41ed82b3021203ec42281c10be200e63e9884a801300a4004802586021f92004c02500120c0c3e54025824e0bec03a807300ee0a44012803904aa19d40bd86e50e463872012c02503c20024093805f036e026405c82ff006102e602f802503c2024204cc80501231a1c24481bc804b0a4409382fb00e601dc127802500731c2c3908e1c804b049c14882fb00e601dc127870d0dca3a5c004805f004a0bac1818073100a203423f8da906aa024440440258522017c17580290bf20a94093807100ea01e4039807716fe2f7c67c8c6d19ca32b401c8dc502ee3034248872901c60a62004c02900be002403a8651004a17e414a82a505ce0acc6368e8d05b9009601281e10eda017a012c12705f6017c004807300ee00941148291049e1c343728d330d79009602f8651024e0bec039807705ce0acc8228c4b004a20b42a480990b76136478e84f8813301cc03b87db0522093c38486fb08f50246416854909b23c62014c05f001201c4048809901721f0c24f813b10ce0f0c40a82f70076212c32783fd0392393c75b83ab08d603a425180290032211431982070c72139441688550bb6190c2db8e3a82770244437805e817302e4180805f20ae20ca05cc099024e3a5c18086e7093e0bec048805f001201c42fc813b0606209c3f984e5086602e209dc6370f110246048805f20ae0332048c099024e01e403b849f01223a5c37187710b360c04417409180be01e403b881510be0bdc37a830701220a8442a412780121efc18087c28133026402f83f110a1026602f830107e200c202fc837060221b201cc2f900e601dc02f4009801200e4252881080730024181886c8013002401c405f8b720dba01cc09505ce025401c807500f201cc5f1805f18e1)))) (q (q (ReplayFast.packedGroup 6 0x10ec4984081894a018203fc455009101f631b90ae80f70fe44584071a166028a013cad9004e01a44af807b13a201c4568816303ea07b44268ad5001e416c2fd830d15ad009e034895f00f627440388ad109ca01c45688b931252009c5ab8ad680e3047c038879080f701ec56b85c908762b44034884d006a05cc247407b88762b444af85b7006a065c3c6841f00f501c63b081e306c201c4013407b80e232cc013407180e21d847d78ad500f62b5c3b08faf15aa16dc76b84fe80f7423c09b8ad9109a042c01a89d10232123a038cddd0ec215a42b3856300922b6456b813715aa13f41968dbf0b8e174472883b507a101a600180478d6a382c3c58d7b00c20f1c034804680d70c0c490406982c60ce43544061806a3bda016c4b302ce00b200ac4e50b7e120c1ad904d0bc60f0c2659069039e04c40178eb70156005434f81a880bf0cc4024405d83c617a2022c5810b8a1cd44948b93068e139402283d880a308fc14183d88087164400f82f508f9005e17285af008607840a28179002e02b4040807f00fa000c6e780ef00a23ca42bd8ce91a5241f42c9883080a3005c33a867710f60f8c1468bf510fe027c44d404f859e002c77b404d8aaa15ac0a3404b8286052401e8bbe8093000c21c40478006003a020c56d01b100ae0158040801b011c2dc800c808f27242d889c6808307ac0f882630a16139c1f4402d84160c9a015c5810afe10ec00181be804f2b4c1808a92803b0ac40138acd032e1e4c07380110012007456386551596211c2e7843b00060acc562821d159213ac319802980d202f409a402780120ac4025895c8013009c0048ac5139e007456382b100222b2c4ae82a51d8e158c17380030afa33fa013c0111596273c2dc82b1159a065c07387930d363b1c3014009856200740048ac6803b004456585db003a2b141588029159a0a8400885131596273c0138ac90cc237743be807112b9009e1588029159a1944008801d158a144c2df84e5034e009a014c2b1032e1e4c34d80111596039c01489cf087a2572014c047003b004456582b1003a2b3401481fd009d00a6158865103f2009e1738ff4803b16dc23481968023009c5668011003a00a42728a65060e28944948002805300444e78027159a00a40518ac90b6a120409c4011804e2b3400881e10055004601482310082129c5608027159a0bbc016801115be2b240138acd0c6a00a40518ac718261e346ee85b31c2a1d741768a6480830ac47fb8040805700ac023c43b158901060138acd00222b1c01482310c86028c82f8e06805b058c562402780222b1c4ae8179004d00ae1588011158e13640158ac90b6605e46578acc805700ac0bc8acc8057004456384d90a9a05740cb402988fe2b140088ac700522b342a680210b921a245d98a25032e1e3402e8ac915be040a014c011158e2574699802780be2892010c95d0042000c7f9402188fe007456689cf158a00445638db50b0a31142428a25099e01841c5401d958a273c2dd8011158e10ac4ae4011802211fc5628157159a257431d801d139e33448478ac8803b0274008c15700222b140048011158a2b342b9800f172603da008cacd006a004400e8e7a802300d4001857b002206ac0cb878d0ec20acc32a810b139e25742b3884703c207bc7d78ac909d604d200ecacd05ca00d2008ca65006a065c3c68ddd014617442f08ac90b6638541768138801b16d455540099726000a002c00900a1000e17282b3058a000c0248dce8007009c0e68003051600140068549081600842c6858b1e5a084c7978029020207c42828501014e16a454180971c161e5c3928041002200744fe40218caa0acc013800500060734010802a804f21ec1598003001a009c2a28028804f373c0028027001a12940168a8302c6401408580418c0e2732016c005004e099402480ef01b6003400180fb021a028c01681ed050100b60f08549200a07945fa80410311009e006800305660aa42a2858a801b0acc32882db001a39ec00181e905660b1c02482a90ca2009c33e8685028a1624015c5250269009e32882b305ba1944099866e801b003432882b302c20b6a006c005001a008640d883e801b0acc16280030ca20acc0fa81ed0a0204d2001c2b305ca0b14010800303be0b9415982c701f6009c00b808f0019009e1728d2e804300841728d2f05ca0acc16380fb0006077c0cc402185ca0acc32a82c7009203ec01080170376009c0478e49095a21ec1f6402785ca0acc16380fb0092005c0f4854280430f8c172800303be34d47fb87a90e59000e00182e50299000e00182e505660b1c172812f05b1000e00286570caa194431384a505ca0acc0018f2d1e5e0b5c79480a7016e008424682c71de6009c0e1847f044d009e205834b1fe233fc83e829714c5008608681c7029d007643b85df1c3a23e40db8b12802310d4002c2e5000a00740a88e7b000a00741598003004e00846e7812b02860b7c00880298b1611fc2c6402785660a12010c0211cf6000c43d840305660074163812b0286043451c8d2a800b420400282e50052045400e82b3009a06047bd80ef021a04bc72f86510caa162c08d802c800b00a417282b31c9a00a409182e5022a0074159802b000a0d0c18f865105ae331c163908101de04bc134802d01ce009c0a3872d01f100b66928bab071a) (q (ReplayFast.packedGroup 6 0xb600088f2804f000447040218002256200fc00112d1003600088d2801700044c1400980022d3a003c5cb06820eb2000c007087602040004007800e002400582a7000e002c09f4007800e002401a80bf02c50026252800180121ea4034800921660004003800b0cb60b94006843b1ef601dc84080ef01f63fdc0f4828d01ba0ddc1f4825f05590036004800100d2011485980a301ce00347fb800b010a015a006c00900d20114021400980d20004003802d001a01a400385c1001213940b1802703da0d1c0284009854a0004073800d0016196c2c383d302590006030843b001a000400489b10606275a004c01f00c210ec00680010d26058c0f0863b00d2002418188ed049a2bbc70585b90f1a42cc818801c801300340038009145a0104530400180c20024019830700da00045ab830314e10006030843b004201a40b18009006607fc2ad90a903c21e4c37e822d00da03243c587170ede18ec1c1830313b60c2418585db172e1474290862107c20b542178000806700840048061087601a4022803316ae00de1488a30806726d414b89a48043002485487970e4a156c030816303c210ec0348e212052074400f8021006626d44d28b971d12128c11c403380c2058c0f080092052007c5ab80298ef628c2010c1d1001242a43cb8725001a00845ab88d114620c3c52c402183a226d403d89a504de26b200fc06d00c10036006805d00c10036159800701e6001c0cb878b1af642d42e88fab094601a400680070b82007c1e18db307aa12641a48f891d0d003602e800b003e00340cb878b1af6001c27580091f5217447d5809b1d4e113c4ff401f800e1f7c27586550c6600a4034400f89d61fd405380b704760712006c00709d61f4a003c01f087601a400781970f1a001c31a80ed21660114051836d0eba0cf4180800c800f011c007801f00d2001c24380e500dd007e03490b3001603b40238421006e008402380ed003e002402d8799001203b40238021006e013c00584a1123222e482d80331235016e027800b13da2cfc82d80331681013e051800b003e10843cc4037808e013a019c27d00d1008602380ed0012002c210803700b600cc00f86cf0016018c25089ed167e416c5a08a890041018e0058e2880b7028c0058033003e013c21086ce809f002c01bc6cb060200da023c0ed0b9e1c54224800e808700c4005830115b500de55185b51385002604b800b00122544005806a801300dc00484bd014610ec0218047129a248c230804f00b616d42dc8955048e08a2027c0470876248c17c8948808f00dc021843b008e0bcc17a8924808f18ec21d816300d2002425e80a3068e0e940318047017e0c6a023c5cb00d20d1c1eb816303da160412385e30742003a021c43b00d2002425e80a311422294361889d08c2010c02d88ab0b7213940274037801605ac01b86c305ee10ec4a8403782d6002425e80a30016011c4a8894d00d210ec23086f1124616e401b4047801601ac023822902d601b6034843b0089011e005804700d70c044b14047808e01765c9806880b71b3c1b5824a808f002425e80a30016011c4c9897d011e18ec230819c808f002431e8553080a17e40058047075e09840348307005a2502023c5f902d601a421d834704820c6a01ac00f09ca24a40234009801600d436b803500b610ec004806b1249002631d806908fe08a41f5848702c6078400785bf087616e402e83a51ebe382c06c878d001225945cb84a31ff61b0c0f3405d868e01a202dc0351f71013e4948228806b039c034800b006a258c4b0843b172611fc4928965045216e4236403580161454252806908763fdc037816303c210ec25280e700d200d401bc045045100d6496863b0016262c4b0806d01b203844c7402783ea058a00bc5c304ce0344135400b804e01a4859800b006a065c3c6876101ce13d4252908103c23ebc01b848f0f8e21fc418801702dd00de00580690b9e05ca013c00b006a009c0b89081018a123a013c0351fee01a419d8349001600dc3d48035078600647a7844d0752009a01bc069001600d4016c5cf01d642040d7848e804f03c4098900d035a0a6c74686270176075c1714019847a422a008c0190b9e0f0c098802d07aa0234045400b8016042c01a84a5006d002e0088301004e12f4005811300d2026427a834f00e21e62013c1a1009d0046005811309ea27241b389b903aa18ec78a400b8342002c0278197097a1e54085875b00d2004445989b9216626f423081928023068402784bd0216004418088b48023068402780690016065c3c6865b0c6a127c768830113c242cc0088db3065a016c7fb8026809f027c01bc0970016065c3c6876101ce01f401b88b5114641047ae8ed711dd00de03e84f5009e0264050800b032e1e5c39287930dfa1e34383876101ce16ec05481e31eba0d8470e829100ba3dbc27c8251045600dc063808709ba09ec358820881530c04450407d8016065c3cb87250f1a02ac03e811120d61284575407d801602ac03e84a1214101f60558069032e1e3c3c680990c6a01f43ae85b301520c044de89c904fa02bc4df40ab80d2065c3c6865b0c6a007425080ab137242c476889db13c209f401380af8d2236ca055c0e70132043a054c301138d028618088b2813f042c018830113a5026601a84a506d9025e8598068811f) (ReplayFast.packedGroup 6 0xac40ac805f1a4a3f6c68e400580023bdc49c800f069a002c2be85851102007415f847703fe0e04002801f094612fc03c809519961c7c012401f896a00a2002c0010afa220449c847703fe0e0410a84750b0a00141528d8f033e0dc404a4005800215f4440893908ee07fc1c0821508ea16140ed8cfd074600840cf8ccb000a022200ec001001615f444085851272003c1a68427055e122c1588453003a0d7466381ff003e076c67e83a3074e00840cf8ccb0112170c3d5401f8002122c00782ab07f6363c25d825c803b0004007834d055e0ac4229848b001615f4440858512723ffc65a80391c8608640ff801d19fa1e6c64b400b80023d1c15f800f069a002c157848b0562114c69a401d800206dc5078073007628c2005c0010016282c440400f8002007c266801d001e37541ae8583090a19cc49c88811dee331c0ff802319961bac012877b00020d843b487250d0e3f94744402583f628c2011c3f1000100861498036803f000400e84c5057e0abc24482b100fe34aa00ecd330001004e1498291143d003e048800080130024000803d001e0e745718e44801f003c722803e801f0004157800f08f2004c00084c500060d32007c00101a6003c1028402801f000400780d3055e000c268834d0027000c15880111a55003e0528143058e3a14001804b1c85002e77b8551127100261758001800242cc0304007816e370a002c0fd01290006009802300fa00bc000802d0602009a000c00500e200040f08020800300bc04b8071000e004c004801d001e007c050800b010a0134000401f803e00742e1802f001213ac01081f10002158c6cf832d004a0f0c2d6402584be0352010c30721020172007c639003e01440458375014213ac00781e103c600042df90a500c1003e31c8d83046641a2002c04505f618e401780090026001c2378b7b0df21c743be8747010a0acc001809f052e3a240d982e51fee0c0403d830507e6069420b8f03014219545c982db000202640fc800f045e1774002401d808e0074017807d0c72004c003801f0baa002404b807100ca1e14183877d00ba000c01086010aae158c0508b93000100863b8828f0116173c0108001076607c405083b91ca900862b18236803b01f402386390baa00bc004809700ca1df4009800706060c0401a8003003a39cc010401d804202642ab8b930141004e00980250002007403e40258b9200aa00ec0850026000c00e8097006220a405a401d804a18e4009809d0146001c3c287650b920f0c3d58f6b065a007405040258026009419680850b920f5c1e883bf091d00c67678096804b0214009809d004a129404b40258146001c20f8048803b057c04f40138f52004c021809f011a004c0518007003a18e41808032803b1d7438e83011c3a00bc0278030802702342e3800700a2007431c8013000211fc051879d0ed6010466d80a1004a1eac0234025804a08d40384041868e000c020805c80270234009804700ae020c0288071046a007c0f185c7000e016c3d480a280b7011c37a8049076a3d62009c01f00a202342e3885b014603cc00980a080af136c028801f03c6171c0038071046a095c38487050ec61dac27e8e9f0b3901061678084805702e40154007800e010400085bb015501162a38084800f02140038041000216cc02385af1ef6420407d810903d2037438a817f07a901060038041008a0182021c3010085001e00380228083001c02b83010081015e065806d00ae0142020c0cb0082010c02bc92b0b6a011a022c347008a16043524007800e16e405540078b6e00042d8804709ca02042fc81f1000d013e0db8026809b07c4840404986a6011a017c4a50109008e0368301008100661cc8048802f15a4024401588b20122008c45f0091003e2db8a02801b358c061400b8c6e0e3a004c08507c6002c006800f000211fc004801517260044250800300de0c0c02d4011801a003c000847f001200545c98003002e00b2007c00f008e013c0f1801100c6128402b4011801a004404e8008802301342e7800f008e19d42b185d51406040c3be400f801a3d5c2e083c300d200240119001001e024c1ea400f80320f0c01781310022125400784a3096a0282011c4f500d20f0c2e0822507aa008c0538f3f1b8a420404240698b82216c006404f801a013c3d48008809f17547c1804d803a1284016400980121284034400b80d612840054015809e02cc2e585f90b1a005404385f90b1a012402680a1001a011c044808f1d0210646a9809b094202a2047c0a109be012402683b50a5d013e05080b30bf20d1c7658241076a011c043804f015e155c250806a809f137c297400d814642cc001808f0606013c24f800c80c3000c042401786060032003c0170282001c11e83e8808f011c1808060800300043ec40b9800220e2057c001018102ae000841a8153000418940a18002051a04fc0010781026e0008388813300041dd409780020e12047c00119b9023600082d08117000407a4087800227e2042c001037d0206000854a80fb00044f3407b80022a52038c00114e501be0008acc80db000457b406b800222ba034c001123d018e00088be80c3000457a405d800228ca02dc0011499015e00089f280a300044ee404f8002296a023c0011559010e00089ca80830004557403580022882019c0011519))) (q (q (ReplayFast.packedGroup 3 0x146b18939054a332c0098b9e800b0004157800112723bdc00280170562017c00882bf001e0d3400a80a31f2e1d243b28f5d1996002c68e8d1b0cce35fa005c00112723bdc00280170562017c00882bf001e0d3400a80a31f2e1d243b28f5d199601dc00588810c9a002400d825b117a0d5c72f82bd0b9e0c7408b80190346126a00cc001020a19fc333815480230004002800f069a1fec158801108f234aa005c001000a144c00585890d0a3ccc00080051dee24e400782af057e191c1a680150a26056426c801701460ac402f83f308221d243b287390ede13ec00c821b0829002e00089391dee001400b82af081e) (ReplayFast.packedGroup 2 0x3afc284805305a60c6429e400b8002002400580051ac624e444080111e860a946c7809503e2385c01c831900b1004649c800900160854663821f19f5002600082af056200146b18939001e0d3400481b500ce160c008848b054a0afc10a8453198e015469a4011800219341ef867d04f1002e00281070002)) (q (ReplayFast.packedGroup 1 0xb6c09184a5024204740b4876d039a3ca474a80ad000e0fa41948498800b000449c80050012002c32683df001a01d4239857509c619f40f681f50162) (ReplayFast.packedGroup 0 0x41758001000a000c5058001000a0acc32882dd001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23874 : (runProg 6 (evenMask 217) (s23874,get4 s23874 0) p23874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h40 h63 h64 h76 h84 h90 h93 h94 h96 h102 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u109 (R u102 Z2382 102) 109) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23874 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4334,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z928,Z5299,Z928,Z928⟩,⟨(R u121 Z2125 121),(R (R Z7063 u40 40) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4582,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5529 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2283 76),Z7384,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨Z473,Z5015,Z473,Z473⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5668,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2590,(R Z7696 u28 28),Z2590,Z2590⟩,Z3521⟩,⟨⟨Z680,(R Z5154 u84 84),Z680,Z680⟩,⟨Z1817,Z6625,Z1817,Z1817⟩,Z2704,Z3829⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4394 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,(R Z5429 u93 93),Z977,Z977⟩,⟨(R Z2186 u122 122),Z7168,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4907 u84 84) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,(R Z5572 u93 93),Z1224,Z1224⟩,⟨(R u62 Z2367 62),(R (R Z7474 u40 40) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3352⟩,⟨⟨(R u76 Z525 76),(R Z5058 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1698 65),Z5700,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2638,(R Z7750 u28 28),Z2638,Z2638⟩,Z3617⟩,⟨⟨(R u7 Z723 7),(R Z5190 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1853,(R (R Z6834 u40 40) u104 104),Z1853,Z1853⟩,Z2755,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4429 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,Z5464,Z1072,Z1072⟩,⟨Z2230,(R Z7255 u28 28),Z2230,Z2230⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z335 7),(R Z4952 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1322 90),(R Z5608 u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z7559 u40 40) u104 104),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3413⟩,⟨⟨(R u76 Z586 76),(R Z5096 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u102 Z1744 102),Z5776,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2662,(R (R Z7810 u40 40) u104 104),Z2662,Z2662⟩,Z3666⟩,⟨⟨(R u76 Z791 76),(R Z5228 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u102 Z1903 102),(R (R Z6896 u40 40) u104 104),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u126 (R u102 Z2806 102) 126),(R Z4070 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4456 u96 96),Z141,Z141⟩,⟨Z1114,Z5500,Z1114,Z1114⟩,⟨Z2254,(R Z7297 u28 28),Z2254,Z2254⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4977 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1392 u95 95),(R Z5635 u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u57 Z2522 57),Z7629,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3454⟩,⟨⟨Z626,(R (R Z5120 u84 84) u96 96),Z626,Z626⟩,⟨Z1771,Z5812,Z1771,Z1771⟩,⟨Z2678,(R (R Z7845 u40 40) u104 104),Z2678,Z2678⟩,Z3776⟩,⟨⟨Z864,Z5249,Z864,Z864⟩,⟨(R u7 Z1995 7),(R (R Z6987 u40 40) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2852,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4347,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,Z5304,Z943,Z943⟩,⟨Z2141,(R (R Z7102 u40 40) u104 104),Z2141,Z2141⟩,Z2913⟩,⟨⟨(R Z270 u38 38),Z4608,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1171 71),(R Z5545 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2287 76),(R (R Z7391 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5022,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5674,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2607 u122 122),(R (R Z7713 u40 40) u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3530⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5162 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1822,(R (R Z6726 u40 40) u104 104),Z1822,Z1822⟩,(R Z2715 u84 84),Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4400 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z5436 u96 96),Z989,Z989⟩,⟨Z2194,(R (R Z7197 u40 40) u104 104),Z2194,Z2194⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z322 71),(R Z4916 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1232 u96 96),(R Z5579 u93 93),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2408,(R Z7491 u28 28),Z2408,Z2408⟩,Z3372⟩,⟨⟨(R u76 Z573 76),(R Z5063 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1704 65),Z5755,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z7757 u28 28),Z2647,Z2647⟩,Z3633⟩,⟨⟨(R u71 Z740 71),Z5212,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1864,(R Z6844 u28 28),Z1864,Z1864⟩,(R Z2767 u125 125),Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4434 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5469,Z1076,Z1076⟩,⟨Z2238,(R (R Z7273 u40 40) u104 104),Z2238,Z2238⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z340 7),Z4957,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5613 u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2486,(R Z7593 u28 28),Z2486,Z2486⟩,Z3422⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u102 Z1751 102),Z5781,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2666,(R (R Z7824 u40 40) u104 104),Z2666,Z2666⟩,Z3712⟩,⟨⟨(R u1 Z814 1),(R Z5232 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1956 102),Z6926,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u126 Z2813 126),Z4111⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4460 u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1126 u94 94),(R (R Z5514 u93 93) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2270,(R Z7333 u28 28),Z2270,Z2270⟩,Z3117⟩,⟨⟨(R u65 Z430 65),(R Z4984 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1430 76),(R Z5640 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2542 121),(R Z7650 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3469⟩,⟨⟨(R Z646 u93 93),(R (R Z5125 u84 84) u96 96),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1788,Z5844,Z1788,Z1788⟩,⟨Z2682,Z7851,Z2682,Z2682⟩,Z3783⟩,⟨⟨(R u90 Z895 90),Z5268,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u71 Z2019 71),(R Z7000 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2858,(R Z4201 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4363,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R Z5419 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2157,(R (R (R Z7132 u28 28) u40 40) u104 104),Z2157,Z2157⟩,(R Z2927 u104 104)⟩,⟨⟨(R u102 Z291 102),Z4666,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1193,(R Z5553 u93 93),Z1193,Z1193⟩,⟨(R u109 Z2336 109),(R (R Z7418 u40 40) u104 104),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3321⟩,⟨⟨(R u90 Z485 90),Z5027,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1659,Z5687,Z1659,Z1659⟩,⟨(R Z2612 u122 122),(R (R Z7725 u40 40) u104 104),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3545⟩,⟨⟨(R u7 Z707 7),(R Z5175 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1832,(R (R Z6774 u40 40) u104 104),Z1832,Z1832⟩,Z2719,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4408 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z996 u28 28),(R Z5440 u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2210,(R (R Z7222 u40 40) u104 104),Z2210,Z2210⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z327 71),Z4922,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z5588 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u109 Z2429 109),(R Z7524 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3378⟩,⟨⟨(R u76 Z577 76),(R Z5068 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1726,Z5759,Z1726,Z1726⟩,⟨Z2652,(R (R (R Z7762 u28 28) u40 40) u104 104),Z2652,Z2652⟩,Z3644⟩,⟨⟨Z758,Z5217,Z758,Z758⟩,⟨(R Z1869 u104 104),Z6867,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u62 Z2774 62),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4443 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1098,Z5475,Z1098,Z1098⟩,⟨Z2242,(R (R Z7283 u40 40) u104 104),Z2242,Z2242⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z363 71),Z4963,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,(R Z5619 u96 96),Z1355,Z1355⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z7613 u40 40) u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3428⟩,⟨⟨(R u76 Z594 76),(R (R Z5109 u84 84) u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u102 Z1756 102),Z5796,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2670,Z7829,Z2670,Z2670⟩,Z3722⟩,⟨⟨(R u65 Z845 65),(R Z5238 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z6954 u40 40) u104 104),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,Z2825,(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨Z194,Z4478,Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R Z5518 u93 93) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2274,(R Z7356 u28 28),Z2274,Z2274⟩,(R Z3121 u122 122)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4988 u96 96),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1472 u61 61),(R Z5645 u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2550 121),(R (R Z7678 u40 40) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3489⟩,⟨⟨Z657,(R Z5132 u84 84),Z657,Z657⟩,⟨Z1793,Z5857,Z1793,Z1793⟩,Z2686,Z3801⟩,⟨⟨(R u90 Z908 90),Z5274,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2083,Z7021,Z2083,Z2083⟩,(R Z2873 u127 127),(R Z4314 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4374 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z5425 u93 93),Z971,Z971⟩,⟨Z2162,(R (R Z7163 u40 40) u104 104),Z2162,Z2162⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z302 7),Z4704,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1201,(R Z5567 u93 93),Z1201,Z1201⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7451 u28 28),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3326⟩,⟨⟨(R Z515 u12 12),Z5043,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1689 65),Z5695,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R (R (R Z7743 u28 28) u40 40) u104 104),Z2632,Z2632⟩,Z3591⟩,⟨⟨(R u7 Z716 7),(R Z5181 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1842,(R Z6808 u28 28),Z1842,Z1842⟩,(R Z2741 u61 61),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4416 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z5447,Z1046,Z1046⟩,⟨Z2219,(R (R Z7243 u40 40) u104 104),Z2219,Z2219⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z331 71),Z4931,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z5593 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2440 109),(R Z7530 u28 28),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3386⟩,⟨⟨(R u76 Z581 76),(R (R Z5088 u84 84) u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1735 u38 38),Z5771,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2658,(R Z7768 u28 28),Z2658,Z2658⟩,Z3656⟩,⟨⟨(R Z779 u12 12),(R (R Z5222 u93 93) u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1894 u38 38),(R (R Z6876 u40 40) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u62 Z2787 62),(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4450 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1102,Z5491,Z1102,Z1102⟩,⟨Z2247,Z7287,Z2247,Z2247⟩,(R Z3069 u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z4969 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u95 95),(R Z5623 u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u57 Z2509 57),(R (R Z7623 u40 40) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3445⟩,⟨⟨(R u76 Z598 76),(R (R Z5113 u84 84) u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1765,Z5803,Z1765,Z1765⟩,⟨Z2674,(R (R Z7836 u40 40) u104 104),Z2674,Z2674⟩,Z3760⟩,⟨⟨(R u65 Z853 65),(R Z5243 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6974,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,Z2829,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4554,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5525 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2278 76),(R (R Z7372 u40 40) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u76 Z467 76),Z4998,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 Z1515 62),Z5663,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2582,(R Z7691 u28 28),Z2582,Z2582⟩,Z3509⟩,⟨⟨Z667,(R Z5148 u84 84),Z667,Z667⟩,⟨Z1813,Z5864,Z1813,Z1813⟩,Z2697,Z3823⟩,⟨⟨Z917,Z5280,Z917,Z917⟩,⟨(R u121 Z2117 121),Z7035,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2878,(R Z4319 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4342,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z5300,Z935,Z935⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7072 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R Z2904 u40 40) u64 64)⟩,⟨⟨Z247,Z4594,Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z5530 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2284 76),(R (R Z7388 u40 40) u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u90 Z476 90),Z5016,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5669,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2596,Z7705,Z2596,Z2596⟩,Z3524⟩,⟨⟨Z683,(R Z5155 u84 84),Z683,Z683⟩,⟨Z1818,Z6649,Z1818,Z1818⟩,Z2706,Z3830⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4395 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R Z5431 u96 96),Z980,Z980⟩,⟨(R (R Z2187 u110 110) u122 122),Z7173,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4908 u84 84) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5573 u93 93),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2401,(R (R Z7479 u40 40) u104 104),Z2401,Z2401⟩,Z3353⟩,⟨⟨(R u76 Z529 76),(R (R Z5059 u84 84) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1700 65),Z5703,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,(R Z7751 u28 28),Z2642,Z2642⟩,Z3618⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5208 u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1854,(R Z6840 u28 28),Z1854,Z1854⟩,Z2761,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4430 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1073 u93 93),Z5466,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2233,(R Z7256 u28 28),Z2233,Z2233⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z336 7),(R Z4953 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1328 90),(R Z5610 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2477 u64 64),(R Z7578 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3415⟩,⟨⟨(R u76 Z587 76),(R Z5097 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1746,Z5777,Z1746,Z1746⟩,⟨Z2663,(R (R Z7811 u40 40) u104 104),Z2663,Z2663⟩,Z3670⟩,⟨⟨(R u76 Z795 76),(R Z5229 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6912 u40 40) u104 104),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u126 Z2807 126),(R Z4071 u96 96)⟩⟩,⟨⟨⟨Z157,(R Z4457 u96 96),Z157,Z157⟩,⟨Z1115,(R (R Z5509 u93 93) u96 96),Z1115,Z1115⟩,⟨Z2256,(R (R Z7302 u40 40) u104 104),Z2256,Z2256⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4979 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1393 u95 95),(R Z5636 u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u121 Z2535 121),Z7630,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3455⟩,⟨⟨(R u109 Z629 109),(R (R Z5121 u84 84) u96 96),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1773,Z5814,Z1773,Z1773⟩,⟨Z2679,(R (R Z7846 u40 40) u104 104),Z2679,Z2679⟩,Z3778⟩,⟨⟨Z877,Z5253,Z877,Z877⟩,⟨(R u7 Z1996 7),(R Z6995 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2854,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4350,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z954,Z5307,Z954,Z954⟩,⟨Z2147,(R (R Z7113 u40 40) u104 104),Z2147,Z2147⟩,Z2917⟩,⟨⟨(R u102 Z288 102),Z4610,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1174 71),(R Z5547 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2288 76),Z7393,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u76 Z481 76),Z5023,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5676,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R Z2608 u122 122),Z7714,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3531⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5172 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1826,(R (R Z6743 u40 40) u104 104),Z1826,Z1826⟩,(R Z2716 u84 84),Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4402 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z992 u28 28),(R Z5437 u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2196,Z7199,Z2196,Z2196⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z324 71),(R Z4917 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5581 u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u63 Z2418 63),(R (R Z7496 u40 40) u104 104),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3373⟩,⟨⟨(R u76 Z574 76),(R Z5064 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1706,Z5756,Z1706,Z1706⟩,⟨Z2648,(R (R (R Z7759 u28 28) u40 40) u104 104),Z2648,Z2648⟩,Z3635⟩,⟨⟨(R u71 Z742 71),Z5213,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1865 u104 104),(R Z6846 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z2769 u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4435 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5470,Z1079,Z1079⟩,⟨Z2239,Z7274,Z2239,Z2239⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z342 7),Z4959,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5614 u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2487,(R Z7595 u28 28),Z2487,Z2487⟩,Z3424⟩,⟨⟨(R u76 Z591 76),(R (R Z5103 u84 84) u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1752,Z5783,Z1752,Z1752⟩,⟨Z2667,(R (R Z7825 u40 40) u104 104),Z2667,Z2667⟩,Z3713⟩,⟨⟨(R u1 Z823 1),(R Z5233 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1957 102),(R (R Z6927 u40 40) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4462 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1127 u94 94),(R (R Z5515 u93 93) u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2271,(R (R Z7338 u40 40) u104 104),Z2271,Z2271⟩,(R Z3118 u122 122)⟩,⟨⟨(R u65 Z431 65),(R Z4985 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5641 u96 96),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u121 Z2544 121),(R Z7651 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3470⟩,⟨⟨Z652,(R Z5128 u84 84),Z652,Z652⟩,⟨Z1789,Z5853,Z1789,Z1789⟩,Z2683,Z3784⟩,⟨⟨Z897,Z5270,Z897,Z897⟩,⟨(R u71 Z2021 71),(R (R Z7011 u40 40) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2863,(R Z4202 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4370 u93 93) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z5421 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2159,(R (R Z7147 u40 40) u104 104),Z2159,Z2159⟩,(R Z2928 u104 104)⟩,⟨⟨(R u102 Z292 102),Z4676,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1195,(R Z5554 u93 93),Z1195,Z1195⟩,⟨(R u109 Z2339 109),(R (R Z7439 u40 40) u104 104),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3322⟩,⟨⟨(R u90 Z486 90),Z5036,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1663 1),Z5689,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R (R Z7726 u40 40) u104 104),Z2613,Z2613⟩,Z3548⟩,⟨⟨(R u7 Z710 7),(R Z5178 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1833,(R (R Z6788 u40 40) u104 104),Z1833,Z1833⟩,Z2729,Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4411 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5441 u96 96),Z1023,Z1023⟩,⟨Z2212,(R (R Z7233 u40 40) u104 104),Z2212,Z2212⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z328 71),(R Z4923 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5589 u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u109 Z2431 109),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3382⟩,⟨⟨(R u76 Z578 76),(R Z5069 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1727,Z5768,Z1727,Z1727⟩,⟨Z2655,(R Z7763 u28 28),Z2655,Z2655⟩,Z3645⟩,⟨⟨Z761,Z5218,Z761,Z761⟩,⟨(R Z1870 u104 104),(R (R Z6869 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u62 Z2777 62),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4446 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1099,Z5478,Z1099,Z1099⟩,⟨Z2243,(R (R Z7284 u40 40) u104 104),Z2243,Z2243⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z365 71),Z4964,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u31 Z1358 31),(R Z5620 u96 96),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R (R Z2504 u104 104) u110 110),Z7614,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3430⟩,⟨⟨(R u76 Z595 76),(R (R Z5110 u84 84) u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u102 Z1757 102),Z5798,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2671,Z7832,Z2671,Z2671⟩,Z3756⟩,⟨⟨(R u65 Z847 65),(R Z5240 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z6966 u40 40) u104 104),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,Z2826,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4486,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5519 u93 93) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2275 76),(R (R (R Z7357 u28 28) u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R Z3123 u122 122)⟩,⟨⟨(R Z462 u12 12),(R Z4989 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 Z1504 62),(R Z5647 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2551 121),(R (R Z7680 u40 40) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3498⟩,⟨⟨Z663,(R Z5133 u84 84),Z663,Z663⟩,⟨Z1794,Z5858,Z1794,Z1794⟩,Z2693,Z3803⟩,⟨⟨Z909,Z5275,Z909,Z909⟩,⟨(R u57 Z2086 57),Z7026,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2875 u127 127),(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4376 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z5426 u93 93),Z973,Z973⟩,⟨Z2177,(R (R Z7164 u40 40) u104 104),Z2177,Z2177⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z314 7),Z4716,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1205,(R Z5568 u93 93),Z1205,Z1205⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z7463 u40 40) u104 104),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3335⟩,⟨⟨(R Z518 u12 12),Z5044,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1692 65),Z5696,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z7744 u28 28),Z2634,Z2634⟩,Z3613⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5184 u84 84),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1843 u40 40),(R (R Z6813 u40 40) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R Z2743 u61 61),Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4422 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,Z5450,Z1053,Z1053⟩,⟨Z2220,Z7246,Z2220,Z2220⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z332 71),Z4932,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5594 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2452 u127 127),(R (R Z7541 u40 40) u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3388⟩,⟨⟨(R u76 Z583 76),(R (R Z5089 u84 84) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u102 Z1739 102),Z5772,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2659,(R (R Z7798 u40 40) u104 104),Z2659,Z2659⟩,Z3661⟩,⟨⟨(R Z780 u12 12),(R Z5223 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u109 (R u102 Z1899 102) 109),(R (R Z6877 u40 40) u104 104),(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,(R u62 Z2790 62),(R Z3923 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4451 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,Z5492,Z1103,Z1103⟩,⟨Z2248,Z7288,Z2248,Z2248⟩,Z3071⟩,⟨⟨(R u1 Z392 1),(R Z4970 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u95 95),(R Z5632 u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u57 Z2512 57),(R (R Z7624 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3446⟩,⟨⟨Z599,(R (R Z5115 u84 84) u96 96),Z599,Z599⟩,⟨Z1767,Z5804,Z1767,Z1767⟩,⟨Z2675,Z7838,Z2675,Z2675⟩,Z3762⟩,⟨⟨(R u65 Z854 65),(R Z5244 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z6976,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z2830 63),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4562,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5526 u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2279,(R (R Z7378 u40 40) u104 104),Z2279,Z2279⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5000,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u62 Z1516 62),Z5665,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2584,(R (R (R Z7692 u28 28) u40 40) u104 104),Z2584,Z2584⟩,Z3510⟩,⟨⟨Z676,(R Z5151 u84 84),Z676,Z676⟩,⟨Z1814,Z5866,Z1814,Z1814⟩,Z2698,Z3826⟩,⟨⟨Z919,Z5281,Z919,Z919⟩,⟨(R u121 Z2119 121),(R (R Z7048 u40 40) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2879,(R Z4320 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4343,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z938,Z5301,Z938,Z938⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z7077 u40 40) u104 104),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z2909⟩,⟨⟨Z268,Z4600,Z268,Z268⟩,⟨(R u71 Z1165 71),(R Z5542 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2285,(R (R Z7389 u40 40) u104 104),Z2285,Z2285⟩,(R u126 Z3301 126)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5017,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5670,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2599,(R (R Z7707 u40 40) u104 104),Z2599,Z2599⟩,Z3527⟩,⟨⟨Z689,(R Z5159 u84 84),Z689,Z689⟩,⟨Z1820,Z6705,Z1820,Z1820⟩,Z2709,Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4396 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R Z5433 u96 96),Z982,Z982⟩,⟨(R (R Z2188 u110 110) u122 122),Z7186,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z320 71),(R Z4911 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5574 u93 93),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2406,(R (R Z7481 u40 40) u104 104),Z2406,Z2406⟩,Z3355⟩,⟨⟨Z535,(R (R Z5060 u84 84) u96 96),Z535,Z535⟩,⟨(R u65 Z1701 65),Z5705,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,(R Z7752 u28 28),Z2643,Z2643⟩,Z3619⟩,⟨⟨(R u71 Z733 71),(R Z5209 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1859,(R Z6841 u28 28),Z1859,Z1859⟩,Z2764,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4431 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u93 93),Z5467,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2236,Z7265,Z2236,Z2236⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z337 7),Z4954,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5611 u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z7583 u40 40) u104 104),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3417⟩,⟨⟨(R u76 Z588 76),(R Z5099 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u102 Z1749 102),Z5779,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2664,(R (R Z7818 u40 40) u104 104),Z2664,Z2664⟩,Z3708⟩,⟨⟨(R u76 Z797 76),(R Z5230 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u109 Z1908 109),Z6916,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u126 Z2809 126),Z4100⟩⟩,⟨⟨⟨Z160,(R Z4458 u96 96),Z160,Z160⟩,⟨Z1121,(R (R Z5511 u93 93) u96 96),Z1121,Z1121⟩,⟨Z2259,Z7304,Z2259,Z2259⟩,Z3104⟩,⟨⟨(R u65 Z424 65),(R Z4981 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5638 u96 96),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u121 Z2538 121),(R Z7633 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3456⟩,⟨⟨(R u109 Z632 109),(R (R Z5122 u84 84) u96 96),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1779,Z5838,Z1779,Z1779⟩,⟨Z2680,(R (R Z7847 u40 40) u104 104),Z2680,Z2680⟩,Z3780⟩,⟨⟨Z887,Z5254,Z887,Z887⟩,⟨(R u7 Z1997 7),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2855,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4359,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,Z5310,Z958,Z958⟩,⟨Z2151,(R Z7118 u28 28),Z2151,Z2151⟩,Z2922⟩,⟨⟨(R u102 Z289 102),Z4614,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1177 u95 95),(R Z5549 u93 93),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2289,Z7396,Z2289,Z2289⟩,Z3317⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5025,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u31 Z1614 31),Z5677,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2610 u122 122),(R (R Z7718 u40 40) u104 104),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3533⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5173 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1827,(R (R Z6759 u40 40) u104 104),Z1827,Z1827⟩,(R Z2717 u84 84),Z3859⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4403 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z994 u28 28),(R Z5438 u96 96),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2198,Z7200,Z2198,Z2198⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z325 71),(R Z4918 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5582 u93 93),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u63 Z2420 63),(R Z7512 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3375⟩,⟨⟨(R u76 Z575 76),(R Z5066 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1712,Z5757,Z1712,Z1712⟩,⟨Z2649,(R (R (R Z7760 u28 28) u40 40) u104 104),Z2649,Z2649⟩,Z3641⟩,⟨⟨(R u71 Z746 71),Z5215,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1866 u104 104),(R (R Z6858 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2770 u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4436 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5471,Z1088,Z1088⟩,⟨Z2240,Z7277,Z2240,Z2240⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z361 71),Z4960,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5615 u96 96),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2490,Z7605,Z2490,Z2490⟩,Z3425⟩,⟨⟨(R u76 Z592 76),(R (R Z5105 u84 84) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1754,Z5784,Z1754,Z1754⟩,⟨Z2668,(R (R Z7826 u40 40) u104 104),Z2668,Z2668⟩,Z3716⟩,⟨⟨(R u65 Z840 65),(R Z5235 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1960 102),(R Z6936 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u126 Z2816 126),(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4463 u96 96),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1128 u94 94),(R (R Z5516 u93 93) u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2272 76),(R Z7343 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R Z3119 u122 122)⟩,⟨⟨Z436,(R Z4986 u96 96),Z436,Z436⟩,⟨(R u31 Z1449 31),(R Z5643 u96 96),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u121 Z2547 121),(R (R Z7668 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3471⟩,⟨⟨Z653,(R Z5129 u84 84),Z653,Z653⟩,⟨Z1790,Z5854,Z1790,Z1790⟩,Z2684,Z3787⟩,⟨⟨(R u90 Z899 90),Z5271,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2022 71),(R (R Z7017 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2864,(R Z4203 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4371 u93 93) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R Z5422 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2160,(R (R Z7153 u40 40) u104 104),Z2160,Z2160⟩,(R Z2929 u104 104)⟩,⟨⟨(R u102 Z293 102),Z4688,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1197,(R Z5557 u93 93),Z1197,Z1197⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R Z7448 u28 28) u40 40) u104 104),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3323⟩,⟨⟨Z493,Z5037,Z493,Z493⟩,⟨(R u1 Z1666 1),Z5691,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z7728,Z2619,Z2619⟩,Z3550⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5179 u84 84),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1834,(R Z6796 u28 28),Z1834,Z1834⟩,Z2735,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4412 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z5444,Z1032,Z1032⟩,⟨Z2213,Z7236,Z2213,Z2213⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z329 71),(R Z4924 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5591 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2434,(R Z7527 u28 28),Z2434,Z2434⟩,Z3384⟩,⟨⟨(R u76 Z579 76),(R Z5070 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1733 u38 38),Z5769,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2656,(R Z7764 u28 28),Z2656,Z2656⟩,Z3647⟩,⟨⟨Z773,Z5219,Z773,Z773⟩,⟨Z1871,(R (R Z6874 u40 40) u104 104),Z1871,Z1871⟩,(R u62 Z2781 62),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4447 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1100,Z5488,Z1100,Z1100⟩,⟨Z2244,(R (R Z7285 u40 40) u104 104),Z2244,Z2244⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4966 u93 93) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R Z5621 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2506 u104 104) u110 110),Z7616,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3441⟩,⟨⟨(R u76 Z596 76),(R (R Z5111 u84 84) u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1758,Z5799,Z1758,Z1758⟩,⟨Z2672,(R (R Z7833 u40 40) u104 104),Z2672,Z2672⟩,Z3758⟩,⟨⟨(R u65 Z849 65),(R Z5241 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6968,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,(R u63 Z2827 63),(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4498,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5522 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2276,(R Z7360 u28 28),Z2276,Z2276⟩,(R u62 Z3191 62)⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4992,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u62 Z1509 62),(R Z5648 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2560,(R (R Z7681 u40 40) u104 104),Z2560,Z2560⟩,Z3501⟩,⟨⟨Z664,(R Z5135 u84 84),Z664,Z664⟩,⟨Z1799,Z5860,Z1799,Z1799⟩,Z2694,Z3805⟩,⟨⟨(R u90 Z910 90),Z5278,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2112 121),(R (R Z7028 u40 40) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2876 u127 127),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4387 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,(R Z5427 u93 93),Z974,Z974⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z7165 u40 40) u104 104),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z316 7),(R Z4904 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1206,(R Z5569 u93 93),Z1206,Z1206⟩,⟨(R u62 Z2360 62),(R (R Z7469 u40 40) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3337⟩,⟨⟨(R u76 Z522 76),Z5048,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1694 65),Z5698,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z7746 u28 28),Z2635,Z2635⟩,Z3615⟩,⟨⟨(R u7 Z720 7),(R Z5185 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1846,Z6814,Z1846,Z1846⟩,(R Z2744 u61 61),Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4423 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1056,Z5451,Z1056,Z1056⟩,⟨Z2222,(R Z7250 u28 28),Z2222,Z2222⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z333 71),Z4934,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1316 90),(R Z5595 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2454,(R (R Z7547 u40 40) u104 104),Z2454,Z2454⟩,Z3390⟩,⟨⟨(R u76 Z584 76),(R Z5092 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1741,Z5774,Z1741,Z1741⟩,⟨Z2660,(R (R Z7808 u40 40) u104 104),Z2660,Z2660⟩,Z3663⟩,⟨⟨(R Z783 u12 12),(R Z5225 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u102 Z1900 102),Z6880,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u126 Z2800 126),Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4454 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z5495,Z1105,Z1105⟩,⟨Z2250,Z7289,Z2250,Z2250⟩,(R Z3092 u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4972 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u95 95),(R Z5633 u96 96),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u57 Z2516 57),(R (R Z7625 u40 40) u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3447⟩,⟨⟨Z620,(R (R Z5117 u84 84) u96 96),Z620,Z620⟩,⟨Z1768,Z5808,Z1768,Z1768⟩,⟨Z2676,(R (R Z7843 u40 40) u104 104),Z2676,Z2676⟩,Z3763⟩,⟨⟨(R u65 Z856 65),(R Z5245 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z6978,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z2833 63),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4568,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5527 u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u76 Z2281 76),Z7380,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z470 76),Z5012,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1520 62),Z5666,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2585,(R Z7693 u28 28),Z2585,Z2585⟩,Z3512⟩,⟨⟨Z677,(R Z5152 u84 84),Z677,Z677⟩,⟨Z1815,Z5869,Z1815,Z1815⟩,Z2700,Z3827⟩,⟨⟨Z922,Z5283,Z922,Z922⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7058 u28 28),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z2885,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4344,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,Z5303,Z940,Z940⟩,⟨Z2136,(R (R Z7090 u40 40) u104 104),Z2136,Z2136⟩,Z2911⟩,⟨⟨(R Z269 u38 38),Z4602,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1167 71),(R Z5544 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2286 76),(R (R Z7390 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z479 76),Z5018,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5673,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2602,Z7708,Z2602,Z2602⟩,Z3528⟩,⟨⟨(R Z699 u94 94),(R Z5160 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1821,Z6719,Z1821,Z1821⟩,(R Z2714 u84 84),Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4399 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R Z5434 u96 96),Z986,Z986⟩,⟨Z2189,(R Z7192 u28 28),Z2189,Z2189⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z321 71),(R Z4912 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),(R Z5575 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u63 Z2407 63),(R (R Z7482 u40 40) u104 104),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3357⟩,⟨⟨Z545,(R Z5061 u84 84),Z545,Z545⟩,⟨(R u65 Z1703 65),Z5754,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R (R (R Z7754 u28 28) u40 40) u104 104),Z2646,Z2646⟩,Z3620⟩,⟨⟨(R u71 Z736 71),Z5210,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1860,(R (R (R Z6843 u28 28) u40 40) u104 104),Z1860,Z1860⟩,(R Z2766 u125 125),Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4432 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u93 93),Z5468,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2237,(R (R Z7267 u40 40) u104 104),Z2237,Z2237⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z339 7),Z4956,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5612 u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R (R Z7592 u28 28) u40 40) u104 104),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3420⟩,⟨⟨(R u76 Z589 76),(R Z5100 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u102 Z1750 102),Z5780,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2665,(R (R Z7823 u40 40) u104 104),Z2665,Z2665⟩,Z3710⟩,⟨⟨(R Z808 u96 96),(R Z5231 u93 93),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u109 Z1914 109),(R Z6922 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u126 (R u102 Z2812 102) 126),Z4108⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4459 u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1124 u94 94),(R (R Z5512 u93 93) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2269,Z7329,Z2269,Z2269⟩,Z3114⟩,⟨⟨(R u65 Z427 65),(R Z4982 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1424 90),(R Z5639 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2541 121),(R (R (R Z7647 u28 28) u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3458⟩,⟨⟨(R u109 Z638 109),(R (R Z5124 u84 84) u96 96),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1787,Z5840,Z1787,Z1787⟩,⟨Z2681,(R (R Z7848 u40 40) u104 104),Z2681,Z2681⟩,Z3782⟩,⟨⟨(R Z888 u26 26),Z5256,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u71 Z2016 71),(R Z6999 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2857,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4362,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R (R Z5418 u93 93) u96 96),Z961,Z961⟩,⟨Z2154,(R (R Z7123 u40 40) u104 104),Z2154,Z2154⟩,(R Z2925 u104 104)⟩,⟨⟨Z290,Z4663,Z290,Z290⟩,⟨Z1182,(R Z5552 u93 93),Z1182,Z1182⟩,⟨(R u109 Z2332 109),(R (R Z7406 u40 40) u104 104),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3319⟩,⟨⟨(R u90 Z483 90),Z5026,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5678,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2611 u122 122),(R (R Z7723 u40 40) u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3534⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5174 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1828,Z6773,Z1828,Z1828⟩,(R Z2718 u84 84),Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4407 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z995 u28 28),(R Z5439 u96 96),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2207,Z7208,Z2207,Z2207⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z326 71),(R Z4919 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5584 u93 93),Z1235,Z1235⟩,⟨(R u109 Z2428 109),(R (R Z7517 u40 40) u104 104),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3376⟩,⟨⟨(R u76 Z576 76),(R Z5067 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1714,Z5758,Z1714,Z1714⟩,⟨Z2651,(R (R (R Z7761 u28 28) u40 40) u104 104),Z2651,Z2651⟩,Z3642⟩,⟨⟨(R u71 Z749 71),Z5216,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1867 u104 104),(R (R Z6864 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2772,Z3882⟩⟩,⟨⟨⟨Z88,(R Z4442 u96 96),Z88,Z88⟩,⟨Z1097,Z5474,Z1097,Z1097⟩,⟨Z2241,(R (R Z7278 u40 40) u104 104),Z2241,Z2241⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z362 71),Z4961,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R Z5618 u96 96),Z1341,Z1341⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z7607 u40 40) u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3427⟩,⟨⟨(R u76 Z593 76),(R (R Z5108 u84 84) u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u102 Z1755 102),Z5786,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2669,Z7828,Z2669,Z2669⟩,Z3719⟩,⟨⟨(R u65 Z843 65),(R Z5237 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1969 102),(R (R Z6941 u40 40) u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u126 (R u102 Z2818 102) 126),(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4464 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R (R Z5517 u93 93) u96 96),Z1129,Z1129⟩,⟨Z2273,(R (R Z7348 u40 40) u104 104),Z2273,Z2273⟩,(R Z3120 u122 122)⟩,⟨⟨Z440,(R Z4987 u96 96),Z440,Z440⟩,⟨(R u31 Z1461 31),(R Z5644 u96 96),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u121 Z2548 121),(R (R Z7673 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3472⟩,⟨⟨Z654,(R Z5131 u84 84),Z654,Z654⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,Z2685,Z3789⟩,⟨⟨(R u90 Z907 90),Z5272,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u71 Z2023 71),Z7019,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2872 u127 127),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4372 u93 93) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R Z5424 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2161,(R (R Z7158 u40 40) u104 104),Z2161,Z2161⟩,(R Z2930 u104 104)⟩,⟨⟨Z294,Z4700,Z294,Z294⟩,⟨Z1200,(R Z5566 u93 93),Z1200,Z1200⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z7449 u28 28),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3324⟩,⟨⟨(R Z514 u12 12),Z5039,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1672 1),Z5693,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z7741 u28 28),Z2623,Z2623⟩,Z3572⟩,⟨⟨(R u7 Z714 7),(R Z5180 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1838,(R (R Z6801 u40 40) u104 104),Z1838,Z1838⟩,(R Z2740 u61 61),Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4415 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z5445,Z1044,Z1044⟩,⟨Z2217,(R Z7238 u28 28),Z2217,Z2217⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z330 71),Z4925,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5592 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u109 Z2438 109),(R Z7529 u28 28),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3385⟩,⟨⟨(R u76 Z580 76),(R Z5071 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1734 u38 38),Z5770,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2657,(R Z7765 u28 28),Z2657,Z2657⟩,Z3651⟩,⟨⟨Z774,Z5220,Z774,Z774⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z6875 u40 40) u104 104),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u62 Z2783 62),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4448 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1101,Z5489,Z1101,Z1101⟩,⟨Z2245,(R (R Z7286 u40 40) u104 104),Z2245,Z2245⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z368 71),(R Z4967 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1387,(R Z5622 u96 96),Z1387,Z1387⟩,⟨Z2507,(R (R Z7618 u40 40) u104 104),Z2507,Z2507⟩,Z3443⟩,⟨⟨(R u76 Z597 76),(R (R Z5112 u84 84) u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1762,Z5800,Z1762,Z1762⟩,⟨Z2673,(R (R Z7835 u40 40) u104 104),Z2673,Z2673⟩,Z3759⟩,⟨⟨(R u65 Z851 65),(R Z5242 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6972 u28 28),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z2828,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4506,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5523 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2277 76),Z7371,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u62 Z3192 62)⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4993,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u62 Z1510 62),(R Z5650 u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2581,(R Z7690 u28 28),Z2581,Z2581⟩,Z3505⟩,⟨⟨Z665,(R Z5136 u84 84),Z665,Z665⟩,⟨Z1805,Z5863,Z1805,Z1805⟩,Z2695,Z3806⟩,⟨⟨(R Z913 u84 84),Z5279,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z7029 u40 40) u104 104),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R Z2877 u127 127),(R Z4318 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4393 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R Z5428 u93 93),Z976,Z976⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7166 u40 40) u104 104),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z317 7),(R Z4906 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1212,(R Z5570 u93 93),Z1212,Z1212⟩,⟨(R u62 Z2364 62),Z7472,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3351⟩,⟨⟨(R u76 Z523 76),Z5054,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1695 65),Z5699,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2637,(R (R (R Z7749 u28 28) u40 40) u104 104),Z2637,Z2637⟩,Z3616⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5187 u84 84),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1848,(R Z6829 u28 28),Z1848,Z1848⟩,(R Z2745 u61 61),Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4424 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u93 93),Z5452,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2224,(R (R (R Z7252 u28 28) u40 40) u104 104),Z2224,Z2224⟩,(R u57 Z3021 57)⟩,⟨⟨Z334,Z4935,Z334,Z334⟩,⟨(R u90 Z1317 90),(R Z5596 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2461,(R (R Z7557 u40 40) u104 104),Z2461,Z2461⟩,Z3412⟩,⟨⟨(R u76 Z585 76),(R Z5095 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u102 Z1743 102),Z5775,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2661,(R (R Z7809 u40 40) u104 104),Z2661,Z2661⟩,Z3665⟩,⟨⟨(R u76 Z785 76),(R Z5226 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u109 (R u102 Z1902 102) 109),(R Z6891 u28 28),(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩,(R u126 Z2803 126),(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4455 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5496,Z1108,Z1108⟩,⟨Z2253,Z7292,Z2253,Z2253⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4973 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z5634 u96 96),Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z7627,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3452⟩,⟨⟨(R Z625 u45 45),(R (R Z5118 u84 84) u96 96),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1770,Z5811,Z1770,Z1770⟩,⟨Z2677,(R (R Z7844 u40 40) u104 104),Z2677,Z2677⟩,Z3775⟩,⟨⟨Z859,Z5248,Z859,Z859⟩,⟨(R u7 Z1993 7),(R Z6982 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z2836 63),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4576,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5528 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2282,(R (R Z7383 u40 40) u104 104),Z2282,Z2282⟩,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u90 Z472 90),Z5014,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u31 Z1554 31),Z5667,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2586,(R Z7695 u28 28),Z2586,Z2586⟩,Z3519⟩,⟨⟨Z678,(R Z5153 u84 84),Z678,Z678⟩,⟨Z1816,(R Z6493 u28 28),Z1816,Z1816⟩,Z2703,Z3828⟩,⟨⟨Z926,Z5292,Z926,Z926⟩,⟨(R u121 Z2123 121),Z7062,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z2899 u40 40) u64 64),Z4330⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23874 ok23874)
