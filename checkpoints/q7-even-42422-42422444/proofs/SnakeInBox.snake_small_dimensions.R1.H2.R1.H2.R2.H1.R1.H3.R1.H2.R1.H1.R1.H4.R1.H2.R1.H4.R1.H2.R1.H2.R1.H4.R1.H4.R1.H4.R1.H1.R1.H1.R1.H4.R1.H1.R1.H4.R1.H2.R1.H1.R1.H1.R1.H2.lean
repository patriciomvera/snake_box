import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s29202 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116978477548142603) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 1053928081826021404) (lf 2885984291) (lf 2885984291)) (node (lf 16040714443) (lf 9371999958209550696550) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 7453250302382673575962) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 6711509003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703013) (lf 1080958476085919788) (lf 3288703013) (lf 3288703013)) (node (lf 1794139) (lf 134703329083428) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 122058945527902) (lf 3195139) (lf 3195139))) (node (node (lf 702645114753925252) (lf 1144046255204073483) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11437512784544503578646) (lf 1117024657037197364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1013430876934635680) (lf 7969660047360073564168) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293511)) (node (node (lf 1286173) (lf 8855473066865280729112) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1080983764853276756) (lf 14161600707) (lf 14161600707)) (node (lf 1071986469458690218) (lf 7969732107153134878732) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424633))) (node (node (node (lf 1335435) (lf 94564711235595) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 94564711301164) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123159329751184) (lf 134703328854024) (lf 123159329751184) (lf 123159329751184)) (node (lf 1108019663920054450) (lf 1044942876427747360) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302667) (lf 128649974677515) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 100062269456436) (lf 4228259887) (lf 4228259887)) (node (lf 999920078253801626) (lf 134702523875376) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 936857587298205766) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768341) (lf 774702704428941336) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515673) (lf 9150566945342316298294) (lf 1515673) (lf 1515673)) (node (lf 61029942616135) (lf 7305631303900850290696) (lf 61029942616135) (lf 61029942616135)) (lf 3473749)) (node (node (lf 720662262378037388) (lf 9150359765465805717532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7047094343) (lf 1117019159478976596) (lf 7047094343) (lf 7047094343)) (node (lf 69826438324327) (lf 7969669061156398088212) (lf 69826438324327) (lf 69826438324327)) (lf 9328820231))) (node (node (node (lf 10000375941) (lf 9328820276) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 94563637755948) (lf 11879620745) (lf 11879620745)) (node (lf 186922681647124) (lf 1103509461450686476) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023655) (lf 936856485773312038) (lf 2023655) (lf 2023655))) (node (node (lf 5435957257) (lf 1144034161448697946) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 123151745450036) (lf 1450033) (lf 1450033)) (node (lf 140202833862875) (lf 134703329296446) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244321) (lf 8560226107782356140102) (lf 3244321) (lf 3244321))) (node (node (lf 101715631349911) (lf 1143997876691959832) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564735) (lf 9372062982216054931510) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 107764488667144) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795)) (node (node (lf 12819112095) (lf 819740900799725596) (lf 12819112095) (lf 12819112095)) (node (lf 120410416439491) (lf 1144034160576069722) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411994799) (lf 891820488291565588) (lf 131407411994799) (lf 131407411994799)) (lf 1008889888475185176))) (node (node (node (lf 1677795333) (lf 136347495333895) (lf 1677795333) (lf 1677795333)) (node (lf 90068884478223274941366282) (lf 1144008871808499756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777753) (lf 134703328968726) (lf 1777753) (lf 1777753)) (node (lf 1941725) (lf 891813893100847152) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 139646433263623) (lf 1812127763) (lf 1812127763)) (node (lf 1974449) (lf 1053965465221333044) (lf 1974449) (lf 1974449)) (node (lf 1585320401457315872) (lf 1103509466014089296) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260721)) (node (node (lf 7969822190145161576596) (lf 1116976278525345816) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325167) (lf 1053965465221333068) (lf 17114325167) (lf 17114325167)) (node (lf 136355549880550) (lf 7969885227341442498568) (lf 136355549880550) (lf 136355549880550)) (lf 3285391)) (node (node (lf 10805829789) (lf 1080949679992766492) (lf 10805829789) (lf 10805829789)) (node (lf 5436465227) (lf 9371981940512506298464) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792259289136) (lf 891813891356016662) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 85765396856843)))) (node (node (node (node (lf 286739) (lf 94561490010123) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 8634112140179386712092) (lf 11208532131) (lf 11208532131)) (node (lf 8781650092566125297862) (lf 9150666053121420951658) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 972885281987035162) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 136348502523980) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 8855473077860397006892) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558297154224275482) (lf 1103503965503078436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3514795) (lf 972886383511928902) (lf 3514795) (lf 3514795))) (node (node (lf 85772108734596) (lf 702645108243398680) (lf 85772108734596) (lf 85772108734596)) (node (lf 105015777091735) (lf 981884780365316150) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181492323) (lf 828744803935240200) (lf 7181492323) (lf 7181492323)) (lf 3490121)) (node (node (lf 2214830093) (lf 9372026936926361485336) (lf 2214830093) (lf 2214830093)) (node (lf 1614018) (lf 1035951066443415636) (lf 1614018) (lf 1614018)) (node (lf 16175177963) (lf 107764488699916) (lf 16175177963) (lf 16175177963)) (lf 3539321))) (node (node (node (lf 1597603) (lf 1053936877918584843) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1116987273641361452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131956429430928) (lf 1103500665089097736) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147495) (lf 7969930276531855818784) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 139646433132551) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 1116992771199516724) (lf 7449468967) (lf 7449468967)) (node (lf 14832853149) (lf 1103500667773452336) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 936859786321461322) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 8855211858086892765208) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819259563) (lf 9150593966940080570422) (lf 12819259563) (lf 12819259563)) (node (lf 108203214782563847118798886) (lf 882795696045195272) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835)) (node (node (lf 990879889489035404) (lf 85767544537116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7047012361) (lf 1144042956669141076) (lf 7047012361) (lf 7047012361)) (node (lf 110621361578709332567638062) (lf 7674566191972782178324) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 702645113813434392))) (node (node (node (lf 13221666949) (lf 123154362794036) (lf 13221666949) (lf 13221666949)) (node (lf 15637717129) (lf 1035922479140929580) (lf 15637717129) (lf 15637717129)) (node (lf 14967054535) (lf 1103478675661520916) (lf 14967054535) (lf 14967054535)) (node (lf 1693419988264484952) (lf 7674737338654227218470) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10805715085) (lf 1053965465221333003) (lf 10805715085) (lf 10805715085)) (node (lf 1369155862660497424) (lf 131948912214068) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 15101321375) (lf 134703731998794) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 8781650092559614853200) (lf 3211559) (lf 3211559))) (node (node (lf 119309428007063) (lf 981868287690899480) (lf 119309428007063) (lf 119309428007063)) (node (lf 11732696719070564040734) (lf 126450682986572) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7047274597) (lf 972878683709308936) (lf 7047274597) (lf 7047274597)) (lf 3457381)) (node (node (lf 14966579355) (lf 85767544733724) (lf 14966579355) (lf 14966579355)) (node (lf 981897982089117834) (lf 9150639022727563657306) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773452463) (lf 999906879348654100) (lf 140203773452463) (lf 140203773452463)) (lf 83569594793995))) (node (node (node (lf 684626317392527492) (lf 139646432870411) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204227498147) (lf 8634058105779951190060) (lf 129204227498147) (lf 129204227498147)) (node (lf 8120901717) (lf 134703329001498) (lf 8120901717) (lf 8120901717)) (node (lf 1720444884563640414) (lf 936856486444400688) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013723795) (lf 1080990361923141643) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 126450683117620) (lf 3691421747) (lf 3691421747)) (node (lf 123710025212065) (lf 1103512766159634536) (lf 123710025212065) (lf 123710025212065)) (lf 3473717)) (node (node (lf 1269787) (lf 9150566928849641881624) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 128649974808652) (lf 12819243169) (lf 12819243169)) (node (lf 58830516477995) (lf 7674755336560062316552) (lf 58830516477995) (lf 58830516477995)) (lf 3441009)) (node (node (lf 15100813471) (lf 8486484144393913319452) (lf 15100813471) (lf 15100813471)) (node (lf 5302214727) (lf 9372063005305799114848) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074417) (lf 936856484699570198) (lf 132507192074417) (lf 132507192074417)) (lf 85767544340487)))) (node (node (node (node (lf 1138821) (lf 94563637493767) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 9150666010240467468316) (lf 1351717) (lf 1351717)) (node (lf 7583965261) (lf 1103463281693196296) (lf 7583965261) (lf 7583965261)) (node (lf 2007251) (lf 882802294725672992) (lf 2007251) (lf 2007251))) (node (node (lf 774704907278172292) (lf 119852807913483) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 9150638997438796218412) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610379350219) (lf 134702523793446) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 999913478834339920) (lf 3211529) (lf 3211529))) (node (node (lf 10256524826167014998022) (lf 702645111464624152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925158) (lf 981884780365381686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007331) (lf 7969669054559328321544) (lf 15504007331) (lf 15504007331)) (lf 3375437)) (node (node (lf 88521223397517) (lf 774704902915325980) (lf 88521223397517) (lf 88521223397517)) (node (lf 13222035588) (lf 1144037459110920276) (lf 13222035588) (lf 13222035588)) (node (lf 1957999) (lf 972885281047511052) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 8043600165833586163756) (lf 15637733541) (lf 15637733541)) (node (lf 1794259) (lf 1103469879031496716) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 972885282658123812) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 119853479051271) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 123151745384500) (lf 12819243183) (lf 12819243183)) (node (lf 69825498701915) (lf 16443277496) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522841) (lf 999913479639646288) (lf 3522841) (lf 3522841))) (node (node (lf 48929945329673) (lf 83568521281560) (lf 48929945329673) (lf 48929945329673)) (node (lf 12752142506) (lf 1080963973644058678) (lf 12752142506) (lf 12752142506)) (node (lf 135805324288199) (lf 7453232278088559411208) (lf 135805324288199) (lf 135805324288199)) (lf 3277151)) (node (node (lf 6375612447) (lf 1035913683047710748) (lf 6375612447) (lf 6375612447)) (node (lf 7047159817) (lf 1008926170010091610) (lf 7047159817) (lf 7047159817)) (node (lf 132507192090799) (lf 7674593213570546450452) (lf 132507192090799) (lf 132507192090799)) (lf 83571943833624))) (node (node (node (lf 188423) (lf 6711312395) (lf 188423) (lf 188423)) (node (lf 15637880969) (lf 1144008871808434220) (lf 15637880969) (lf 15637880969)) (node (lf 14564253847) (lf 1103496267847827476) (lf 14564253847) (lf 14564253847)) (node (lf 136904835801273) (lf 7305703380186586021930) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456905) (lf 126452897726564) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 119853479051316) (lf 16174686383) (lf 16174686383)) (node (lf 17114587355) (lf 134705745264744) (lf 17114587355) (lf 17114587355)) (lf 3162411)) (node (node (lf 119307280490633) (lf 1080947480969445400) (lf 119307280490633) (lf 119307280490633)) (node (lf 2089151) (lf 139646433132620) (lf 2089151) (lf 2089151)) (node (lf 66528037642341) (lf 891820487486259208) (lf 66528037642341) (lf 66528037642341)) (lf 3424615)) (node (node (lf 1318945) (lf 1080949679992700956) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 9372063002007264231514) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762365821102) (lf 7674755343157132083220) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 1116976278524854279))) (node (node (node (lf 352267) (lf 100062269456395) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 1008900881242652716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510288921) (lf 1103478676466827296) (lf 6510288921) (lf 6510288921)) (node (lf 14093884494345342271550) (lf 7674737344151785357360) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1220629) (lf 1144040757645852683) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 139646433263668) (lf 1466531) (lf 1466531)) (node (lf 123709890961617) (lf 7453115184498247565320) (lf 123709890961617) (lf 123709890961617)) (lf 3424567)) (node (node (lf 120407194837147) (lf 8634085116382599184408) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752191648) (lf 1117019159478976588) (lf 12752191648) (lf 12752191648)) (node (lf 1630361895557480490) (lf 8560262102494514708488) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359091)) (node (node (lf 10805813393) (lf 9371927859933582409756) (lf 10805813393) (lf 10805813393)) (node (lf 7449731143) (lf 1144040757645852772) (lf 7449731143) (lf 7449731143)) (node (lf 132507057660081) (lf 7674737329858134196246) (lf 132507057660081) (lf 132507057660081)) (lf 981870486713761803)))) (node (node (node (node (lf 1204359) (lf 981879285827190828) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 94563100688428) (lf 11611185315) (lf 11611185315)) (node (lf 7583965201) (lf 1103473177297993736) (lf 7583965201) (lf 7583965201)) (node (lf 2023603) (lf 891820489096871968) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 123154631229524) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 9372062976718496792620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610245001371) (lf 1103512761730449446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 7674737351848366751806) (lf 3162383) (lf 3162383))) (node (node (lf 10671562903) (lf 9150287705672744402968) (lf 10671562903) (lf 10671562903)) (node (lf 1515703) (lf 1080963973643927606) (lf 1515703) (lf 1515703)) (node (lf 1603338648727339044) (lf 882790198486974472) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490125)) (node (node (lf 88521223348365) (lf 774704904525938716) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503777987) (lf 136347495727188) (lf 15503777987) (lf 15503777987)) (node (lf 62129856929839) (lf 5903633724897170210836) (lf 62129856929839) (lf 62129856929839)) (lf 3473791))) (node (node (node (lf 9463472261) (lf 9328754740) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 8633895976193365557292) (lf 12416508041) (lf 12416508041)) (node (lf 14698569875) (lf 1103478675124649996) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 7969930278730879074340) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 1053962166686400523) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 131948912148532) (lf 16040452267) (lf 16040452267)) (node (lf 12913153249393756454942) (lf 134704671424600) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 1044953873959944280) (lf 3440925) (lf 3440925))) (node (node (lf 88520954929301) (lf 1035911484024455192) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465551409306) (lf 9371981917422762115126) (lf 104465551409306) (lf 104465551409306)) (node (lf 9076870068535266394278) (lf 7305676339897124077576) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408225)) (node (node (lf 6375596055) (lf 1144000075715215388) (lf 6375596055) (lf 6375596055)) (node (lf 58829979623499) (lf 1035947767908565082) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735759) (lf 936849887495585812) (lf 140203907735759) (lf 140203907735759)) (lf 83568521052171))) (node (node (node (lf 1237127) (lf 128651921014836) (lf 1237127) (lf 1237127)) (node (lf 1044936280432230536) (lf 1035922479140995116) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1108007568621060246) (lf 1103472078725873686) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 9187586568371679461560) (lf 972885283060777002) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14027202705) (lf 131948912345099) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 1117012562409111604) (lf 16174686381) (lf 16174686381)) (node (lf 9371954918371161129118) (lf 1103509465343000646) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309867)) (node (node (lf 119309428072601) (lf 83569595285528) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114325151) (lf 1053962166686400588) (lf 17114325151) (lf 17114325151)) (node (lf 136905372803303) (lf 999906878543347720) (lf 136905372803303) (lf 136905372803303)) (lf 3441003)) (node (node (lf 10625473221738958618640) (lf 1008892084881096732) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1495239061920104460) (lf 1117015860944076896) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913489) (lf 7674566193072293806102) (lf 62129856913489) (lf 62129856913489)) (lf 1143997877296545816))) (node (node (node (lf 1400971) (lf 1144014369366392843) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 9150593961442522431532) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101272217) (lf 1103473179177041956) (lf 15101272217) (lf 15101272217)) (node (lf 140204243271902) (lf 108864805994566) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 46732801187861) (lf 1117021359777448042) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1144040757645852724) (lf 1499191) (lf 1499191)) (node (lf 1013431976714764496) (lf 828743704423596040) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3350935)) (node (node (lf 10671579283) (lf 1035911484024848408) (lf 10671579283) (lf 10671579283)) (node (lf 5033746499) (lf 1144050653250650188) (lf 5033746499) (lf 5033746499)) (node (lf 130307900137643) (lf 7305586270103599759372) (lf 130307900137643) (lf 130307900137643)) (lf 3539315)) (node (node (lf 15100813465) (lf 8855446047466539712540) (lf 15100813465) (lf 15100813465)) (node (lf 14966989007) (lf 1117024657037197412) (lf 14966989007) (lf 14966989007)) (node (lf 1085498367919390896) (lf 7674755344256643710998) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 85768618082311))))) (node (node (node (node (node (lf 286725) (lf 1116978478823964700) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 1080949679992897564) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 9150666050922397696102) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 7674611231267590848538) (lf 974899) (lf 974899))) (node (node (lf 95117487743109) (lf 126450682920971) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 1116987273641754668) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232909905995) (lf 1103490771363348516) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 127556503666792) (lf 3252619) (lf 3252619))) (node (node (lf 85772108734610) (lf 1144050653250650123) (lf 85772108734610) (lf 85772108734610)) (node (lf 11437512780695877238806) (lf 1144046255204073524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 8559955857719852957704) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 18143888236565) (lf 9150620972045170425880) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1117012562409111636) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458493610) (lf 7305658327697637818380) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3449251))) (node (node (node (lf 1597579) (lf 94567328940076) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1035922479140732972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131955422773392) (lf 1103490769484300296) (lf 131955422773392) (lf 131955422773392)) (node (lf 2040053) (lf 1071964474192019488) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 136348502523988) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 1035927976698888244) (lf 7449485359) (lf 7449485359)) (node (lf 990912328639266970) (lf 134703329181744) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 972886384317235270) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 8043555118842196099096) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039993) (lf 9371927874227233570870) (lf 2039993) (lf 2039993)) (node (lf 57731273252903) (lf 7674566185375712411656) (lf 57731273252903) (lf 57731273252903)) (lf 3490133)) (node (node (lf 990879889489084564) (lf 9371720694350722990108) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436399625) (lf 1144040757645852756) (lf 5436399625) (lf 5436399625)) (node (lf 61030076833871) (lf 8559964871516177481748) (lf 61030076833871) (lf 61030076833871)) (lf 9328951303))) (node (node (node (lf 11074117765) (lf 119855827861556) (lf 11074117765) (lf 11074117765)) (node (lf 15637815461) (lf 981879282807177260) (lf 15637815461) (lf 15637815461)) (node (lf 186922882998292) (lf 1103512759985618956) (lf 186922882998292) (lf 186922882998292)) (node (lf 16577781943) (lf 972885282792341542) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 123152013983755) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 6711574580) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123710025195679) (lf 1103500668712976446) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 8560262136579375169606) (lf 3277089) (lf 3277089))) (node (node (lf 119307817394327) (lf 819738700165857304) (lf 119307817394327) (lf 119307817394327)) (node (lf 69823216672815) (lf 119852807913548) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 891813890416492552) (lf 1908841) (lf 1908841)) (lf 3375461)) (node (node (lf 14966595743) (lf 8486322014807327686684) (lf 14966595743) (lf 14966595743)) (node (lf 129206509461699) (lf 8855473103149164445786) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773485263) (lf 909834886801080340) (lf 140203773485263) (lf 140203773485263)) (lf 1008889885857349643))) (node (node (node (lf 9739988966106397196292) (lf 136348502523956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736874783047434250) (lf 8265123224305089069100) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510288981) (lf 1103490770423824406) (lf 6510288981) (lf 6510288981)) (node (lf 16376496348) (lf 936849889374634032) (lf 16376496348) (lf 16376496348))) (node (node (lf 10134659219) (lf 139646433263627) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1080987063388209204) (lf 16174686353) (lf 16174686353)) (node (lf 1585320401457250336) (lf 1103509466550960216) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309873)) (node (node (lf 7969822186296669536392) (lf 1143997876692221976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325151) (lf 1117015860944044108) (lf 17114325151) (lf 17114325151)) (node (lf 1925227) (lf 8191246156226359771144) (lf 1925227) (lf 1925227)) (lf 3342703)) (node (node (lf 123705863954589) (lf 1116978477548601372) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436465223) (lf 9150639026026098540640) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107217) (lf 936849887629803542) (lf 132507192107217) (lf 132507192107217)) (lf 85771235524636)))) (node (node (node (node (lf 548899) (lf 94567328546860) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 9150620974244193681436) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 9372063010803357253738) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 7674737332057157451802) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 702640716170477700) (lf 136347495530507) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130303739125901) (lf 9150620983040286703660) (lf 130303739125901) (lf 130303739125901)) (node (lf 1558297154224209946) (lf 1103509463061299236) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 999907981276201030) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 702645109854011416) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 1008906378532192310) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181459491) (lf 882787999463686152) (lf 7181459491) (lf 7181459491)) (lf 3195211)) (node (node (lf 1946329101) (lf 9372062965723380514840) (lf 1946329101) (lf 1946329101)) (node (lf 13222035588) (lf 1053965465221333076) (lf 13222035588) (lf 13222035588)) (node (lf 15906726061) (lf 891813890684928012) (lf 15906726061) (lf 15906726061)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 1080958476085461003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 1144008871808237612) (lf 11879637157) (lf 11879637157)) (node (lf 1728595) (lf 1103503963624030216) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 8560262115688654241824) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 139646433132555) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 1144014369366392884) (lf 7449600047) (lf 7449600047)) (node (lf 15101304989) (lf 1103509463866605616) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 972888583340490826) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 9150359763266782461976) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819259547) (lf 9371954895824997842998) (lf 12819259547) (lf 12819259547)) (node (lf 128108608643271) (lf 6272640657369000624136) (lf 128108608643271) (lf 128108608643271)) (lf 3440987)) (node (node (lf 2214846491) (lf 981870486713958428) (lf 2214846491) (lf 2214846491)) (node (lf 7047159889) (lf 1117024657037197396) (lf 7047159889) (lf 7047159889)) (node (lf 132507192090855) (lf 7969714097152671875092) (lf 132507192090855) (lf 132507192090855)) (lf 702645106632753163))) (node (node (node (lf 13221798021) (lf 123151745187851) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 1053936877918847020) (lf 12416589961) (lf 12416589961)) (node (lf 16577716441) (lf 134702523645972) (lf 16577716441) (lf 16577716441)) (node (lf 206716307161192) (lf 7969885243834116915238) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879456909) (lf 1117015861950873696) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 136347495596084) (lf 11879702701) (lf 11879702701)) (node (lf 140202833862863) (lf 134704134651984) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 8560289168072744091736) (lf 3227943) (lf 3227943))) (node (node (lf 88520954912905) (lf 1008889885857775640) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564855) (lf 128649974677580) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 1044936277747367944) (lf 66528037642343) (lf 66528037642343)) (lf 3506533)) (node (node (lf 12819095703) (lf 85768618475548) (lf 12819095703) (lf 12819095703)) (node (lf 1053955576127045770) (lf 9371999951612480929882) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9372026984762366017742) (lf 1044942875622440980) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1035911486239457304))) (node (node (node (lf 1138699) (lf 100061195714567) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 8855419034664868462636) (lf 15772000427) (lf 15772000427)) (node (lf 5973385241) (lf 1103492969715548186) (lf 5973385241) (lf 5973385241)) (node (lf 1720444884563640382) (lf 972885283463430192) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013756563) (lf 1117019160485757030) (lf 12013756563) (lf 12013756563)) (node (lf 1499315) (lf 128649974808628) (lf 1499315) (lf 1499315)) (node (lf 123710025179345) (lf 5682227753418909384712) (lf 123710025179345) (lf 123710025179345)) (lf 3506485)) (node (node (lf 10404098780955983101962) (lf 9371927857734559154200) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416589985) (lf 131948912345164) (lf 12416589985) (lf 12416589985)) (node (lf 1630363545429098570) (lf 8191264170624869285896) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457393)) (node (node (lf 88521223381137) (lf 8634058096983858167836) (lf 88521223381137) (lf 88521223381137)) (node (lf 6375989323) (lf 1053968763756265572) (lf 6375989323) (lf 6375989323)) (node (lf 132507191877809) (lf 972885281718599702) (lf 132507191877809) (lf 132507191877809)) (lf 85770967351324)))) (node (node (node (node (lf 1204357) (lf 94567060373548) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 9372026939125384740892) (lf 55528894275619) (lf 55528894275619)) (node (lf 62128917192781) (lf 1103464381204840456) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 107764488863776) (lf 2007219) (lf 2007219))) (node (node (lf 139271) (lf 123151745449991) (lf 139271) (lf 139271)) (node (lf 792728653582860428) (lf 9371999926323713490988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610379350171) (lf 134703329099814) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 1044949475108126800) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 8486204919017992585240) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 1008906378532257846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772442819) (lf 8559964864919107715080) (lf 15772442819) (lf 15772442819)) (lf 3391821)) (node (node (lf 121506840682651) (lf 774704903452196892) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613956) (lf 126450683117652) (lf 1613956) (lf 1613956)) (node (lf 62129856929895) (lf 7674737324360576057356) (lf 62129856929895) (lf 62129856929895)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 1144008872412823596) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 8264961094718503436332) (lf 12416589991) (lf 12416589991)) (node (lf 1728707) (lf 1103472078054785036) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 999906880422395940) (lf 17114800375) (lf 17114800375))) (node (node (lf 7600842271574581133446) (lf 119853479051275) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 6711509044) (lf 16040468655) (lf 16040468655)) (node (lf 69825498701903) (lf 134703463465030) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 1044949475913433168) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233353) (lf 981868287690702872) (lf 48930482233353) (lf 48930482233353)) (node (lf 12752142490) (lf 1116992771199893558) (lf 12752142490) (lf 12752142490)) (node (lf 128108608413863) (lf 8191102041038283653128) (lf 128108608413863) (lf 128108608413863)) (lf 3318163)) (node (node (lf 2080595991) (lf 1053928081825628188) (lf 2080595991) (lf 2080595991)) (node (lf 1477237858288402502) (lf 8855446081551400173658) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 140203907735783) (lf 828759098391920660) (lf 140203907735783) (lf 140203907735783)) (lf 83572212269080))) (node (node (node (lf 319495) (lf 9328951348) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 981879282807242796) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966907031) (lf 1103500665894404116) (lf 14966907031) (lf 14966907031)) (node (lf 1121531563521933528) (lf 107764488945706) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14026940553) (lf 126450683117579) (lf 14026940553) (lf 14026940553)) (node (lf 16174686383) (lf 1035947767908483124) (lf 16174686383) (lf 16174686383)) (node (lf 14967070879) (lf 134706147917934) (lf 14967070879) (lf 14967070879)) (lf 3195179)) (node (node (lf 119309428007061) (lf 1116976278525280280) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292319) (lf 1008926169741606988) (lf 12819292319) (lf 12819292319)) (node (lf 7584161893) (lf 909834885995773960) (lf 7584161893) (lf 7584161893)) (lf 3457383)) (node (node (lf 53328528793625) (lf 1116978477548535836) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535388921869) (lf 1035951066443448416) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762097385646) (lf 7969930269934786052116) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1116976279532273688))) (node (node (node (lf 614411) (lf 1053942375476805643) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 8486511174787770613804) (lf 1417261) (lf 1417261)) (node (lf 66526963769369) (lf 134702523744288) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204310388959) (lf 7969885249331675054128) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 29139004497941) (lf 1080992560946429963) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 1053968763756265524) (lf 1466515) (lf 1466515)) (node (lf 123709890961569) (lf 8190984947447971807240) (lf 123709890961569) (lf 123709890961569)) (lf 3522871)) (node (node (lf 10537361555) (lf 8855446045267516456984) (lf 10537361555) (lf 10537361555)) (node (lf 12752126112) (lf 1117021358502264908) (lf 12752126112) (lf 12752126112)) (node (lf 13355938164155175485482) (lf 6272559594774731063308) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3391859)) (node (node (lf 123705863938193) (lf 1008892085149630492) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449862223) (lf 1080992560946430052) (lf 7449862223) (lf 7449862223)) (node (lf 132506789224625) (lf 7969885235038023893014) (lf 132506789224625) (lf 132506789224625)) (lf 1008892084880637959)))) (node (node (node (node (lf 1335431) (lf 981879282806915083) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 94563637559340) (lf 11611185285) (lf 11611185285)) (node (lf 132506252353743) (lf 1103478674856214536) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 936856485370658848) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 6711574539) (lf 1302673) (lf 1302673)) (node (lf 1062946280693858444) (lf 100060658843700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120410684874907) (lf 1103478677137915946) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 8781587032269226901566) (lf 3244303) (lf 3244303))) (node (node (lf 12282175639) (lf 9371648634557661675544) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 1116992771199762486) (lf 12416639129) (lf 12416639129)) (node (lf 195719848542244) (lf 7305604282303086018568) (lf 195719848542244) (lf 195719848542244)) (lf 3375445)) (node (node (lf 121506840682645) (lf 8486276978811053899804) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503843527) (lf 139646433263700) (lf 15503843527) (lf 15503843527)) (node (lf 69826572574823) (lf 828744804740546580) (lf 69826572574823) (lf 69826572574823)) (lf 3506559))) (node (node (node (lf 10000343173) (lf 5637570567) (lf 10000343173) (lf 10000343173)) (node (lf 15637880999) (lf 8855256905078282829868) (lf 15637880999) (lf 15637880999)) (node (lf 48933972369429) (lf 134703328886796) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783975) (lf 107764488912934) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957261) (lf 1117012562409111563) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 136347495530548) (lf 12819226791) (lf 12819226791)) (node (lf 12913288357932668928030) (lf 134705074077790) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3473693) (lf 1071975471724216408) (lf 3473693) (lf 3473693))) (node (node (lf 101715094462613) (lf 1053925882802372632) (lf 101715094462613) (lf 101715094462613)) (node (lf 434221) (lf 9150639002936354357302) (lf 434221) (lf 434221)) (node (lf 8781695141208057757862) (lf 7453250292487068925960) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440993)) (node (node (lf 6375858207) (lf 819740899189112860) (lf 6375858207) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 1053962166686482522) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735727) (lf 972878684514615316) (lf 140203907735727) (lf 140203907735727)) (lf 83572212531224))) (node (node (node (lf 1368199) (lf 128649974415371) (lf 1368199) (lf 1368199)) (node (lf 1044936280432214152) (lf 1053936877918912556) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1108004269683425430) (lf 1103473178237517846) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1121530463204868280) (lf 7674737340853250474026) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7674638256168252833928) (lf 131950724382820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 1144034160575987764) (lf 11879686289) (lf 11879686289)) (node (lf 1843297) (lf 1103509465611436106) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 119309428007049) (lf 1035911484024717336) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292335) (lf 1080983764853276748) (lf 12819292335) (lf 12819292335)) (node (lf 16175145191) (lf 1044942874817134600) (lf 16175145191) (lf 16175145191)) (lf 3457387)) (node (node (lf 87046200935750735069642768) (lf 85768618541084) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 182524098199564) (lf 1144037459110953056) (lf 182524098199564) (lf 182524098199564)) (node (lf 62129856716849) (lf 7969714098252183502870) (lf 62129856716849) (lf 62129856716849)) (lf 774704900767711243))) (node (node (node (lf 1663115) (lf 5637767179) (lf 1663115) (lf 1663115)) (node (lf 3020251173) (lf 9371954890327439704108) (lf 3020251173) (lf 3020251173)) (node (lf 16711884953) (lf 1103475378200330276) (lf 16711884953) (lf 16711884953)) (node (lf 140204243271870) (lf 111063829250122) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 46732801122309) (lf 1144042956669141003) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 1080992560946430004) (lf 34638307581975) (lf 34638307581975)) (node (lf 1013431976714764448) (lf 882786899952041992) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3547567)) (node (node (lf 14698143899) (lf 1080947480969642008) (lf 14698143899) (lf 14698143899)) (node (lf 13356277955) (lf 1008926169741606996) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962059) (lf 6272586616372495335436) (lf 131407411962059) (lf 131407411962059)) (lf 3252619)) (node (node (lf 15100813457) (lf 9150593952646429409308) (lf 15100813457) (lf 15100813457)) (node (lf 16040730831) (lf 1144046255204073572) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367650955440) (lf 7969930271034297679894) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 85768618082315))))) (node (node (node (node (node (lf 286731) (lf 94561490010119) (lf 286731) (lf 286731)) (node (lf 3422871587) (lf 1116978477548732444) (lf 3422871587) (lf 3422871587)) (node (lf 16040714439) (lf 9372026979807314968678) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 107764488814618) (lf 811091) (lf 811091))) (node (node (lf 95118293082253) (lf 128649974611979) (lf 95118293082253) (lf 95118293082253)) (node (lf 3020201997) (lf 1144008871808630828) (lf 3020201997) (lf 3020201997)) (node (lf 52232909840411) (lf 1103496268921569316) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 130855038550126) (lf 3318163) (lf 3318163))) (node (node (lf 83572884127876) (lf 1144050654123114616) (lf 83572884127876) (lf 83572884127876)) (node (lf 11437512784544503480342) (lf 1144050653250650164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6913040483) (lf 5903633718300100444168) (lf 6913040483) (lf 6913040483)) (lf 3424585)) (node (node (lf 18143888187405) (lf 9150638986443679940632) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 1144034160575987796) (lf 14161633475) (lf 14161633475)) (node (lf 1062978719843958954) (lf 7453250294686092181516) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3473785))) (node (node (node (lf 1335443) (lf 1035922479140667403) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1053936877918650412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080987069898670224) (lf 1103492968507588616) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 7674737335355692335136) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 136347495596043) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 1053942375476805684) (lf 3154468903) (lf 3154468903)) (node (lf 999919527894007962) (lf 1103490772168654896) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 999907982081507398) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 8264916047727113371672) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622809) (lf 1008906378800791606) (lf 16711622809) (lf 16711622809)) (node (lf 61029808136231) (lf 7969714090555602108424) (lf 61029808136231) (lf 61029808136231)) (lf 3539285)) (node (node (lf 990879889489084556) (lf 819740897712701468) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7047159879) (lf 1080992560946430036) (lf 7047159879) (lf 7047159879)) (node (lf 69826438324303) (lf 828750302298767380) (lf 69826438324303) (lf 69826438324303)) (lf 126452897726475))) (node (node (node (lf 13221601413) (lf 119852807651339) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 1008900880974053420) (lf 12416491657) (lf 12416491657)) (node (lf 14967054547) (lf 1103472078591655956) (lf 14967054547) (lf 14967054547)) (node (lf 2023607) (lf 999906880556613670) (lf 2023607) (lf 2023607))) (node (node (lf 5436219409) (lf 1035951068658057312) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660497452) (lf 126450682986548) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 15101321423) (lf 1103509464806129726) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 8781623065464292442182) (lf 3195173) (lf 3195173))) (node (node (lf 101715094462601) (lf 9150404799263056248856) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216672799) (lf 123151745450060) (lf 69823216672799) (lf 69823216672799)) (node (lf 62129454243941) (lf 909828288926007304) (lf 62129454243941) (lf 62129454243941)) (lf 3391845)) (node (node (lf 10671579287) (lf 9150404801462079504412) (lf 10671579287) (lf 10671579287)) (node (lf 129207314800843) (lf 9150621008329054142554) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485231) (lf 936856484565352468) (lf 140203773485231) (lf 140203773485231)) (lf 83569594793991))) (node (node (node (lf 10268778629) (lf 136347495333899) (lf 10268778629) (lf 10268778629)) (node (lf 11745468587) (lf 981879283478380588) (lf 11745468587) (lf 11745468587)) (node (lf 66526963769429) (lf 1103509462121775126) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 7305766433879904206896) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 1053968763756265483) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 1117015860944044084) (lf 16174686353) (lf 16174686353)) (node (lf 1585320401054597152) (lf 1103512765085892696) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375413)) (node (node (lf 7969822190145161576584) (lf 8265123213309972791320) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819308721) (lf 1144037459110920268) (lf 12819308721) (lf 12819308721)) (node (lf 61030076801099) (lf 8560181037701221892104) (lf 61030076801099) (lf 61030076801099)) (lf 3375473)) (node (node (lf 10805829785) (lf 1144000075715477532) (lf 10805829785) (lf 10805829785)) (node (lf 6376005711) (lf 9150666047623862812768) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 972878684648833046) (lf 132507192107185) (lf 132507192107185)) (lf 85767007469575)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563100622859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 9150638988642703196188) (lf 12013887651) (lf 12013887651)) (node (lf 6510223439) (lf 9372063014101892137072) (lf 6510223439) (lf 6510223439)) (node (lf 2023669) (lf 882796797167452192) (lf 2023669) (lf 2023669))) (node (node (lf 774698310208405636) (lf 136348770959436) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 9371981911925203976236) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558295504352788506) (lf 1103512761596231716) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3383707) (lf 1044943977549987910) (lf 3383707) (lf 3383707))) (node (node (lf 30238650343447) (lf 702645110390882328) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 100062269636662) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772475619) (lf 7305586267904576503816) (lf 15772475619) (lf 15772475619)) (lf 3244363)) (node (node (lf 10477894764999764770828) (lf 774704901304713244) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13222035588) (lf 1080987063388209236) (lf 13222035588) (lf 13222035588)) (node (lf 16175177901) (lf 891820487754694668) (lf 16175177901) (lf 16175177901)) (lf 3219847))) (node (node (node (lf 1089541) (lf 1116987274648551468) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 819749695282135084) (lf 12416508069) (lf 12416508069)) (node (lf 6107603027) (lf 1103509461182251016) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 1044936279626416164) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 139647305891924) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 5637767220) (lf 11879702699) (lf 11879702699)) (node (lf 123160135155868) (lf 1103512762401538096) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326231) (lf 1044946177378549834) (lf 3326231) (lf 3326231))) (node (node (lf 18143619751945) (lf 9371720692151699734552) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819194011) (lf 1035927976699265078) (lf 12819194011) (lf 12819194011)) (node (lf 131407277777095) (lf 882796795556839432) (lf 131407277777095) (lf 131407277777095)) (lf 3473755)) (node (node (lf 2214846487) (lf 1008892084880834588) (lf 2214846487) (lf 2214846487)) (node (lf 5973352457) (lf 1144046255204073556) (lf 5973352457) (lf 5973352457)) (node (lf 140203907735787) (lf 8560009907512451268628) (lf 140203907735787) (lf 140203907735787)) (lf 702645114081869848))) (node (node (node (lf 1105927) (lf 123154631229492) (lf 1105927) (lf 1105927)) (node (lf 15637881009) (lf 1080958476085723180) (lf 15637881009) (lf 15637881009)) (node (lf 14967054487) (lf 134703328952340) (lf 14967054487) (lf 14967054487)) (node (lf 206716307161176) (lf 7969930279830390702118) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14026940557) (lf 1117015860944044043) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 139646433132596) (lf 132503030849709) (lf 132503030849709)) (node (lf 140202833862815) (lf 134704671522904) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 8781695132953935151192) (lf 3260711) (lf 3260711))) (node (node (lf 101715631349909) (lf 83569595219992) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564847) (lf 131948912214092) (lf 1564847) (lf 1564847)) (node (lf 7584161895) (lf 882809989696569352) (lf 7584161895) (lf 7584161895)) (lf 3359079)) (node (node (lf 14966579351) (lf 1035913683047907356) (lf 14966579351) (lf 14966579351)) (node (lf 1053962173398212746) (lf 9150666044325327929434) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9372026984762366017710) (lf 7674737328758622568468) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1035911484024225803))) (node (node (node (lf 106507) (lf 981884780365135883) (lf 106507) (lf 106507)) (node (lf 15772016811) (lf 9150566939844758159404) (lf 15772016811) (lf 15772016811)) (node (lf 66526426865689) (lf 1103472079396962336) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884563509310) (lf 999906881227702320) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161240211) (lf 1117019159478976523) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 131948912345140) (lf 12282388643) (lf 12282388643)) (node (lf 123710025179297) (lf 882782501905465352) (lf 123710025179297) (lf 123710025179297)) (lf 3522869)) (node (node (lf 85232590831888008332066826) (lf 1008889886126374936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104465954111648) (lf 136347495727180) (lf 104465954111648) (lf 104465954111648)) (node (lf 1630363545429098538) (lf 7969930263337716285448) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3482023)) (node (node (lf 10805813401) (lf 8855419025868775440412) (lf 10805813401) (lf 10805813401)) (node (lf 7449731147) (lf 1080990361923141732) (lf 7449731147) (lf 7449731147)) (node (lf 132507057856721) (lf 1044942875756658710) (lf 132507057856721) (lf 132507057856721)) (lf 85767544340491)))) (node (node (node (node (lf 1335429) (lf 94563637493771) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 9372062967922403770396) (lf 55528894341157) (lf 55528894341157)) (node (lf 7584096337) (lf 1103469878763061256) (lf 7584096337) (lf 7584096337)) (node (lf 2023651) (lf 936849888300892192) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 123154362794068) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 9150666019036560490540) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510733439179) (lf 1103500667102363686) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 1044953873154637912) (lf 3293449) (lf 3293449))) (node (node (lf 100615582834835) (lf 8633778871607937433624) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 100062269702198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442787) (lf 6125012661583527231496) (lf 15772442787) (lf 15772442787)) (lf 3440973)) (node (node (lf 86322065875085) (lf 8043555121041219354652) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 128649974808660) (lf 1630279) (lf 1630279)) (node (lf 69826572574827) (lf 8560181039900245147660) (lf 69826572574827) (lf 69826572574827)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 1144008871808172043) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 819749696892747820) (lf 11879637129) (lf 11879637129)) (node (lf 1728659) (lf 1103473177566429196) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 7674737337554715590692) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 119856096378970) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 126450682921012) (lf 11745452199) (lf 11745452199)) (node (lf 69825498701855) (lf 134703731900490) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 1071971073677705296) (lf 3244315) (lf 3244315))) (node (node (lf 10330573015638421454868) (lf 1008889885857579032) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12752076954) (lf 1144014369366769718) (lf 12752076954) (lf 12752076954)) (node (lf 131407143297191) (lf 8781397851398063046664) (lf 131407143297191) (lf 131407143297191)) (lf 3342687)) (node (node (lf 4228112411) (lf 1080949679992504348) (lf 4228112411) (lf 4228112411)) (node (lf 1477237858288402440) (lf 9150593986731289870426) (lf 1477237858288402440) (lf 1477237858288402440)) (node (lf 132507192058063) (lf 882802293920366612) (lf 132507192058063) (lf 132507192058063)) (lf 83571944030232))) (node (node (node (lf 581639) (lf 126450682724363) (lf 581639) (lf 581639)) (node (lf 1044936280432230564) (lf 1008900880974118956) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1108007568621060294) (lf 1103509461987557396) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1121531563521933496) (lf 891813892698193962) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879587985) (lf 128649974808583) (lf 11879587985) (lf 11879587985)) (node (lf 1450157) (lf 1053962166686400564) (lf 1450157) (lf 1450157)) (node (lf 17114587343) (lf 1103496271203270726) (lf 17114587343) (lf 17114587343)) (lf 3244331)) (node (node (lf 101715631349897) (lf 981868287690965016) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325175) (lf 119853479051340) (lf 17114325175) (lf 17114325175)) (node (lf 8121032805) (lf 936856483760046088) (lf 8121032805) (lf 8121032805)) (lf 3359083)) (node (node (lf 53328528777241) (lf 1144000075715411996) (lf 53328528777241) (lf 53328528777241)) (node (lf 182524299550794) (lf 1053965465221365856) (lf 182524299550794) (lf 182524299550794)) (node (lf 9372022478413690945710) (lf 828750302432985110) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1116976278524854283))) (node (node (node (lf 1155211) (lf 1116992771199516683) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 8634085127377715462188) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120901657) (lf 134703329050656) (lf 8120901657) (lf 8120901657)) (node (lf 140204310388927) (lf 7969930285327948841008) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 46731190542357) (lf 1117021359509012586) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557072917) (lf 1080990361923141684) (lf 3557072917) (lf 3557072917)) (node (lf 123709890896033) (lf 5534689829625983565832) (lf 123709890896033) (lf 123709890896033)) (lf 3309887)) (node (node (lf 120407060603027) (lf 9150593950447406153752) (lf 120407060603027) (lf 120407060603027)) (node (lf 12349472928) (lf 1117024657037197388) (lf 12349472928) (lf 12349472928)) (node (lf 131407546245323) (lf 882786900220477452) (lf 131407546245323) (lf 131407546245323)) (lf 3424627)) (node (node (lf 15100813469) (lf 8486511165991677591580) (lf 15100813469) (lf 15100813469)) (node (lf 14027448523) (lf 1117021358502264932) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919587536) (lf 8191246163922941165590) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1008892084880637963)))) (node (node (node (node (lf 1597575) (lf 1008900880973791243) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 981879282806980652) (lf 94569074278532) (lf 94569074278532)) (node (lf 132506252353681) (lf 134702523547656) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 972885282389688352) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 126450682986507) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 100061195714612) (lf 3288719403) (lf 3288719403)) (node (lf 999920078253867210) (lf 1103500667370799146) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 8560262132181328658494) (lf 3260687) (lf 3260687))) (node (node (lf 6715326495144419672198) (lf 774702702281457688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 1144014369366638646) (lf 16711622839) (lf 16711622839)) (node (lf 195720049893412) (lf 828750301493461000) (lf 195720049893412) (lf 195720049893412)) (lf 3391829)) (node (node (lf 121506840682637) (lf 8633850931400998748188) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035941177349128326) (lf 1053968763756265556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574799) (lf 882788000268992532) (lf 69826572574799) (lf 69826572574799)) (lf 83571943604235))) (node (node (node (lf 11074084997) (lf 9060384820) (lf 11074084997) (lf 11074084997)) (node (lf 15637733513) (lf 9150404810258172526636) (lf 15637733513) (lf 15637733513)) (node (lf 186922882998354) (lf 1103490769752735756) (lf 186922882998354) (lf 186922882998354)) (node (lf 2089207) (lf 936849888703545382) (lf 2089207) (lf 2089207))) (node (node (lf 2214731785) (lf 1117012563684425818) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 139646433067060) (lf 16040452263) (lf 16040452263)) (node (lf 15101321435) (lf 134705745166440) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 1044957172494827614) (lf 3178785) (lf 3178785))) (node (node (lf 119307280507029) (lf 1080947480969248792) (lf 119307280507029) (lf 119307280507029)) (node (lf 434205) (lf 9371999931821271629878) (lf 434205) (lf 434205)) (node (lf 9076843046387410583718) (lf 8191120055436793167880) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473761)) (node (node (lf 10805829787) (lf 819740899725983772) (lf 10805829787) (lf 10805829787)) (node (lf 99740291179273090748661770) (lf 1080983764853358682) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485287) (lf 1071957876316946452) (lf 140203773485287) (lf 140203773485287)) (lf 981868290710913048))) (node (node (node (lf 1630343) (lf 128652189450292) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1080958476085788716) (lf 1400875) (lf 1400875)) (node (lf 1108007568620961942) (lf 1103478675795738646) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2007277) (lf 7969885246033140170794) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 136348502524004) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 123152013983796) (lf 16174686381) (lf 16174686381)) (node (lf 53332689952801) (lf 1103512764146368586) (lf 53332689952801) (lf 53332689952801)) (lf 3211569)) (node (node (lf 6789122479188201341064) (lf 1053925882802634776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819292319) (lf 1117012562409111628) (lf 12819292319) (lf 12819292319)) (node (lf 16712016103) (lf 1071964472581406728) (lf 16712016103) (lf 16712016103)) (lf 3506539)) (node (node (lf 10625756950164750401552) (lf 1035913683047972892) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 182524299550732) (lf 8855473106447699329120) (lf 182524299550732) (lf 182524299550732)) (node (lf 1657386792662138960) (lf 8560009908611962896406) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 774704907143184412))) (node (node (node (lf 1155085) (lf 119852807847947) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1035922479141126188) (lf 24741897609229) (lf 24741897609229)) (node (lf 136904298930329) (lf 1103478676735262756) (lf 136904298930329) (lf 136904298930329)) (node (lf 140204243140798) (lf 114362364133456) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 86321931657363) (lf 1117024657037197323) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437260579116744491030) (lf 1117021358502264884) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1013431976714698912) (lf 7305577260705321746440) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211591)) (node (node (lf 14698111123) (lf 1116976278525476888) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 119853479051348) (lf 13624713411) (lf 13624713411)) (node (lf 131407411765419) (lf 882793497290342412) (lf 131407411765419) (lf 131407411765419)) (lf 3375481)) (node (node (lf 8264866511433774596240) (lf 9371954881531346681884) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13893198023) (lf 1144050653250650212) (lf 13893198023) (lf 13893198023)) (node (lf 1085497268139327664) (lf 8781587010278994346006) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1035913683047514123))))) (node (node (node (node (node (lf 548875) (lf 94567060111404) (lf 548875) (lf 548875)) (node (lf 6644097059) (lf 1144000075715608604) (lf 6644097059) (lf 6644097059)) (node (lf 16040845519) (lf 9372063008604333998182) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 891820488694218778) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 131948912148491) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 8634112148975479734316) (lf 97318390292621) (lf 97318390292621)) (node (lf 1558297154224275530) (lf 1103500666968145956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3482023) (lf 936857586492899398) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 6346382606463792283672) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091751) (lf 100061195894838) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181475939) (lf 6272568599774962565128) (lf 7181475939) (lf 7181475939)) (lf 3457353)) (node (node (lf 2214830101) (lf 9150666008041444212760) (lf 2214830101) (lf 2214830101)) (node (lf 15235375299) (lf 123152013983828) (lf 15235375299) (lf 15235375299)) (node (lf 1071985919098699946) (lf 7305703363693911605260) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506553))) (node (node (node (lf 1597587) (lf 1035922481624170540) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 1080958476085526572) (lf 15503646887) (lf 15503646887)) (node (lf 1080987069898670224) (lf 1103496267042521096) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523817079) (lf 7969885240535582031904) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302663) (lf 136348770959444) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 1080963973643681844) (lf 4228243495) (lf 4228243495)) (node (lf 15101305051) (lf 1103496269726875696) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 1044943978355294278) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 774702705502683160) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622809) (lf 8855446061760190873654) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563847118798918) (lf 8560009900915381501960) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359067)) (node (node (lf 990878240020267148) (lf 85767007666204) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973270537) (lf 1117021358502264916) (lf 5973270537) (lf 5973270537)) (node (lf 110620845065368920025317422) (lf 882793497827213332) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 136348502523915))) (node (node (node (lf 11074183301) (lf 119856096297012) (lf 11074183301) (lf 11074183301)) (node (lf 15637880997) (lf 94564711497772) (lf 15637880997) (lf 15637880997)) (node (lf 14564352199) (lf 1103473178103300116) (lf 14564352199) (lf 14564352199)) (node (lf 2039929) (lf 1044942876830400550) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 1035951066443415563) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 128649974677556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 17114603743) (lf 134703463563334) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 8560262142076933308496) (lf 3162407) (lf 3162407))) (node (node (lf 119307280507017) (lf 83568521478168) (lf 119307280507017) (lf 119307280507017)) (node (lf 1432179319744348190) (lf 6711574604) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 66527500755045) (lf 936849886690279432) (lf 66527500755045) (lf 66527500755045)) (lf 3424613)) (node (node (lf 12819095707) (lf 9371765730346996776988) (lf 12819095707) (lf 12819095707)) (node (lf 129207314768067) (lf 9371981937213971415130) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773452495) (lf 972885281584381972) (lf 140203773452495) (lf 140203773452495)) (lf 83571944226840))) (node (node (node (lf 10268844169) (lf 136348770959412) (lf 10268844169) (lf 10268844169)) (node (lf 11611234467) (lf 8486484153190006341676) (lf 11611234467) (lf 11611234467)) (node (lf 53332287332377) (lf 1103475377529241626) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826438225983) (lf 891820490170613808) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 1053968765970890854) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1144037459110920244) (lf 1466419) (lf 1466419)) (node (lf 123710025212113) (lf 1103509466953613406) (lf 123710025212113) (lf 123710025212113)) (lf 3391797)) (node (node (lf 7969822190145161560200) (lf 981868288362102808) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819308705) (lf 126450683117644) (lf 12819308705) (lf 12819308705)) (node (lf 61030076604459) (lf 8781541966586139164680) (lf 61030076604459) (lf 61030076604459)) (lf 3408241)) (node (node (lf 123705863954585) (lf 981870487385358364) (lf 123705863954585) (lf 123705863954585)) (node (lf 7449747535) (lf 9372026976508780085344) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074449) (lf 891820488425783318) (lf 132507192074449) (lf 132507192074449)) (lf 85767007469579)))) (node (node (node (node (lf 1106053) (lf 94567328743468) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 9371999917527620468764) (lf 15235113123) (lf 15235113123)) (node (lf 6510223437) (lf 1103458883646619656) (lf 6510223437) (lf 6510223437)) (node (lf 2007267) (lf 7969741125347505913888) (lf 2007267) (lf 2007267))) (node (node (lf 774704907479523466) (lf 119852807913479) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130304007577741) (lf 8855491092258906521644) (lf 130304007577741) (lf 130304007577741)) (node (lf 12765570287405265141786) (lf 1103478676869480486) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 972891881070067792) (lf 3178761) (lf 3178761))) (node (node (lf 84022336846697872777953286) (lf 8264843990133075312664) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 1116992771199696950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007363) (lf 7674521149379438624776) (lf 15504007363) (lf 15504007363)) (lf 3342667)) (node (node (lf 88521223397525) (lf 6715389547731715719196) (lf 88521223397525) (lf 88521223397525)) (node (lf 13222035588) (lf 1117015860944044116) (lf 13222035588) (lf 13222035588)) (node (lf 131957302050988) (lf 936856484028481548) (lf 131957302050988) (lf 131957302050988)) (lf 3416479))) (node (node (node (lf 872488965) (lf 1116987273641295883) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 819749695819005996) (lf 11208532105) (lf 11208532105)) (node (lf 6107586627) (lf 1103466580496564236) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 936856485639094308) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 1008926169741606923) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 119852807847988) (lf 11879702695) (lf 11879702695)) (node (lf 1826911) (lf 134702926594110) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 972891881875374160) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233365) (lf 83567984410648) (lf 48930482233365) (lf 48930482233365)) (node (lf 12013887643) (lf 1053942375477182518) (lf 12013887643) (lf 12013887643)) (node (lf 131407277777063) (lf 7305658325498614562824) (lf 131407277777063) (lf 131407277777063)) (lf 3490139)) (node (node (lf 4228128799) (lf 85768618278940) (lf 4228128799) (lf 4228128799)) (node (lf 7047094281) (lf 1144050653250650196) (lf 7047094281) (lf 7047094281)) (node (lf 132507192090831) (lf 882796796362145812) (lf 132507192090831) (lf 132507192090831)) (lf 774702701744422923))) (node (node (node (lf 73735) (lf 6711312391) (lf 73735) (lf 73735)) (node (lf 15637815433) (lf 1116987273641558060) (lf 15637815433) (lf 15637815433)) (node (lf 16577667271) (lf 1103490770289606676) (lf 16577667271) (lf 16577667271)) (node (lf 206716307046488) (lf 8781587019075087368230) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10805715081) (lf 1117015862219309152) (lf 10805715081) (lf 10805715081)) (node (lf 1450159) (lf 1008926169741606964) (lf 1450159) (lf 1450159)) (node (lf 14967070927) (lf 134705074176094) (lf 14967070927) (lf 14967070927)) (lf 3309863)) (node (node (lf 101715094446217) (lf 1053925882802569240) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564831) (lf 136347495596108) (lf 1564831) (lf 1564831)) (node (lf 8121032807) (lf 7305766411889671651336) (lf 8121032807) (lf 8121032807)) (lf 3408231)) (node (node (lf 14966841503) (lf 1053928081825824796) (lf 14966841503) (lf 14966841503)) (node (lf 1053962173196812426) (lf 9372026973210245202010) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 7969885233938512265236) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1053925882802143243))) (node (node (node (lf 221195) (lf 1008906381149601846) (lf 221195) (lf 221195)) (node (lf 15771984035) (lf 9371927868729675431980) (lf 15771984035) (lf 15771984035)) (node (lf 8120967257) (lf 1103473178908606496) (lf 8120967257) (lf 8120967257)) (node (lf 1720444884026638398) (lf 1044942877501489200) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7748434236364146507923) (lf 1117019160754192486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 136347495727156) (lf 12282388627) (lf 12282388627)) (node (lf 123710025113761) (lf 7305541231908302716936) (lf 123710025113761) (lf 123710025113761)) (lf 3359031)) (node (node (lf 10671595675) (lf 8486511163792654336024) (lf 10671595675) (lf 10671595675)) (node (lf 12752191664) (lf 139646433263692) (lf 12752191664) (lf 12752191664)) (node (lf 1630363545428901930) (lf 8560226073697495678984) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3506545)) (node (node (lf 123705863938201) (lf 9150566931048665137180) (lf 123705863938201) (lf 123705863938201)) (node (lf 6375989319) (lf 1117019159478976612) (lf 6375989319) (lf 6375989319)) (node (lf 132507057856689) (lf 1071964473520930838) (lf 132507057856689) (lf 132507057856689)) (lf 85771235786780)))) (node (node (node (node (lf 1597573) (lf 981879282806915079) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 819749693805723692) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6510223377) (lf 1103472077786349576) (lf 6510223377) (lf 6510223377)) (node (lf 2023635) (lf 1044936279357980704) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 123151745449995) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907596) (lf 9372026947921477763116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510733373595) (lf 1103509463195516966) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 891820491110137918) (lf 3195149) (lf 3195149))) (node (node (lf 10268893331) (lf 8855139800492854706200) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 1035927976699134006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 195720049893474) (lf 6272586614173472079880) (lf 195720049893474) (lf 195720049893474)) (lf 3457357)) (node (node (lf 121506572230797) (lf 8264916049926136627228) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106338197510) (lf 131948912345172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856929871) (lf 7969930265536739541004) (lf 62129856929871) (lf 62129856929871)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 5100699659) (lf 2483134469) (lf 2483134469)) (node (lf 15637815463) (lf 8486322023603420708908) (lf 15637815463) (lf 15637815463)) (node (lf 14698569923) (lf 1103475376589717516) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 7969885242734605287460) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 1035947767908483083) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 128649974612020) (lf 12819226795) (lf 12819226795)) (node (lf 69825364451407) (lf 134704134553680) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 999917877686157400) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421438472) (lf 83569595023384) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11946770586) (lf 9150620988537844842550) (lf 11946770586) (lf 11946770586)) (node (lf 9076870068535266394310) (lf 882798994580127752) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375457)) (node (node (lf 4228112407) (lf 1116978477548339228) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 9371954915616207143002) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 107764488765460) (lf 132507192058031) (lf 132507192058031)) (lf 83571944095768))) (node (node (node (lf 1122439) (lf 128649974415367) (lf 1122439) (lf 1122439)) (node (lf 1044931881714614408) (lf 94564711563308) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 999917878626533526) (lf 1103469879702585366) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1121531563521802424) (lf 936856486041747498) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14027071633) (lf 128649974808587) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 1080983764853276724) (lf 11879686289) (lf 11879686289)) (node (lf 17114587295) (lf 1103500669249847366) (lf 17114587295) (lf 17114587295)) (lf 3260715)) (node (node (lf 119307817394313) (lf 1008889885857841176) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325167) (lf 1035947767908483148) (lf 17114325167) (lf 17114325167)) (node (lf 8121098345) (lf 972885280779075592) (lf 8121098345) (lf 8121098345)) (lf 3391851)) (node (node (lf 53328528744465) (lf 981870486714220572) (lf 53328528744465) (lf 53328528744465)) (node (lf 1495239061920104460) (lf 1080987063388242016) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1974385) (lf 882793497961431062) (lf 1974385) (lf 1974385)) (lf 1116976279800709144))) (node (node (node (lf 1269899) (lf 1116992772475125814) (lf 1269899) (lf 1269899)) (node (lf 3288703019) (lf 8855446056262632734764) (lf 3288703019) (lf 3288703019)) (node (lf 16711950553) (lf 1103509462792863776) (lf 16711950553) (lf 16711950553)) (node (lf 140203773386943) (lf 936853188446388286) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46732801155093) (lf 1117021358502264843) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 1117019159478976564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622460577) (lf 5903624711100845686792) (lf 123709622460577) (lf 123709622460577)) (lf 3326271)) (node (node (lf 14698127515) (lf 9371954879332323426328) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 1144046255204073548) (lf 1597507) (lf 1597507)) (node (lf 131407546245291) (lf 7453151215494289850380) (lf 131407546245291) (lf 131407546245291)) (lf 3506547)) (node (node (lf 10805780625) (lf 8634085118581622439964) (lf 10805780625) (lf 10805780625)) (node (lf 14027448519) (lf 1144042956669141092) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367919587504) (lf 8560181045397803286550) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1008892087766876188)))) (node (node (node (node (lf 1204363) (lf 94564711235591) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1008900880973856812) (lf 1368103) (lf 1368103)) (node (lf 131956429430990) (lf 1103486371437723656) (lf 131956429430990) (lf 131956429430990)) (node (lf 1728691) (lf 999906880153960480) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 128649974677511) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 1008906378532012084) (lf 3288719399) (lf 3288719399)) (node (lf 999920078253867162) (lf 1103509463463952426) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 909835989533933638) (lf 3293455) (lf 3293455))) (node (node (lf 1253401) (lf 6715389545532692463640) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 981884781036519478) (lf 12416639129) (lf 12416639129)) (node (lf 1892455) (lf 882793497021906952) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 121506572181645) (lf 8855211860285916020764) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973352519) (lf 1080990361923141716) (lf 5973352519) (lf 5973352519)) (node (lf 69826572574767) (lf 7674521155976508391444) (lf 69826572574767) (lf 69826572574767)) (lf 9060319243))) (node (node (node (lf 13221568645) (lf 5637570571) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 9371765739143089799212) (lf 12416589989) (lf 12416589989)) (node (lf 1531272257522515988) (lf 1103500665357533196) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114783927) (lf 891820489499525158) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473609) (lf 1144034161180262490) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 119852807913524) (lf 16040583343) (lf 16040583343)) (node (lf 123710025195727) (lf 134706147819630) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 7969930297422576746566) (lf 3211553) (lf 3211553))) (node (node (lf 88520954929289) (lf 1116976278525083672) (lf 88520954929289) (lf 88520954929289)) (node (lf 368669) (lf 9150666024534118629430) (lf 368669) (lf 368669)) (node (lf 9076870068535266164902) (lf 882802293115060232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145)) (node (node (lf 10805829783) (lf 8264961085922410414108) (lf 10805829783) (lf 10805829783)) (node (lf 99740291233317385788735498) (lf 1117012562409193562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994831) (lf 7674701299961603538964) (lf 131407411994831) (lf 131407411994831)) (lf 981868287690473483))) (node (node (node (lf 1122313) (lf 131948911951883) (lf 1122313) (lf 1122313)) (node (lf 10994466657705893576714) (lf 1116987273641623596) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1108007568218308758) (lf 134702523662358) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2007261) (lf 107764488994864) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 136348770959460) (lf 1812111379) (lf 1812111379)) (node (lf 1450129) (lf 1035951066443415604) (lf 1450129) (lf 1450129)) (node (lf 1585320401457315920) (lf 1103500669920936016) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244337)) (node (node (lf 7969714099905612644488) (lf 1080947480969510936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325175) (lf 123152013983820) (lf 17114325175) (lf 17114325175)) (node (lf 16712081641) (lf 7674737322161552801800) (lf 16712081641) (lf 16712081641)) (lf 3162479)) (node (node (lf 88521357631641) (lf 1053928081825890332) (lf 88521357631641) (lf 88521357631641)) (node (lf 1695823) (lf 9150621011627589025888) (lf 1695823) (lf 1695823)) (node (lf 1657386792662138928) (lf 107764488781846) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 85770967089180))) (node (node (node (lf 42334217805837) (lf 6711508999) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020251149) (lf 1053936877919043628) (lf 3020251149) (lf 3020251149)) (node (lf 136354476007576) (lf 134702523777060) (lf 136354476007576) (lf 136354476007576)) (node (lf 140203706269886) (lf 118760410644568) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 86321931657349) (lf 1117024658312331376) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544503578662) (lf 1144042956669141044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1013431976446263456) (lf 7674512142180183867400) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227975)) (node (node (lf 8043492070650799079562) (lf 1143997876692353048) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 1035947767908483156) (lf 13624729795) (lf 13624729795)) (node (lf 1071986469458690250) (lf 882795696313630732) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3408249)) (node (node (lf 2617548835) (lf 1035913683048103964) (lf 2617548835) (lf 2617548835)) (node (lf 14966972619) (lf 9150639029324633423974) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 8560262110191096102934) (lf 974947) (lf 974947)) (lf 1053928081825431563))))))
set_option maxRecDepth 524288 in
private def p29202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd603b8f068edb01747d64763835a3dd23b0c2a51eed0ef61d68d6480c7013c031416b80de05aa110c05304410986038826082db01bc0b6408180da02021cbc0730779015602a8396844b014c112411180a20442087c051021d0eee03983ba8ebf104c1ea426380e2098a1dfc073077d1d463c187748e8f1e0c3a847058f061c12378c7830de11abe3c186ae8e831e0c3a347138f1e1c4a34cc78b0d311bee3c5875e8ddb1bec37646b18df61ac239fc7410e7d1cbe3a0872e8e471d0439147198e821c62384c7410e111d6e3b6875a8ea71db43a947178eda1c5a383c76d0e0d1d263b687488d031e4c34047558f261d523a6c7930e991be637c87628e6b1be439a47318ec21cc2361c7610d8500363c6800c8d8b1e34362460b8ef2182a3b8c7770c151a063b8860a801b1a040064f61817a013c7b04fc9809e06ac05f812d0062060c7b04f4f80a63d3a7e3c1ab1f8d0ad603c82b49deb035c77a43c980f60f22048c0750121023603a808c879701ec1e543cf80f60f3a114c05b045109c603c82708ca7188c329439d80ba0e7208ec0590239022603a8088811f01d404746558c46195232cc6230cb1195e311865681db01dc076417f80ee05fa7cfc13b1f3d3b4602d8ed09f3701640df814102393d867cd8062827306fc02c81391ec13f1e03780df030605aa7e2c51300551a0e05f86829f8716242fe4fc18192022e03a808a9ee301640df813f02391b4e7b886d29e9300e402b8f489f7f13cc3314fbd81ae109a7ddc4d91f7310c42514fb78b160a5a7dac5ad0cfd1cce06b84228deb1ccc37a470f8df21c3a7d9c07703923eaa7d8c1bf01653ebe01483909dcf00fc773469d85721752111c053044501a602b8068812b1a7404a4fad81b20fdc0594fab81b23ea61fc80b29f4f0b3c0594f4f854a3d3a7d2c6fd0e171e3438543cd80f60f327d1c0d503f90f4603d83d09f43016c15780b2836b06d40378fa080130bec0044fa181c20bec08946d58d261b52350c6a101290d2633383489eeb013c09381108d331a6404a4f5f85c20dca7a8cf5104451dce3c787730c151b3e027803300c51aae027876a8013013c35587330d9e088400480031ebd1aae02786950d563dd235ac6e30d691b6639986d89f3f038c36847038df21c0a7cec2b30be93e6e34d81d884bf01c412f4f878dc61b024aec4b10de50a3603a80cb051a3e1a48ac91501e603dc4ef491592ba03e448a4f45885a11b47a246898d121c8a7ccc42909c13e5e313864a9f2b1e54394c78f0e511e063c187808d3f1a7c04a471d8f1e1c727c9c55b0bf93e460fa83729f1f151c77147918f261e4479d4f8b87f602ca3bdc40709b11b4602c81cb06120472365c78b0da11a9e3bd86ca8d371b04349c77b0d251a0e0298f8a8227014404a869b0d061a9c0894f8d8da63dc41634f8b8062018a34bc78d0d2d3d2e7a582c69f133b543a14f598c163d643a14f87808602227bbc07100a6080c7bb82610d923e163c686d29f0707d41ba4f8180a63dda7bfc0390076069a7bec59515113dee34d80948dff1dec37f4f798d9e1ccc3804f778406088a0a5c03b02953dd60318001021d3dce04082c30d2e3dc63c686dc9edf01ec7b6c3f501651b8e3bd86a68d0b1a143714f6b8b42288a351c78b0d453d960288f649eb7014401980bd024e1dae03180950ed61a3a35bc7610d6d1b1e7ad86c69ed31e2c36346b38f1a1aca7b3c0c303b202543b586bc9ecb03847b1c0950d361a0c35381109ec3038c08e46a98d521d843664f5f821e018c7aec6a31eb71e2c3474f598f261dc27abc0c31e993d5634286ce9ea71e543abc78f0ead3d4636780950d0a1a7a7a7c20304413d361618f4b812a1b6c3b5c78b0d311a1e343876a9e93031c0344f478c4e19ac76bced70c913b6e3138eda9e2b16cc33d46f388de10542ab8f148d171a2c3794f45887e3d0e391864d0d131a243c3468d8d1a1e427a0c1d509c13cfe08d83149e7b18a42a786489e77189c33646e78f1e1b9a346c68d0efa193279cc6230abe195279bc6270c993cd638f843e9e6718bc33646ef8f261bba798c4df1e5f1c743c787389e5b0cf44cc4f2b8c460c8c32b47758eea182a38fc7830e3d3ca6319867a9e4f132c78c4f258e361c9e3c987269e4707d42804f2189123c7e305872b0f061dd278ec333066a0bc41384f1b86e63c6617282d301650ad615a82709e2f19a42ee87910f261d9278ac6491e27137c214c7810f061cea20fc41f013e10a2788c013004e0e2a787cd91050639aa786c35106653bbe1bf8eee9e1701ec1fe837f07a1357e6af8d6d074235826afcd651ade0e946af4f09813e02bc0fe4d6587560e7c6b2414b80ae033c0a580688a631d84354452b873a14ac29886209e0f01e419b4f05814a02ac01544578c82115c02e83fd07393c0e31b86529e03194477fc15908fd3bf62fa85fd05663bee20380b29df3185430d84589def033c02b815700d1196e311865a9deb13bc779c3f9084d3bc615985d29ddf01ec1fe83c888bb117430b84569ddb13d43314eeb87ee3ba602e837b07393b9e02b80d300d13b9631584730c993b8e32585191dc31dfc3a2c78f0e893b7e30f8617063e089c18a4edd8772123276dc64b1db319ac76bc77d1dab1e4c3c840ed81da05fa769c62b0c993b4610582b504513b3e208841516c5) (ReplayFast.packedGroup 6 0x415e05f8062a07302342c68424808b0dec02283909ec701447b146d58daa097a81ac20304bd40ce28786430c411b4e14e82c30da6097a6c0c3fd1b0140862b6901986820974198500f8e5e1e6c396875b0b2a15ac478c5ff0cd10a3e14780cb011916961a582eb066112de25b85a50cd123b621184fc91d30dd47ee850091cb074427048b78a0a146244ec5290e9a1d0a441c73f0f35215638f87968f9b0b541ba41098862127a081c1090026040a3d2c5950cd50e4e81083930f4a22dc44e846120ae23b4821847b0f9a03dc42a47a5a0ae23b431184a90cc6406447487a511e201cc038900f0b1623944419051205b1d7438c9038a03312a482b88ed0c46406433150118b12198a6c0c37f0739234e2088eae918f18dc32b48258a2e1ff63a087588e6701241c643938e660e261c4801707251cce44e8733118e209423187fd20ae23b4311806d00e2364472c828b0cc5209644e8733118e118c3fe905711da188c039807111a620947558e590cc601cc03685791106239420783d720924032412c82500960e4a412c8d3113a1ccc463882508c6360410a88549b0301b46c08ffd808a0e4a399c89d0ffa415c47686230cc622743fe807300de40447fc88b700da220c1ed87110eaa3ff425e8fc509f213ec1fa8732a02322743fe872d0eb61e94478807300e240cc4749051202240b2819d05711da188c7fe8662a05b415c7e688ec8ffb40b44639033094e12ac39588b70ffa1c7c216906d088140b6039806d08c640b481a87fd1106103c1eb87150e3e110c836c0f910a940b6039806d0e5a1c5c816506b8e5a1c5c1ed506989621382832c77f1e6d415e832877f20ad419e38e87450a2e181421e50658e2601cc03683db1105418e3898738a0c3191422f505f8c8a0c4a82ec2e10bed416e8249050a0af1e94478862720ae193282cc75b0ae1415e234889ca0ab191408d8312a0a709ac19b50518b2a15ba827c6130cc541360fa8370a0970d0419950498eaa1c42823c73909bd4116258848aa08701bc0398ff9085a3cd679a872aa083162c331503185c20dd2813c77f0c99405e254901382ee127a803c7390e761c743c0843f0c0219323d2c7a50e5a1d6c8039013204e405c47250138f4a1cb43ad9012a00f401c46384ab2041407603980710add361630686628f4b01bc03987a50856361424688b69b0b10c43d2c06f00e622747fc88b7203a1ff46c29007118e131c81987a500d6127c0b890410cf2183481850418b7616e405981e3083a13f20f9c5bb0165078e0f981e3016540c66c29007118e131c81986632062163445b8825093e0cfc0bb87fca07f155c3254d8591d2401c463903300e601b40389031116e1304441903f0942127430b867d0cf216446c288e50ade40de3ae8719206d36160e382bf200e231c3d2806b00e601b403885c30166409c2bb8d85019a3fdc27e503fa00e231c260903f0c7a19e42ba9026a07f3e3420085cf057e40f631e867ca0771544324503980e601b481bc41107b140c60378073206140ce0378073094e40ca81ac06f00e612a4819c8b720633fe444e502f84d61602803d0070eba1c64039806d205b408c4415007a00e239431e807300e215bc815c59120530d4433d501f82a6068a803d01f200e409e1a886630c26215419d8825204b09ac1985023881e0f6280fc63d06a219ec2d688e9203e408680e87fca03f01bc03984a9113a22dc4418ff9202a1c5c396501d867a215280dc2dd0bf1401e80388e9203316348075007a00e404a80bd00d11a54056039806d2009404e469900d202323942c5900f904a0cec42a500d80e601c47fd500780e601b43ae8719200d402e3c08758a0130b541b750079106401620983d8a0071cac3c0864ca0030fe47ffc41d01653ff603980710b12234c4728ffb8a0e15c27fcc42d09191aee037807300da06341ec87170d75001602987010dfe3d547bd800504453fde03a80c901651afe0ec86bf01011bf6022808a8d2f1a5c37e4fa98386035c7d446f58a1a15fa1a3c69f0dea0d1a7fac4ab03513fce01c808a9fe3133c218849c9fdf027c04e8fcb0a1a17427e2c431094e12f424e4167823a11340b3426184ea08041304f4f8bd6109a354c5151f890e0e26384f887030e0c1c08620821f0bec06e8f4f0d52043a398c73109753fb60ce86629fd70fdc1ce4fe98ea21cac2434fe78b7219e27f2c059039602ca7f1c63d098e19f27f0c5ad0b053ec602c8fb08be317c43314fdf869e02ca7eec2b1039e3eaa77dc1cf1df5034606880689fb7174c2e88fd98a1a16127ebc5af01651afe34b86be9fa7101c7e94efb857e3bea7eac50d0a791a6e34d81da9fa719dc7e54fd187ee10827e7c5ed0cc53d767ae868e9f9b188c3314f879f0e04427e5c2bf0ba51ad608886b502d9098e10186cb04c50a4614886629dd310147744fad807a01a27c6c63d0cf13dde2c582949eeb072c7b9c0e30239098614e8f8d04c1000e00186938d26018a7aec6a30ec53d6e066808c9ea30dec1c74f079eba018a781c63d098e19e26b2c73f09bd00de05c803705061e3a6afc0d708411e4e05c829f03fe0a0c11083179ed21b6c161430f861e186418b478f80da3dca3c6c0531ea114ae02e852a8f1700ec0344783835a3d6a22bc45708b10b2615082c8836b0a9c0da47798c463c0a3bbc5431abd)) (q (ReplayFast.packedGroup 6 0x450c0da8d211f320ea4055809901c2108476343bb8776015229dc53f0c2a14ea690c0e1003a003c89e8d1b871a3712686cf130c9d33f600e800f071e3132677c02f0ed51c2e38583b1074e3a32385ce8907523a5220bcddf024e384a206ce7907523a0a0dac0e1003a003c89e9140822702ac04c805d08423a1a070c05d00ae0074007870b22c603841d6870b081a105c8a18113023e33bc0da8f99228d06d6053809900ba016c02c801d001e07f40c78367071a379c71f8e97036a381a677c113023e03841d6870b2286017402c8cef024611fc6f94cef8e16038408983ad023e450c02e847f1b9d222688b864e822703841d6870b082e017402c801d001e044c8ac838f1d4645346f381590062037470c87b59e0e1d8a3cfc6270cd1044e07083ad0e16456c02e801d001e054c1c78ea281c3103c8a180e108de2222070c40f0e16015c02e8d630f3e103420b8d610226047c0a9815919fa348402b805d00b234340d680dd00b634bc05580a71ec60aa415282a71ace34e46a7867709b2120419680e11a35044e02e870b00ae016c69780591a1a103420b80a701321ed469081fd06ce353c0db82fb054e06d468d8191031e33bc67e806d01ba044a3dad14300ba1c2c02b8d6100b234342078f9919fa04843da4fa583fe44ba385c70b00ae0e841d191531ab53e660a9847e9ecb18ec8994d4d9f32193a1ddcfa507751c2e1d1840d081e105c8a1805722a635043858d589a3302ac00e91648e17015c02c83a31a160e7c6ab847f1e02047c0a98d1f229a06b406e81110d4a1b8c38586c11a9a12040708d190932354c1bc83ba9a9b015c02c8d0b035a016c69680ab014e006426c8d4d1a3205fc0c081d89a9b01bc0da8f651a9a0aa433b8d5c91bb187c22f4863905a218c10a88dca2cf1e1c0e8873f09c145962c483caa2c7350c1c791549e5f3cbc22151618c6619528afc5050a2d457616e8374a2b71f048acc40f0f69453602e914d074637028a6c05719f5375602c80571ba9450e8a4914d0ca2015c00e800f22860e3c6a0515780ae35028a1d143229a4524328801d001e0e3c02e9155874639e28a9c01d001e0e3a8a8c639229f0c7432a514d8c6e43da8a5c0f70885452619188c6a28f017402c83a31be6049c7134dd59b4a375467c805900ae45160908d089bab01646d280571a3936966d28127025a366a6d2cda502463752687cd0f024233fa8a1c01d001e44f41919141871e39f289fc1231bc544f604c80ab084144ee6b2866ca27318dc32a4d659aca1e6a89bc4a902ee068a89ac127025a367a899c05d00b616cc29f47df86a20dca3d8c7df0f6144c62548662a1a302ac04c90d0a25f0a7c3c6512d85d60cca895c1ff0552088a894cf050739449e202839ca24b14342c351238b7e143429b51218c7e19ea1a4c1bb05560d2234fc05103721a7a88fc433070e188235ac4991ddd0896152822481c306cc070818302421ad22bdc4010af60e1c1e5511d83c6442288dc75b0e59446618c83708fd71fac88c891101ee276a88cc0f301f225623f5c937135e03d456147b18f521edc07c87b08fbf44643ef80f70fd5446607a80f31079445e3bf91158e8a145a889c5b3222318ec33c510f8c521922886c4430e421c943a486ed0a36181e30382f6a217141c28b5109895613f2883c63f06aa19f2882c431093a360422f51038aaa145a87fc4b121fe181430091018ad63d4c33450ff8962403c87550fd8c4e192287dc4630aa6419a87cc6050a3543de1918654a1eb1984879c1a50346010404650f18a92141428b83d521df1c643a550ed8c8a1152412c507104a15aa875c4b1090d43a628387430eaa15aa873c5930a1215aa7ecc07b00f23f62872c36f21c70b042ef50e18e821da286fc6e705ed437603a807703da068278ac63b1e29436e43380f91005436631b8f38a1af10442ee50d580f601dc25484a0a1a70a9434c50d18bce109a867c477118d43360fc8160a19707e41ba50c99daa19aa863c4af0b2219fa7f0c5891fc143163b890c38e4610f2860c7230ee142fe17085fca17b16142c385890ba542ee2c8866a9083129c42050b98c563b8a857c07500f20b7485747ef80ea01dc3f750b78a0e1462420c07b00ee130425047ef895607d40d247bb88ce1ece216843e8f5b1eb43f787b301f21eea3f7c0f501e621023d6c7ad0fc603dc3f750b5877215c2859c075003e004403b8105034142c633081a4a15f163414b50ad864a231a855c7490a2d42a6330807900ea42a27f0c07b00f23f82854c2d5052d1a2e31583010c9a1a2c3c450a7898e13ea852c4b10911428e03d80771f7142860f68370827301d403b8661034a04e40d3509f8ea21e5a107c63708f6195a106c20d041e188284ec621041e0cda84dc071053a1a7a1dfc3e906f201547d283bea1330a9c0dd8f7aa12f01040658287011942562b18270a12718b433540d581aa42460e080b2a11f0354846c1c301651e463c8877ca117141c7715089885a1222843c551210b1474841cee10c950c1602c8304a02710c480950818a0e146a83fced104ad41f683680b300ee0cda83dc3d31ae941e62ef90778d0e1e1283ac77f0e3a10fa301c3c90b0d0c1602e845c85fb0bf4301830484c3176c2b38260a0e7011c08250718a6a08a20b5c1b301c205aa837c04b071541b603c82b70165) (ReplayFast.packedGroup 6 0x6b48a98de689bb353c00c812d00ba016c02c84dd1c9237c4738868381ba363226ecd4f003204b405e803101c21a6a143c0091a9e02f400c803100ba016414380e109ba318c6f044dd850e03846a783af0012006405e803118c61372070c4db01c1137602e8059049a37da146c1ad1ec10a1e2738d4f0032016402e8df101ba04b4044c0bd00621ed2004c4e71a9e006409680bd0132017402d8059001e06040c2818309ba39246f88d931c1606b4044827300120a341438e351cb61b3c0ff82a50da9002602c805d1be2016c7248e711a421a0c004868f1d321b2c19690351cb5137600c81850302017404c8059001e13740458d7889bb060400c818500ba026402d800f09ba022c6c144dd803203740c08d4f075e0614096805d09ba362c6ca824d1b0e36367ae86829a43017414f82a7054a39941968e5098c706b46e047a9835a02f46e044e79c9606b402c805d036237d46318d4f003204b402b80f1227a13ac2738d8d02be34840d487a89c9702ac04c84211a9e006409680bd00621a4c72546c189e23482349c6930d81392e26d8d4f003204b405e81db1b1b017400c8e4b030a454c6c64e4b8302137604c800f0115038626e80e09a9f015c02e8d4e9c8f0e2c6a84e3980ae347a71bc05d00ae35446cfce291ab523468a99156803300648a9805711a23502690c0ab0132348421148d1a2a6006402b8cfb11a2367a714c3a11aa9389e83b85dc9c0f179c2e94dfb80b2015c6854dc1824e1a6e34d80629b5f13dc89e401980ba454c00c8e791b3e23446e04d9d9b3a049c6d34cfd849a39a200ec11109721cd435640199bf60e8c8a98d9f003a02ac04c8cfd0032054c23c84211cf933f61f780ab0132016c02c804d19fa37146ce8daf227a108c0dc84f709e217cc6908da71b6a35d4093806d000137ee1d483a3003a0fbc8a98d9f0156026402e805b00b201342068dcb1d6633446f68e4702a6108421181b909ee13c471081270f3a00042f88e6e9be707fc1104dcf8322022a293c59b0a4d372630d861508bd066e0cd83b29b7f187c6d8c61908bd1a26344843c9b3f00746cbc4af0609000605f829f0d323d8c347800100c535b61d28d508f4f1e9c1d383a31d1d1e9e74483ad1d0d081e75183b11d4d044e1d483a71d71029e1d383a307523b1a00ec0a70226081c00e83a3074e1e9c8a98eb709ce3aba3d3c207003a044c1d38d6d0f4e359a6b6d15319991e9e1d383a9015602648a987a71d71359e1d383a31147454c757401d8226081c02e801d001e228c6b383ad071a3a826b3c05d1acd228e089805d1146359e8a98ea29147081c1d8805d1146454c75348a3814e228c6b1915309ce01746638fce9ac702640558422914701748a98ea4840f044c02e8057040e353c02b88a300ae0e7c6b0d1531aa934363c88f96840f029c089820700ba015c6978d0d074a353e8a98d509a1b0264055842322a6139c6868fcf1a73015c6ad4d2f80ae228a690c00f1eb6346e2c686629a1b015c6104cff8b7a19ea103c05722a63562089c2070226015c00c815311eb454c6a048eb871e34b2468c153003117b62f684228227029c103805d022613ac468815322a6455473e48d1840e006600c800f0209232e70c83a31c351f1e75884f71c3d044e02e8019001e044c74581530209044e1d183a9022613c43e348c5849a39b23e3c0ab0132454c75e8ccf0f4d044e8a98eb0814f029c8a188cb022623142a787c708c218a4324877f0e3a110c44a4113803a003c1c7820702261f1c46880571a821f1c8a18f99040d234602e801d001e234469c838f0819234600e800f071e0e8c05580990ab6109c69c8e7c8f8f029c8a188cb00ae225423487c71147454c6ab47c7814e450c465889508d2044c1d488950f8e193a089c0a72286232c103805d22a622542348ea32286017402b847f02a6350c8aa811290df21bc1d683af1d8521be75f83b11d811f1e3bf871d0885081e02e820722a637023d3cfcf0845081e10380a70f4e44f41d1805b00b2367c6dc8db106421f040938da906ce0c646df82fb10dd1e9e10383a70746007400787a7071637223d3c01d001e346c00e800f09d60e2c6e3420780ae454c67d4205840e081434047098d021df20a6c6890c91029e02b84db01c2029c0a6913d19fd053626d814c8b471f4c327853f8aaa1f1a131c54f0aaa23420dac61b0c2a116a0a6c0ab0132029c210814c83371c243c3414d81c2450c02b814d114635b20a6c05701c234e46a340a7a28606d46908f990a7e150c070814d074e34340534199854e0022053c14d074e14fc69081b501c2450c05580990336109c1238e39049a39d405383210fa5029e02d8e4d053e01646fd80a70132047c0938e2903fa06040cc80371b2d066e0a683a70a7e03848a1801d001e156c475819b071e3abc8688eba83370e9c055809900b614942108e4c829b450c45181b51a4214fc69780e1228602ac053809900ba3afc66b842721a217cc7628e731a9e23ac1238e3704c6389c0a681fd03363f3a131c03300ba016c72587a7017e0aa402c8df3024e1e0c03185a30d1e23d4131886304d639726a7c5431a1934be07091430156026402e88a31d7e156c21348a388de118c451453f9a4206d407080ab0132017429f8d2f076234e42108ebe9a73450c7cc4d2f80ba44f4760453f874e))) (q (q (ReplayFast.packedGroup 6 0x1cc03886050a12141c1c9863b06a219ec33e85910ade1d7438c872f202a123436a88c28d7f1afc44046d5898222ca35fc6bf0da91b6619d882a8dab1b5419d880c8dab163444346cb85d60c4235fc33b0d7e162c40646bf8aa61afa360c4e50bc2074416083748d7f221480686ad8eb21d048854683906e1ab440486bf10be1a0c428807300da10441ec87150e82154c140851c8d5b01cc036858b0d591afe039806d0d7d1a0e039806d0d06217c35fc5890d5b216c41b88510d4b40343ae871907b51a0e352885b0d06403442846838d060e4c35f86a510b601bc039875d0eae1cbc3b385df0b2216544349111095e122c42284c110961ab441b46838d7e1a9442d80730b261a0c87346bf8aa62142352c8510d4a150c2a2855107261a6c43246ad882640542f087190edd1a962c5880900da0cfc3f0883710a2198403983db0e2a1c643c087410ede145c2f085ff0a0a102c209839310961a8c0fa88650a02118432446a38aba1a6e31a90f68d2b18ec814468d86aa4482341c7570ece177a2f6c63d0cf506660d68127033117362f090770c9d172e066808e8b47100415c857d0b9d14fe20381cf0cee1362112c2030449144619e833f1451139e07c8469127d12e64868469123112662a9854d0aae2fba053c0a70eed0ef60538d6f077a35c2053c0a710dd0b1e0ff82a704410ad60638ff2850f1444015420b8c4e3b5c33442098a5a449a102c57d079506ce10582b482230ffc24c84d88157039c36840998956346a02dc03120ad015e3208536809b0824114401d8b9602c42e6401984d60a52007c505116e166c44e400d8c52141488b864a8013003c006800900b200741d391531bd5003e0068019001244f40074019801a002400c804d0752015c27880590156026433191530bda37b202bc05922a63182026c00d003b454c6fd4019801a0024007d15300b237ec1d18de8801b002402e800d22a600741d1804d001e006446584ed0f8e06e402b4019850e002400e83a30752454c0268eb300b6390400c81230d0633f2007c00d050e002400e83a30752454c0268eb30ca20064091800f08c2168c3c3873f0366139a026c00d1b5e02ac04c8421001e006400e81230f3a00241d4803122a6003406e828700b613ac02681ad00ae3914341820480af136c00c801d024600241d4800f001a118406e83ef058e1ab423b87b70e6a1f4c08884b8809b016c0268e1f1c1a38840dc83ef049a0004708401d80320024143800d001e454c00e812100ae1a6c71c401da2a6003c00682870012007402bc47f00ae194489e8d9e803b003c006801d08ee1f4a00ec00f22a614fc00684610032037400487b70c9e1dfc38e868d07c61a2426d80570f7a12f46ac81b900391a360068461001e14fc32787850e0e0ed2344c42d0879139e23084e50f81098e346866881c30374070400fa2a6003a070c29f03b5022624c817e801f0224006828700320024055809904c6003c0708420881b1844306845e81c3047c0ac80e11c72037427581ad00b6015c6968d3f1ab20a7c06183ef1ec5076e0d6840c81c30384055809900ae108461086c081c301b402b8cec801f022402b8d550112015c1318d3f001a0a1c0ac8e39018606b408f80190132003c07084e703b606040c2808b19d917ae12f86d92135139e0d680dd1f0d098e044828704c6093471b4305830a02dc35f4263849a358c2f5805b00ba14ec193805705b208fc6ad805704c6218c6944205817a454c78382c7118a3af2044c089001a11e489e4089803200341438159023e022402e9153119506ce00c808981ba0222088c64f015310b4344400d801202a41d183a71146139c00c80a90246002401883a701ba03c402d805900ae0134182815f0f3a365c34a84c7097a1edc3ec87bd085a10f438d8727090e12241f483790366044435286ad0d66003438180550c5a08147e38e0e8d2b00241d391531d6d0c1618284e78156026421084e68d0b074427244e78152359c00440a9801234bc1cf80571ac2006469780090d960494078805900ae057c8a9805900ba11741d280ab0152016c02b8d391a5a1edc23184690f821f4c26384e70f9614947038d5c89cf02ac04c8559084510360618f62850f006402b8287081a139c09181251a91139e206800900b2015c68483a71bc9103600c80f1050e375402b800900b2103468483a31b5e44fa206c019050e048c468428780ae23d400480ab013201741d183a9050e02f4206870b1d26139c70b440d850e02fc20691531cbd10360558099081a17cc211440d80120e8c8a98e7c850f0064018806300ba0a1c8a9840c850f454c14344dd81ba0442163c1b902210a1e34786a300120e8c1d3801900b239fc73e8ddf01ba0a1c27b87631c250a1e004805b1c760e8c73e86950d0a1a3c37d8f69015602a404c801b084e43442eb85f31d0a397c1f8852505460b1c7c085a704e6425472940098156026402e8d4f00120a1c26e915322aa139c74344dd9a9e017414380090d961e9a10bc281042d0a1e8a980091a9e017414382071b5e1372143c0091a9e017436a82871e02353c02e801900121b5414381590d351ec60bf83328dab36bc365d13d060b13bc182469b83ea1ec2273c4f70841137675083af1d4d0a1e75183ad1d410026004805d22a63862004c05d00b2139c004828709ba) (ReplayFast.packedGroup 6 0x3c1c1b74d9795fe3afc1a0834f21261644107901b1b2e3e661fa83ca9f0f189c0068af31f0e3e4e23084311c953e1e1db90271d871c4c38e8ec29e3f0b7412e83b71ff61d643ae87410e323c7c7c0d08107b6084403e829a9e3f0edc12e8ffb0eb61e6416e8ebf157a3e0455d8fcd092a125c78f8f5d15693c7e2d08f1e9f030edc6a4c5551a913d8e3138f478a8e192a780c3b705ba3afc5618af11e022bbc7e68495092e3d1c5748f5d8ab21a6a7a3caeb04ba16842b9875b0f323c7e849834106e60dbc8968f07866618641798f9b08bd3c065788aeb04ba0edc313846910d13b5e2fe85f707ea1a726eac5591ba93b1e16c85fc9d8b35244d74ec38886062c1ed4ec185d640ca75fc37f07fa0f2a75ec61f0665342625481771a113ade30c83368f931f2433e4db19b620cda752cf1f07792036406901a8f8f1f1c42d4e99867a1fb274bc0f920853a3e32085409d1718ac4e34e8992823b945554e8588de11d44b64e8386320c3a73ac41509c939ce39490469ce3009c00b81049cdf16845dc4e6d85d20bda732c227062139462168e509cbf03dc7a24e5d85b20a6a72dc62b0c95077e0ef80b29adf2bbc5828d6f15c9394e113853a9ca319343bf871d0e5210fc7fc80f102d2069a726c16f0349392e32084549c931c8c3a54df5957e37d45634e458a9637ec468c8d10f2d38e62a5910e9c6f155c3244313862638d60e280e702fd38a6304843e90970d444254e1f8aa2177a451c551114538661a5912c9c2f150c29b4e13867a2832708c46108a937d66fa8acc8ec71d8c3ac4d6f9ade0ef2707c77f0c9d0f4688f83d09c1b0d040b483329c170cf45014e079e4a1102701c2e7066538063b385dc9bf718b42cd86689bef055c0fe4df595921f645604df1867a27926f5c33d140d379610781fc9bc30cf45074daf9b5e2e926eac6350a6d37066de85db1b7136be2cd8b9c9b3f0cf44ef4b9f8b2a16845cf491b81f203dc48d4d97870a009c311863708be447c175811c9b2b16542d08af4877b10b487540a7814e0ef26c3c42d1b0e3fe26c9cad515c22bf457f8d8d885a11948758d879e4a10f26a4c5071a92145a6c2c3411a19360e833877e9af32f8c2588bc89aef09242fe4d738e4e1cda6b7c50720b21cb26b3c6130665358e20085f89ac33d0c2214d5988ca110a6a7c2db053510a6214864e9a931ff42b84d398b262e8a3c8c7910c9915ce28485a10ae5082e2ca8551041534be16a829a9a433b544644d09893e33f6308866298c716547a34915a0a2165447ac75b0f3219aa468c7811f2d23262cd9092918b06f405948a38efe3e5a44ecd850cf9221e3bf90fc910b1ff428c486f8efe1922434d0270e3a1d5c21e86050ae1218e805905090bf154c885484b8cfe19f431d85a2906f18cc33e4835867a27da415c34106e520a615c85d0903b189c3158aaa903743f47698aaa901b3e4c2ea480988ca119c49f4167839a059a3c7c0b90f1d08162008204801f1514007400d8a8e0032293c62d0a4d1ffe0299098821f06dc08747db81a61e2a00cc58b0031081e1d48e288227044c10347d98b2a43fa06ac2b101a90b2606182c88f5f12a43d7411183920442044c1c901111f3e2a288b68f970af4838479d8952404a107c325041d1b662c6858909c61b6404f808f011a1e7400b83ce8db316342c484e3079a0f2c3ce80170121138e35d87b501190f6634183d909c616242c586d88f83156c1ce47b5802a005c13880b107951236302848c8f5f05dc250479d8cc21dde0bb849f0d7f187c19b46bb813a027c13880290795138e1ec84e30d051a9620180b28adf101c15c80b289c70cec27186bf00e601b42b786a5104115be35f807300da163435288d889c723cc2c6882887b31a0c35f866100de01cc038856f0d7612bc3d78777091622e41ec87170e7a0cec3da882902ee12f43ce841309c607440d2828b010a021c7008e0307fe40e23dbc41309bd0f662b780730d7e198403683d88eef15bc35f866100e601b4396871707b340541ec879d08161ddc28081f50f691ebe35d86830b1612bc2b7806f00e60cec3da87c10e221c5c393873d0916206c0bb88150ade1e9c35f87b70f961e7420984df08ce11943d790ad105d1f2e33081f50a02069406690f48f831afc039806d07b51dde2b786bf0f82228235dc6830ade1afc35d879d202a1c5438887810e4e1f2c3ec87db0f9e0d4433e833b0eed1f6e33090128fb3198403780730b1622847fc901311711f3e19d806f00e620d4822881a8f9715bc3da47c98c320cc23dec2c106e51ed619e833b0ffe162c3ed46bb8d0615bc35f86610f7a13e427d840b03a2035c0fa81f90d761ed23e3c33d0ffd1aee34181030d76162c04787c701ee03e43d547c780e601b40388d730af235da35dc7ff122a1aea3dec56f0d7e1ed43db87bc8f831184039806d08220f6438a871f088603dc23c87ce8f7b1184039806d08220f6438a871f088603dc23c87c88f4f1e9c41047b788c21afc039806d07b61c543a0871f088610f417a90f88f6b22842c5833b10291e9e2c588d68f3b23242c5833b103915be2b7879d00e601c4806905111c51e7681686be8eef189431d8633072620bc2a5864a8ec71e04325456f8d7e01cc03680710ade40dc2b8470b86a240f2381c1f522111bee30c8f0c8dab0b547c8456f80de)) (q (ReplayFast.packedGroup 6 0x29b41de8a78933703d44a049998c1a183c29b47b581761ed24c7c16905ce0cda3dad047079904d681e8ad3077a2b7a05dc7b5026a1e7405d898f0b1a3fca4c7c33d0f6921a620585fa8f6b04d42c6879d01761aee50d833f135102ee09a80bb0cc2443c1a88d190b1a01ec33f87c9080216ec35d80b28d3709747fd449b86a21f2205dc1350b1a1e7405d90350b1a4162106c46b221902ee05d833b017604d42c6879d09361a6c3da89a3026a16341068f5d13411abe6cb874a841b04d42c6865d1a321984357820d131e18bc17485071d7e201470887430e961a04391842b10d2110a402c50705ea26ec840843b1eb11ed619e80ba8d3704d42c6879d1e5a02ea24dc58d076e126c283833d1336268c4cc903c8af70b842fd455985d616941a58639063a06cc188449b8b1a3cb205dc79d076e02ec729849b206e3fec13f827b1ac5126e19f89a6841b190c03d8e190b4a126c3da820d1d8200aa05dc1350b1a1e741db8a21145615ec283899d0ab202ec34d8a28817704d42c683b707b226345108a190a0e18bc40286610d5e175c51185910bca10042b583cb0eba1d6c00b837d0e321e6408383db07aa19a433580bb03160f941a183451e9636d2511c58d144228642838559076e0b842fd840b07aa3c7c38a499d8b1a2884283899d144615ac4ccc9990eb13d1e31c831d0621394e19f89ae8af7163432e83b7144228ac50b850705d63d1c32185591ca610042bd83cb070a18822acc5430ab228a42348e4a9ca73afc7294f478b1a2884283899d144615ac3ac87410a2e151c7a38a28a21f05ec1b1849f0c2e19f23a6c74d0ef93e3e28286291f1d43fe17486310d010b8e17185fc954718a455150f185c20dba7cecf9d0bf911ee23d8778a1cf126c31050d1952242b619d8afca13706cc3654f9383663e4a84cc6450236116284ac2e10bf141c62ac86549f270c643654f6b88da24da7a3c6390abe453a4cecf6b1455227631986788a370f6c877851a826b227409a49998e82152428b49918c523d1a09ac9910eee04d44cc899d1fe626a2761ca5b06762b1a4cec999026a26726a4c40b0b2217e24cec33d1f8d26664c88777026a3b0c6a4899913393b1619d89a0933304d44c887771d86352475f83b71f26352475f833b076e26644d089a31f9a125c2d28ec5066e0cd44c787950c3a0d04317866b0b2216846ea899a9f270cec7c9505783f213ea7c9c7771332268c313800d13363b143bf8f930c993b1628387450eae442c82b856a9a9326341db89b3134e26bc2838d490a860b8482e85fd0b22102c2b5904907a935264d389af0a0e3b1428b827f1a911dde25487769d8704d47619059867a404a823c2e113993b0e19e8ec2a07b14242d0856a9d87264475f8135076e3b0c81e8497066a0cdc1a0861d05d6411c283833f0a2228ac50b862f212a16442d08dd5144540f676181351f9a1442761c991026a0edc83884a7092e0cd41a090470a0e40f419f8a2b143e189c82c846507aa3b0c725840b0f2a150c85d85f4a0e3264409a83b70cc6184c19890470a0e0d0481e833f1456189c82c83db07aa06242059071212b19ac7a9856aa0e316442fc8369071231d282cc6270e2a1c443a08ed50a2e19ac82bc5430b224172823c33f144140f619f8a18a0730cec52d4ff38676264a7e3c33f1435264609a825d076e3fcc68490351a1240e48198ffb0eb21d7419d87410e323f1c4c85039934e26344d78ffb206f1d643ae87410e32420414283daa06b26cc4cec33b133940ce19d89989fe704d412e83b7067a3fca816c6430d953fce7f99013867e28927f9c33f144228647fd87590eba1d0438c8fc7a2160f542a1840b217d3e1e021808a826b227409a4f818a8e443a406c3f509f904d6684813505ba273414a82970086022c04e80cd10193c1e14a82970bfa086c780c0cd01153b5e28385551c97145c77090fc9b2f1c8c2214d63a102352687783da910f419c4434a0f95960cf44f14a0984b60ad414d49d5894e198a4e6c3f51ac51abe21c817d093d04d616e889d139a34243578135113a35246cf825d1a120edc2838ffb067a1d644f1874122051abe44e82dd0d5e27367ae855f1dad242e20790f08d5f04d444e8d4905ba097475f8d09076e1abc4858a0d141e189c0068a091f2619343bf871d08860bd44ddc64d0efe1d1438e90f90879242e44e833d1a911abe7fd833d0eb21d743a087191f021e0428389d313aa189c7b189cd0d5e26ec17487510c9a10ac434c4611c951abe1a5836f06361934236890a826b22746a48d09026a0cf45004135913a35246848135092b0cf44ed4135913a352416e825d1d7e34241db88691f9a129c24a84971c323d7419e8a0713e627044ff862f0b4215cc3ac875b0d5e1e64335820f0c6e117c1a087eb1222042c1b9846703a204d2434c89d1a92097475f8d09076e0cf45028a070c4e365c4ff8f9310d1365e31385730eb21e04234864c913b0d4444e867d092e1bea6a4c2dd04ba3afc1db8f011b2e2b1c5668ffb0eb61e646a48acb1f9a125424b8e191e0e16442d085f70ab22b12783ca9d0c5e19ac1a08f069a930edc12e8d49158d3c7e3a08e118a0e440a6cbcebf1a123c7c4d98aff156e3e1c57e8fcd092a125c70c8e111b2e3d745794e118c6e38426cbcab713660b7475f83b71d861e546cb8f0786e6) (ReplayFast.packedGroup 6 0x17fc2b64f2f8b2a3cb26facaad157e2b1c1dc8df4834f04140d3492394a6248c20780f71e5e137a8adc40f08c63cc679886889f271cac38f8688951f0c8c8184a8794c2456c5174a39881e2a4c5348a8f14722a1c258862f1f25407e1dc8edd09161814257856b0b2222720acc159203d437e86f8794a34f166c2ef428f851e0dd28d0c4af159a468456451a58b2a18bc33451a3967a2a3c52584131e25468631386f2a33f155c7cb50c386a2430a8cec3ff0795466e1a08f5ea3331e143a98528a32f07c416f83728f7703dc3dd5195863641528c9c33b14814646257870a9ce712c473990eaa31f0c84850443d885a0ee4231840f087a0f548c6c7170e41462e2348f439e861a22789cf130c9946265568abf158e35cc56041a78346069c064808ca30f16940d99185869619143655183885a3b728c0c41322ff16542ee4faf802a3eba852c42d214945f6268879ca2f711ac8b65179867629528bbc46f172145d65c8847312c52ca62318b28a2e70ba431582fea2e345bc5728463159545be2378469158145b64ba916b88c625826eac0a11ba945a689383309673189c31586291671459657f84b115a935ce1dc840f1ae5458e28485930ad935ce26f8d730915456e2ca862f1e2d456620785dc9c4f104471351578382068a8a9c55715f5453e199833500f2449a8a3c07700f20cd28a1c1731c65449e17882f30055448603b8075034d430e19a833300f2186486146fb8df6424a88fc35106e1430e1a88f1d066a426e15c867aa1270d4433e50838c561bca81ec5950f3d40ce1dc87d89acb3594334502d9c4e43f2810c5090b4240848494a238c020d042b6848904ba288a80dc1f106e53f1e19d8a6a9f27166c78b4f2da0f23e5a78fc59b0a9617726eac0ad039e3c722f5c4150aae389c7cb450b84ba375225bc5950c5e3e5c76d877f0f0a1df41a183450eae1a1c76a90510ad6177c2ee84b70a1603142f54f0b869616943228f929d8b16941a5909a9d6b0cec547484b867629a224dc84b09352cf6313862b16791e263c48ed29d4b16442fb4e5183660cc2719c33706660adc1384e0d881e137a6eac341066936d61d583a51d4136c630e83309b2f14444db4a67867a3b124d4c5551dc51b6632086208af7030c7d2457389621cac3cb9045026b383479d40bb826a02ec2b98ec281771b6405d83cd08020fd42af857a8ec70cec53046d98db204d405d8f0b076e0f341e783f508020e1c4d487631afe0cec52f4763876e0fd420089a907ea10041db8a670ec5364e19d8a528ec735fc19d8a5714c21d8c52c49a99afe2afc5668fc713521c0c56084b114a2299c5624d7f8b1a406a3b1c6270a8e1d8c81e4ad39e2643f219cc2eb06712af6179833094fb420c8854a678c82365a528d03d1ea6447a524d10b1347430c3a54573817615cc1e647b5867a40ca09ac1350db302ec1e6863d1fcd15ce2c68ad2826b02ec3da86610b1a04d41e683f509fa02c41e7802904e20e1401380af1e161c0c2d281f902fe04746d841358f6a163405d83cd079e0e1c2008f0b076e1b646ea8135228615cc3b8833b14ea242c54347718676292a2b9c33b14fd04d605d87b5079e0e1c1e684011e161b646ea858d016200a4138837d07ea0edc3b881351346141c2ac8a49067629442168573146e29cc174862f1d492946531890b14cd292619d8a489347448475a8573131f0cec53e41359ca204d23b8c3cf070e0f342008f0b1baa16341db89a3079e0e1c1e684011e1637541db8db50676294236cc0bb0f6a16341db86d9226644f48938d928db30edc05d87b50b1a1b641e683f508020f3c1be80170052087405882710cc2263c55e8d7f0b4a1dc43138e33085a0ef419d8e4b8a0e28cc1748681100a1c6c2204e33a08e0cec232862714620ba432688050efe1c746ac4d978ab614da6bfd02d221d2af655e8d7f15ca28a456c8d6f096209ec7194d7f8a0e365c72583bd156240dc7fd827b04fe35fa725ce4b1ca3150c2bd4d97943e0ef450e4abd9e5a2bba4c7c3b7157a0f3405883cf005209c48a385a51b2e3b0478f898f08ca0cec51f862b1ca12af65828abd15e22b9c5158adb08ca10b421e90370e423fec3a4914d84f642028a3c33d067e28aa8a1caeb15c22adc4858af2a28303dc21f5127a24e44fe19d8a74a27b29a419d8ad4a2672bfc19d8a92a24f36346b1c33b1521292652185731491294653d8a8d121629422b9c42d0a121684316903d0ae61d643ca87511ac619aa75acbb11d6a2ee2890cb5516be2d9c258862d0ae61e5488f41359346448409a8743221504d639387550269448656e8ab315a22ba4258840f0b423b224d1cae715e22af44858af8931f0cec4d145738a1210b439487570ee63fe44c78572a23f168431686689d6b16842078eb48ee344442168771067626723b8c5070e5a1cbc3ad8ffb067609742d28a3d05d218bc3b85111867629b2887c33b1505416617490278ee6409a823c33b14c540d63bf87451c2140b65328d8d067629c2532c33b14c93d76113902c877b10b42838627077a12c4395872d0e5e1d443ad879b05ce3fec80c8f3a9c972b3c2328e4a9e5b2b446c68adc9e3f0cec54c4ec1867629ea6dac33b1509365e19d8a6e9ac70d04173833095a70fd4200901a931f09744c74a2382d20cd24ddc02504e1269e1388330933b)))) (q (q (q (ReplayFast.packedGroup 6 0x2a444188a9902ee12a480b84a3095e375426783b714a22a2c4168f1d066a0ae40d98ebf0a8120b6418882d06820d3479980b30f2a07c43898a4f034a01f41ed46cb834e2a4454c896514da10b4258889502d24294395872d0e5e1c7c3ad879b0f7640844958a8b1e4228f41a5831b0c861b2a790c2e90c5e1d4244ace19066628f41a082e90c5e427c7994849899e0f2c251427b9dc2083442482eb05ce187c0d388950676069c57e8aa90a0e18bc13d8ad9085a12c43a8872b2006121a13dc1a715fa141c0bb84a909460edc13d8aba9c670c8481848499dc2069c1068965109242b26b7c3411e6521260d388490676169412e8d6f15b121260d388950676069c5548ad91c6605a44248341066209746b7d0031add38ce258833306823ccc3ca8a758e3a464a4b2c177066e38cc25491b303da06942718fb8912b0cec58246d98866143c36c4849896242947ca8f32903316548d28f530ad908361068b4710320834861816902ee21247858965146a18ac8c88894946f16e45e149658c7a424c25788950c560cec550489588ca15c45324849841a210e52b833b158520661068813834e201e541833b15dd083631e917d100e204c40c90c306a2424c2f6807702d205bc25784d51e16083453a8a1f14c628cc283842d0c562122106c843041921261748f209087164413b896517860cec42448199026201c31e8b8b112a226452a850721860d4484985ed02de13545e18b8d0aa22b04785821521722c4a409c807034e3922403d17d0c7a204c7e3846510860d4486190931e1617b403b816902de12bc26a88071032422439587811f021934327862b0aa228da40cc59114d220645188bc30c5629ac32685510efe1e146ca87570d0e084c8df85dd0bbe0314369480788ca28744038a1721122f0c315872b144e1e0481d5071885a37d282cd0351da5210e1a888131f8e45f431e90930bda12bc26a833b218605bc0b4807708ca3e4c2c8884315aa2f0c56b82778aa209da7e3c813034e0d447e38a29106245f4536863d2186424c2f68169095e1354844872b0e3e1eec495832120b140de257867e9f8f204c1a88fc7034e430c2f68169206d41661b7837121420acc3e9908ea06f164419d8afd0a0e1dc4801c3b915753f1e0d3917d1efb0cec56c4f4b8b66444c2fb8fdd0be928de51d8f15146d15c6801908884ff135433c427ba06e15c413d827e902718f477090c306a2424c03b816f0cf612bc26a8f0b1e9628bc409862b17861bcc52e4f4b8b220cec7a58551158e09de13b87670e8a1d5c85b827b237d3d2e41e8bc315911ab635691be8bb703142ed82a31e953b860d38e5194be0cec5654e4994f20cec5724e0386762b026fac62b20b136563248ee1216d364e2c786629ae718d48384bc38b763c645bdd01b01651d567249080834f069c3aa8b4794e20cec56e4a87a1921d920d3c755034e156653a820d86762b820d3c7550a0e069c2ac820f150e083450f8a7b14c629544928a33085a03dc31782e921821102106c20f041a0cec2838ab1158224d45738a9f085a18bc23590c505ce1a6a543c637034e141c3aa90c306a2424c0b48f29095e16445438a63148a29541dc8770950f292c19d8ac1085a2a1a13fc27f0a35259619d8ae2841b2b3c4b28b7b042a03dc10646cb85d639443654a87943e2ac41dc8487206e1cac7fd87412299292e8238ace948700948a141a78c4605dc254863722fa1e74218909d099e134c7dd82f3041e069a51cc3411c05248e3518bc28eab1d5410791c71472471453284b114860cec4918a569473471c31b875523822d1c8e4833b0c6e156435190f70a8635cc5438a3914952a1e258833b203e297420a8a869ae744f47e38a531efa35ca5a3c63723921d548e391c122ca18dc2ac8df50d4643dc2a18b472356364c6ca91baa2cb18dc8b291c98abe43da8ddd1bb1ae62a728ddc6370b2a46943cc8687237609da8b2c4b122ca3f1c2ca8d73157d47063aa9133238e47048e4833b0c6e43dc2a1901f14c1472689991c1064618dc32a8acd0a86407e216901ea38f083c31b862302ee12a43ce8431099e128c84e82f3034f0f2c00b81a694cb299456851c5950a0cec57851c39f1242da7e3cfc715ad47065378eb586762b6a544c33b15112a5e8df8f530cdd288e19d8a9691e323c42b648859d6a2bea140c4b10a0e16543378a230cd109de28385df04ee0a0444291be91eb23d48dfc5070ad93df62d08f7ca13b427471951bd86762a028ddc54321ed464e2318688a31343842f04d93944a2874216901f144135ce20a855321f63802425c553085a29223b8cff9223615aa3aac6332186424c0b48177095e083c3aa8b4720721dc48ad884a968f2b5455b8a47a2b62b1a3aac7551486248c4ac8b4716fa11c46b9492388c6291c8ad8922948f0cec5234a4395862acc8ad8ad08eab290c8c49193081e364c1dc87550e220f52521c4631f2646ec52189238676248a521c33b148546ee2318a1d155e103c26f87390e8a1c4c840828507b93e4e7c99088a373418c1ea51b787720f5234dc3b90d12361c39081690eb61a6c19b501f88c629223aac7270eaa407a8dac45908b6100c26c51b3802a00940d351b188220f528d7c1a3034a46b602081049db33b643265189926211c48c451ab95ae10f455c51a98e561cb43c0875b0c96) (ReplayFast.packedGroup 6 0x2f3459085950aca102c42f85530ad31d1470045658e0612bc8d287950e8a217a2acc7550d1105660ac85008a1707d454744b782de3752241c32306e910be2a4892287c3154c52443bd88363ffa147c36302de0cca140c3610b7619ea106c36121360cc209ad11b1db902a60548b47015204d453f833b15d506ce8de8aec826b0a3c17381b3015208348e28281026a299442184b1085a0ef2140c1b3015204d405481b3041a0a3c8e2879d095e189c326861f095205dc251877d0f0e3b5439f82810cd90ef6313864d1b1a1dfc3be87570ee63b542b4856511e10a3e4b2820d036602a48e2813514ca12c4313857110850a1e19d8a34826b119442140a9815204d42ac420b86a2430c33d816f146d069e2838df50aa2082c24184b6826b069c0d980a9026a0bac143833b14aa28cc531862b085a392a143c1a7067612a409a861f02ee128c1db820d0c32405c25781b30a0e02a4175861d146629ec31591010a1629447cb859114e63afc70b41a7834e06cc10680a9143e2b0478e8ae6834f06cc054813505d63df40d3850706762954519907114c5069e7be81b3041a02a409a82eb0c3e05dc2549017094612bc1db833b146629ec31588a28153069c0d980a908ca3b0a054c13505d606cc0d3820d167a02a4143833b14d23d0c52d4287826a069c0d9820d0152187c80b84af02ee12a425182eb167a0cec549864d0efa1e1c76a873f1e760a06270834103a20cd427181a4815304d417581b3034e08345638287034e2b1c1408ad5036624ec0548f94850304d40d38ac703660834175861f02ee12a480b84af05020a1e0f68f811b06206a140c2f3127646bc8b38f94834f069c14781b3026a0bac106828108e6119419d8a611242294c51781ed09621c3c2a888d123490a0610681a7051e06cc283813505d60b9c19d86cb0c4e0a0451883e1096207b421742818a0e189c6fa83bd050207b4387842d050d0f865188a2f1cbe247a1dec5070c4e37d41408287096210b42d34287900a294a140c6270c9a1dfc3ab900d0efa3b543c286870e5215442ca820b0502318c79685dd096612d440b834310d1069e0d9820d034e11cc2328a1b159a24c40e981ed04ed069e106828f036604d417582e7034e0a1c50e8a2b14360ef41dc8a18850f07b428382870c4e074c4098277085a1dcc83242878a0e2b6c5558acd085a18ac3b9877f1c660a1c40d41a7841a0a3c0d98507026a0bac1738709034e287450b891d09623b941058856834f04d4175828f041a0bcc30c861f034e0f840b7883290af189c3bf8f530ee62b242168ad687c306cc147813505ce0bac283820d0e12074c5258a9b10ae12c458183b9125e0f8455c4b0389620ef42858ee512612a6e0e98abf15ae0a168cd82848e132aac315870894970a3c09a820d05d60bcc30c861f034e0784419c11d08fe46d2384cadb159a3a242168708851f12a409a879d099e134c25790a322fa06cc147846f1065239678c8374906705dc254861f09460edc17582f3106607b419d88e5085f28fc105842e91cb05dc254861f09460edc173862b0c9a142c4028a60906746bc0e881f10676138439c87370eae3b547fd825d066a0d041a68f3b106602ca451c50b0c990a3e8be879d03660a3c2398465126207b471991a0851f04d417982eb036605dc254917d0f3a12bc30f84a3076e184c45181ed034603fc0d28321051e198a285c77f0efa1d5c76a850b1ff5228e8d788e50e721cec39b87570f023b547fd8e890a17142c79d46cb8d96298242dc1ed1c65215e54e8a9b07720ef2143c551160509ee2878286826b09ec09a913f12ca215c28381b3041a09ec09a8ec10c4e45e4823842d0676216c78581ed146638cc1748a770ee6228a42bc9650a0e06cc13d813522f20cec525842d1e1637d4519427b826a2b8413d8857026a2b0450f8e491e3b11b449a81ed03a638cc5714ec582ee0cca724c27b1dae215a42dca5508da249242bc135041a2b9a13dc135034e2b9209ac1b3026a215c23290390366215c2328473026a3b1413d84b1067624840f6870f0aa2234481e4857826a3b140d98e4904f60cec25886270cca19347858f5323451c3e7198a5c8b4f248452e83e1145d15ce1a58f1c885f38cc51d43e19ea63b9209ac1b308de04d213bce331591074e2ca8276826b3b140d98f7d04f612c40e9893b03da3e0456390fd085a04d20e9c4b10c4e215c42d8f950efa1e1c3c081351daa1cfc2b9842f1e7619a427084df07c20aac0eb81d30d421c3c37c85a69f2b3b947858aa4826b1dfc3be87291daa04d42444f818aa238cc57d4f7d8366083478590350aaa206a7a9c77d0f0e3b5439f8f3b09c20d040e88f5e9e3b0c6c1b84ee18b2219e22b8c79106820ccc0b485708f23189c3c84ec5836611bc4b2913d1c9306cc76b827a933b0a84434c0c51e992016326877f0e3a20142214285943a221c31385430aa22b5c1708aaf0c9a1dfc3be87450e263b54840866b050a164443483dc912b0c64762482d863243c2409ce3315ad1d8e7be8a6c8b4f0e5c209800d0b4d09ee0d9820d04f62594785913308ca141c36585550676407c56d46cb94de10b45158df5147d09ee1068763159906ce40981a71c92069c770820d04f62a645148a910a0e1b2c30f86190c3a0bac51e81b314da10b4790872b133a0ee452741b3834e)) (q (ReplayFast.packedGroup 6 0x16dc33589f7068246fc12e8f1c9edb08544d64f538f9e3c9c3a283410ece43927a1c54b1f2d37966f28f3f932e3cee19d89ac9e3b0cd41b981bd1c0d379616a89f31bca084479d8f1d13f53cee3fb80090d460c8c4fa836f06ea0d040e08f2713f2157c2fe85f7057e381a793c8c91f121f3a6f2c2d505363c9c4fd832306de0dd406481c11bc93c9e4f98f1d8aaa3e5a782c0c507ca3d3274ec5070e921d6c74e85189dcb165437c837305823cb276cc2dd06e53b5e26887ae9d9b1d1438e851d1d970bd42204ec39f520fdc22a41ab84da0994054416d837a01dc06b8f6c81bf037c0d5816c8b970fd42e5808b002e010c00c83ca905315f44144ec18b5a17da75ac50d1c393ab60bb8ebc9a4f41dc3254121824604846934ea9a0ea192274fc7450eae22dc74ed1bf0422097414a4e898b1a0b742fb4e5181160a6a725c2c106dd392670e826b1b6138762c5902e801f18b400746538c6e194a680c5891a010ef625483bc9a23129c6884a31895228c2273c0f509cd385e16d82cb016536862538da08ca711dc3294e098aba194a2e4c63b0b9219ea703c0d71f15380613283349beb19ec15c820d066a03ac0bf41f38b7207ca6f3c2470535376e6d5867b0cfa0dc41b78dd58566423a6d5c35906ae02ca6d2c1fb06e5368626084fc9b2712c47994d4f810a353a6c1c09d013e174221ac0ad015e174218ac1131aad045608a831481fb18648da40efa24e00ac07e8173086a03ba063c0c7011928ee0fa90308d6712a451d46918d661a426b1c1f51fe9350e2168440947728ec2518ff1039202ca692c3f508413476321853c9a3306a40d280e520e5045e0158173229d03be08b80ee959f2b043448ace9a2312f40844cf99b4a34748a28cf89a0316ac2c04b47839e0cca518c17514612cf67dd84a0855b0ab41598580923f2aac54d46f986823b6a0e2c2e9123d039e0e280e702391bde59e8dab1a02049c6d045a98b521be437b4b3d965234440968dda965304840918d24964338746ab8e6b1b8e3f247044385870a0f2258dc2bf0ba92c0e230845c909312a421c8175109212a451d849f079605d4782417182e2127a54dc5fd153617da549c3a1075e350a176c2ed15252bd653c846314bd2aae04e809f0ba92a9e7668e9d0cce3b2a54dc3fb08412a4e177802a94ff0fe42104a738c4e3b62131c62704c50006029800094df103c2724a6ba2f645b42388b8e9497292c534c46922ed298e3228f3e94b72ca458d4a4b975e118c5f44a4980920412521c6f10f2d07ae2558fcc83bf07ac0ef4a3b8952127251bc6511cf925962078964946b12c48ad4a33810a0692518c439093d28662078ab892cb118c757491fa1be19aa468c8d10f3d23c61a68fde914705bc19a48858b1621a6255866290af021416d8296907b11ac4b548339c0e122240bc323219d201642b87a48f7b0d043d2470f88ea24c2365c46908ea24822accde91a160e8c6f343e18a8e154457a43bd82ee128a142c41b083a41f20e9c5070ad5069e12c8fad04a905662a48c0280370a140e98285003605640d38559167a3b0c7a1913c82b302a425589650c3e184c17981590cc50a1678581a70ab2247c4428ec3167a154413bcd830c91006e05481f50956006c30986190417205c33141a78a0e02a40fa85590956069c30f82e70c26186417982eb0cc60ef440b815904160a141f0833b085a141c13b842d0a0e228c55543e19d6a0cec54d420b85e612ac30986630c3207d440b85d704161c3c17091af06560dca1dec0a90956069c3098d9284ef189c81341a78a0e15644b281a70036074c13b82859dae1b2a13bc0a91486259400d820b10d23ad40fa833b0509074e05481f503a5082e10586270bae1fbc0fa84ab067620f413b91af05c205bc1b9864d06820d343be8ed50cda12bc1de870284170cec56641d386963d7a00dc0a90fde07d41a888f106620dcc30682d30416006c13841a792ca141c05481f50ab2247c78581a703a61ef421688051bea0f8451d41d39e16416441981d306762a9a419c33b1555069e283883314a629744088a1b145e069c3654a1783ea248e1a5911890670cec4198ac8923f206c05448f181521fbc0fa84ab051e0d44198837305a617c4138870300363c9a3deca6b14de1544631869b06821ef2451c62b218921a621685551491215e80c91be9067074c566469b8b2a41e487e458f86be3f8a2b2c8130151156605484ab0d36187c17386130c320bcc175858f0aca198c0fa88171ca205644198d630a0e44442168559218a085454c862f147920ce57e8aa915b22c14283842d0c5e43120acc4ab02ee128c68c87ef03ea12ac0bb9017098612fc87a91af11ca10740ac481786a20dcc2f2867a8e13131c88945658d36163c17580a9102639443848d630152204c384881b0aca10b41f08559042a2a52384cafd1602212c56c458f8c3202a42558fcd0b1e11dc384480587c2289a34dc80521a2205c40288330d36293c2ac8215157520ce40280a910261d8a40dc3511fc5205e40280a91026297c5d38b4f17060ee440b840b07aa1c543a09081042a2b2a40bcb4f174e204c5c183b9095607d43818501089213141e683891d3e3aa41d183a11aa639ec1288eac902712f43ce4805815212ac7e684770c6e163c384c55f0ca5169e07b910c8ae30974356456597a2) (ReplayFast.packedGroup 6 0x57e0af825102c10466230860d0cba184408c842108aa0fdc20290948843197420383f921290b4626a8fe682333354230805d0232016409fc0b306420d34878410f99aa1184719811f0cba06fc2108a5b1d860b447ce85f7027e0ae415e82bf18ca327c64b810f19893b0e0df80590c1a184476180b28843197421090be9f3b047c32e82d10bee0ae415e82bf193e325c12c8cc5021e05046324cd583ee38ca210c097014a108252dc65d0bea3e7402c860d0c223bf4059840508a9077e0ef8389064232c20efd17722da118402c85430c46197486d83a507560ec466a81df14d6106c20e8389198e30840348f49002e3fac52d81bf2232440c0594a5b987603c47fa903483bf335423081df20b2296a66acccb184e335401f8f5094b7436c230805901e21834311865d0c2244cc032913d1ea246248bc845902c2318418f82390496296c64985f705f63bec660518982aa32c28bcc145196144f6230860d0c22116c0a28cb2a267016432e913d1842308c1fb8eeb016616dc881c2d10bed4166033910c83bf077c033841d184d077e86d80590cbe19740ef910309f1077e86d80f10c1a184420d8389198e30840ef82b5187640d409f84ef08b140d686d80590cbe188c32e84fb18ea132425e9001030a3bbc16889d3199217dc2d8903483bf016432f865d03de13ec7fa81df08a600e416881610bee091489941df83be02cc0e49058a2db466c8bc916d08c203c432f862308c646845778bd901f2462450251a1a2f203c432f86230aa62c045f280f9142246260f7918909f545e63119178a33711a42aa8557172d462626285011fea45ee0668422a2db45b48bbc46908ea15544ac516d8c4645b48bb91799732154c5d5517781ee45928b6c62322cf25f42a98986a2cb188c235893ea29b0c6418841bf8c1a18440e181bf08b145165c4847312b5450e3118acb12c203cc4f1496f88ca11b44b7512193c603dc4db47ad81e2197c89087aca27f11942368972a27b1834308811908b2070c0af50db81e2197c311912121b6229a02ec6130ee90166306861100b2017422d513385720a5288dc98301ee2bda88cc5b71c0d44462db85f6a21b0e24610510389923bf2873c39b08b943968e187a4a1bf162c864c50d0b013e8e0de8fa2a183070c0de86faa1730c8c80450a586aa4022469c35106dd1576852897312da252c20f838911a6154c2ae4a379d6628dc75748d392ea252c4ab8973083e0e24234847f11a51576208855d1d6542b62c8868ca15702fc36746a58d4a14ea852c3511e29428e06781fc9bab101c6ea509fa312147284dc63d09ae19f2847c555110d2d1e0e48b46a0fb10c41c25075866e0bcc0824037854200da063c4b10f3d00e601c80c6a0e7010c7ad50718c4e29f22b6c5950ad903ae87383368113162c13583350662187407580890b090c5e20386c281730a0c05c83169e2f15142cd862d1e2d419603c82b91c0d416632f81a2a08f3c9c4c5503b803a173c203867c84ab0c641138254a07336ac33e5035941a0ee44f74fd58ba23f542e94d279a4e1782817c8df1062085443346e1805e1e3a361c2bf0ba11a4e36186e083bb1a4c0ee5027890205fa80fc0d9084501fe03f8830a007026c05784229af701c40378d7a9fff080413a86d29fbf147c0ff8222801700ec0824007800e002c3c64fc987e60f9c26f430380a2014c1814fc79e92094a7dcc58d05293eb619090f08967167425986689edb0b042f04f63823605927a9c0f508853cee84f866c9c970ffc1e44df79bee249423289209c3f297c53c8467125537de239846d14a92a3e2ca8569216d26a62cd8f52932f10443fbc5dd0fe7438428b47bd8fee26a472587bd13f6265c3f989f8932f0c8c170855f151e43c432d825b0382033c6fb47f393ea1fcc16a8f3e8fe70c8c1b7834111921e646f289f28f7b392c4fa87f7132e27e42a5859b0fea1fcc4f987bd06323b6c79d8991137e0d141a18e1e8f7b27cc4cb87bd13f1265e2c68589132e27cc4fb85471eda1dfc7b14e4b8fee3eb472587f69f033e043d24f6d8e8a3db485b4e4b93f21a8c4fd8627135a27cc2a8833b132e162c53e89f68f7b189c2a88f970efa3b5479d899705aa162c1b787bd13ed26a610889f31c9627d435189fb0c4e26a484389f89353392c4fa86a313f6189c2c489f70a0e26a2725ce4b13f23eb62c68f3e9c971414316859b0f9e3c9c2a2874506823b8c3b389fb0bbe0c8c725434783760f941a349cd939a16bc2bf499d87ca06ec4ce435383ca0d4c1b6419b833619226f2c5450a0a42aa3fbcde50f0a1df43438ed50fee1a8c19189f513e63e544fc85450b3623247c085de9f2b0c8c86c47f78fee27ca7c4c2d500311fde3fb8f3e9f030d047254f7d878e12723fbcf7d13f21fdc4fd8de50efa3b543c286870efe1d1416a8f891f2a3e0270fc77d1daa1e1434385dd0f3e3c1470f4f958b2a3a727c4c2730c4e1fd43f982110a3242dc28189f704d638742d28591137e17743cf866b1c3e06ec1a18f049efb37943bf87451efa27ec2ad89f50a0a440a7c0c01913ed3df617089fb0c4e37943be8ed50efe1d5c2fe85f70b2219ac1a08f3f05c23b641b780d7064207f40de833504ba09ac8df89f68fef27ec3138de50efa3b543bf87570fee00242a189f30a8e15444fa89f905c217f42fb85910b56))) (q (q (ReplayFast.packedGroup 6 0xe3c2318ebb1cb2159c7554379a14e081a186c3a51fc2237c47f854511de16f41864207871a0e9403f80a5014201ec03c807706f2081c7dd8661217e1612103c023003e004401082070a1a44a2103c8cf120a0eec45e84b1014a025c011801100f2081c68088ff084a22341c884131d610eee03d807900ee148425286610c3616121bcc3a5071a0eec29084a906f1148605280a100f601dc59e43bb91f2229c46788bd085a2414258807900ee089419a833710ee0d04173862f1e76141c46f43a580fe00440118021003e1a8c894438d8a86194c1c643978b163f621c6c7ef06f3200c19e8866861b01ec03c9124853b186430e853680ff01fc1868867053a0da61909147014a028c03d807500f201dc3f781ed206242c41ba82d506a202a419ccfdb0b0501fe186886700fe0a7619e880280ff060403f807500f2451c859836706d20ce472a8e611b160a7413c86e086730ea403f430d8a8601e403b8eb721ed01fe04b801100fe0894034830d11be154c47f801f00f201dc19b861f0c3238cc7b8815708b50c9e04b801100d10c3631b85430caa0c3404b801102b601a2186c543012e004432c832700d104e603c807706be0ce203fc13900fe0c347bc854322a10c362a1915111dd08961758774827301fc7238543044a0c3409c852321ee23ba09cc0a3014a01e403b81390baa4164103413981460084114807b1a6201dc03c81391a6a148447390590b0d0c36186852311de150c1919160861b028c01082290046004447542258c321dd2103c0a5014601ec03c90bc827334ac2b38d3480ff01e403b8eb7040e04e403f810b11ba1dd2103c07b00f201dc10386bf0949081e86d82070a86029405180a100f601e403b8fbb0cc212a432082251fb642fc29b4225a15e1a8c418833f1005081e03d807900ee129c35f84a280ff008c008807f044a0e3209cd0db1c8e029405080230022136409c84eb071e081a112c44d0273391c011801107220e946ab407fa28e01ec03c80770a8601fc68b8d3b1a0e34f4242839680ff451c03d807500ee150c685839700fe33c4675848519e501fe2a190db228e0e5c050807b003e01e403b807f1ad604e419b811d041e187c30c890508aa12c423c88ce827301ec1848d4480ff150c86d91471c8e0de41cb8641044a14347ec853d0b160c3409c86a300fe200a1cbc0a100f6007c03c8077072e0cdc08e820f0c3e129445e439780f601dc3218309061a347430d84a50caa22f21bcce4706f20fa48a390db0a3e0eec1bc83e90a3e150c37f870d072e158c112c37907d2147c05280a30142007c03c80770c8201543808f55044a0cdc08e861f0c3a115402b8149028640c42e846ff86f20fa437f422585f20c341128d15090a34ca685c02300220e361c68d0aa1ff0de41f480548623190c18850db80f201dc1a883348623089c29e861d06211bfe37f8054a17f18743ba50a78cee451a82cc61d066d391e01180111c8d3de62a488de9ec322f47afc431094932d62c68fcc99430a64065808a932f154c4cb4c9189a23e325bdc1b11ec127f632f84790a011b2e61686cb19c101761d1805c8fa70e8c64147ad8a82158202ec05d19b11b2e1d18cd887c30f84574854b15d9139e06080bf194d10ee3a2851c84470f74877851c83bf05dc70c413f9c2e2dea02dc1df01e2016c3d6822309ce10ec36580f708d2188c8b5862308c2197c4ba89fd027e3c8c1c48cd10bce334a09fc6230fa60e0c4c58591027e188c3e9865f0c1e197417081f520ba17e427d8f5f0ab61074264906d130616042d0898493fb188c23087d312ea0e0c4c5897d0d96197c307865d130e3b343b389fd0b2216544c2857f1ac607d428083f5819a0fd421149fd8cbe17742058f228f7b031416146cb88d24592273c05b0c46139c49884751595139e273805b0c461b2c23789608d9711c4273c46100b2139c02d8623171e11d44ab44e78446016c0ef80f109ce1b2c4ad833b1242358c7a480850712308466886c70232156c82c46cb8446016c07886ca89cf016c3d684610706139a3c9ccab191631043c98c9689cf088c02d80f10c46139c4b086cb825e04c4365870f9e92358a365c1f51829139e02d81df08ea25644b18505222e3e5a1c1c65f1fc63c0c1c190a7057e06fc70344b983ea13ea1bbc26b0b49088e02d862304460ddc27380f90971139e1bb862309ce24221bbc62308da03dc07a89b68447016c8a18223067a1c3a111d14308ea24320a2c33b0d9503863de89fc80bb3344025c04b1ea1016e0ef805b00ca42fc7a8838f06fa03841bb805d0c4605142b08249047a093c28f8c7f192232846598cb503fe0a7c1f482231ef201520a2c1df00b6019485f8f51071e0df465e80e1823e094412581550472051466c8cdb195631dc64b8c6500e60fa407050bf80b6077c658825119a141661cd84228d8f0eb4665405ba21a33541c4805d023e077c311903519a21584299852d048e093428f8c9319a63204651912b0d8e016a154c2a9053e32b281ad10d1fcf0e2408c4f9d83fe3b0e14f82228233118408c811299ab0e246584a5b985a091c60e44218a0a43fa02ec05d02c307e4719415f899213ea09fc65f098a106c27c4119998e32c41d382511841043e0f98f0280bb077c66a846101e218343088059021e017408c845908b6100c0af81bf027d) (ReplayFast.packedGroup 6 0x192a087c10f22a612da3bcc4ab1e451a9620385d0896f043c57d814d095e23442cd8af31a1a0d042c8885910ba12dc4d9833f144a402457583210ef112de0fa904d06e608cc16a82cf05be093425b86a4910f089c741414d958e2bac40d8aff1c8e05342308e65110e2bf2723c10f1c8e399623b814c9cc315343518af2829b05346ccc81715f905366cc84b91036053457f8aeb0ef3189c4d9893b158e11b407a90fd1d521dfc3029114829b043c57d8779029a2bf225cc4ab09711de62a187789c1318d47044e598b3618b43b44d999b32395623c90569c8f454c57e4e1f9eda0dd26ccc4ab136607e4190837505aa404a6c5c4690d1107be0f791088be70fec489414d8aa22baa087c14d021e2bf20a6c14d1276362c23e81f9064a13fc32d85f306e905360a689b3021e2bf408f8ac7020603d423584770a170e246e3414d821e142c57e410f821e2b1c2348d98821f043c6c5911315e6153c31484a7158e2b54234814d0d11043e42e8859021e362c42c885d09fa106c20e8dab1fc5043e0fd81e9021d3756230801a9b3336645634d8b958e362c6ba84c715fa366657f908f15d5362e6ba8afd08d22b1a6bac55f0ca535162638afe9a7b289419f80a9136534ee3388ed10661348610a88b699df33bc60185a1181133be2ca859b17fd2a1e6038c0d0b26302a05ac06d009e02d467749fd87f63d3a4adc5090b4214a2472c4d302e120ce1fd90f12062035c48945698b2a15a4885479f8b0a15fc15c85d28ed32a1c2ee47278b361fda1c7c049071d1ad61298671857608a22f2cd210e8504d61dc81350ad5178e2cd91588a7f0d2c175905489130d44222c95b212507de0fb8d6a8223134484940db8a0617fc85d8580807b101c15f81cf1a7a069403b81a901ca002469d803d1e32239408890010a02036c0a9800a822319dc69e81cf1a8a069201ec03d0cba002469d8d3d03520afc33b81a5080e1114088832d1fb51116306865d0c2219dc15f8407097a0cb47ed86b5079239c423c89fd08b6036409d8374807b002469d86771a7a06940d480e501e205a403b8341080e16442578177065614fc2f286630c82178c310842b088a41f4280840b083a0c5c48d8671007a1c9c33787950e5212245324727973620cc5e0403d89b603c439386a30aa61e7c2ee87670ed21ca43c08489007a192a3cfcbd110662eba393c66f0f321a1c2a985dc8ce303c46ba8d8b0ce2150c32987270aaa2eaa393c4410e363b54393879f09122f326c5cb9710662ef2338c67114ba0cec564467181e21104390871b0e923b5428b85ff0ce135d65e78833175935ae16f83749a8b05dc3bd45e58cee101c7e990111635178e13d8fef0076178c2f280da9a7b12a4255853e9a7719dc0e78efb00ee06943f784a90ef50a36093828c9a6b36ac84d81f29a6718ec2658d318b8e19e24adc37106de375433d438f9ce20e3a32cc65912b603d407c893892b7256c0798ac4811f03240474d2b8b2a46fa68ec63b0cf9345e0d280410345345626284ff07ee117234ec69d16360cc2685c1d514dd341e072817e9a0301047804b5b8b5a17b224cc415081e2d6a0acc49902b215542a78bec82b312640ac8bf89647103c8dc8a6e94c705dc89b90970349056624c81589183162c13582988c0f1d1437386070a3122fe5e08e6f177522262c6821b1cb90c3e2d6867a85db163476340d58b623f5a01ec6290c56189c31288bf176e2c8c5e388c1111225ac08d8479044e3b7c18f909908b6298c18784c507320bb4032803d02ca0354129488988ea189c5e085ff0aaa2222287c4330732116a0b1c50f073214da01ec047007a058a679c0f501ee26b2678ccf101ea03dc4da4cf193c203cc56449d799e2275c0798abe99e303d407b89aa99d72a5453c8413149d25be4b7914499af01ec1ff908c967b0b741b74a6b8c86399250dc50d0ac1266e8a88f47046e0dba4c9c58d08451fde2a285050fed26362c590df052a16448714957811a0682490c5550a39246e2c5826b0b09244e15f9090921b030c4864037830a00da487c01d0ba610042c2490d85463dea475c52d0ac1239e004906485670dec10440558b160a6a003c0d905650016002800700a9088617d822091bf19e430a857e85670acc7c548dd871235d234cc2bd080a173a2d1c2bf0412101401180b28afb06bc1508698892f0ae4200857d0b460f2c1e68029092e346c138476184ea1d8246dc0850351233e6ab83a31d5d22f6535887788d211d4237895690ab243448784651231208e026825a82673b4c59a4131825604c40998d98901737dc70f47e38caa258a3eec7dd0fc6264c07b898c8fc703cc07a8a1a8fbb248448380f9123905c62548170882f105c6a0470da0f63712380c05b18891bfe02481068dc3335c02d8c4e8d7f0cdc0e3833083cf079c27f46599226277407b89b08cab246c4cd89b88bab084400c4521885a3cd424343bb89b21484059438d90aa1a2203fc07f0aaa214c1c690af0676208a1d2c3bb067a0e921ddc3bb0fc5148e20984e4887f10b407a843e87770cfc40543a586761f721c6c38d00fe155446d438d8aae01fa1bcc0c51ffd0c361b39146840f01d403c8fb680ff0e941c688a7040e0c3403f88f9111a233c03d8077087a3d8203fc3a5040e0c3447c838d119e01fc1bc88a700f6008c00880790892)) (q (ReplayFast.packedGroup 6 0x28c476b8fcd023a15d475f845e9e830024057900322390c9631f83249e6b15446a249a38c0a145a23dc47b0bfe18044d185169e5311b46a2432580120d5419248df8b5a3c0a412c3b910490c3e00485890b5a17d430b8fe111be15fc7ee8615061d03a607486d09e473fb46974cff8c7633fa6d8c26b1b62246a756cead07793c8630f83bc8057002421c8f7d00553c063d78d090af21dda354c0090d513b062de8eb48df702146bd46178b123b0224bd0930c1a185c1a88d1d0cfe1f2437d84a7092e1272770c63d0212039c8824edf86420db2769c0090eee405c13384389c4f38dc2ab8e269d8f3c843cb49a98a8a26a275dc6871e0a177275bc1ed06e93aae25784b89d531edc8ac84af1dc1043608681bb0d153a8623680f515c10f2624083c89d2b19047ea4e838b221da273ac40b1a4d39be28291989ccb164c2ee4e618a0a151428b4a3383e228ca72ec61f0872391e13783369c73162c8279052944f1ed47298a20933f267c19e8a2689130d448a3848883ef0c840fb4d359a6a36ac2f648c580ee231270fc65f09f137d65f98bbd172e460c5b545218772148221cc439086e00aa6eec91b0802387232ace1d0caa246a575c41d0bf11a462b0825a81bf037c3488aea9b9f3b442c04dad89d6107a6bdc26b1f6d02d609180b48adf01e42b7476b817e013c15183f10ed5359604d80af084d35461a883309a7b38e4805916299eb10c422c4b2982b2158474a4b2399e2245c07c893c95ff301c606854517f92bf65d7846717d12bee5458a950a8a2a0a579c4a7097e1282575c031017a04b40314a8799de2a1a570c6af0a2d2b5630c861d0a712b4e2609112958f2adc2828f58956f15248af466d8c5a12c43364aa5954a11c42358ac0954b24d4231893094d70e7422f4a47882617823f1c55b10b1195620083c8825304a467a40f38caa1f8c4f280f31599289600f810093fb009c00b810693af3bbc1c2845a939b086410d802a92ab275c4aa80f9126526ce4d9912101ea03cc56549b392c2246407c893e92b736b40908ddc84430a7c0ff80b90441066e2ab819a8be7035c2f943838c5a256a110c2a70441016602c83828b9703342e5493b8b122732424c0251091216642c8f148d3303644fe41638c82058a33bc5350d310c5e33b831691d30c64852482985ba3ee20c1c4011051037e0c180de86a70c6c1a948cf8b1a3972168c63d05a121760368d7a86c30d846fa46b388621aca217c553085d176e1f385da9093004c42448599eca3d2a092c1251651208e41182588fb703246e7476f829e1f6a37fceef1a223f42241c483119e0e9c1cf8d5489073a8c75083ad1aa111ee2328276885311cc2148f40864b0c64222410f8dfe043a0b8c2df03e20dd2087cd6515f6043c5708ab711d22bf4730847b064a22740b8859115aa45643b3871d0d122b1a192c47b156e23a457e8e61021e2b846b28afb08260c944d9885910ba12bc26a84df0e7a1a1c8ac85e10b220b047948dab03e2120a23dcab711d22bf4730810f15c2359457d84130ede12bc23d84df0bfe1ce43a2851715d51dbe57f8ab7021e2b840b88ad50962291a0b8cab711d22bf4730820f0c6e043c5708d6515f6104c19289b30f5e10c451883b71d7e05c422f811d063a1d7c591871903a21dbc70f48e9821e2b846b28afb08260c944d988e90efe1e143c387130d0e1cfc26f84af12762bfc2588ad50f5e0edc3af493b9aca2bec0878ae10c7a19e42c8915322b123a66b291530c9d0c961928aff0c7a043c5708d6515f6216442e8d3d06a2424c2f6909b095e13542c88e1706e60744270873d0d0e2adc8ac91531cc22bf2192cab71aca2bec49d859b15e619940878ae114d60c9456a84b111d22892535c665095e2b4c23d8afd0c5e2a9418e82eb069629aa49dcd651276083c57e862715f638dc3c2868722a6043c5708e6515f524ee0878ae11aca2bec49d873d0d0e391c57e8e611ccb456455b4e619aca398457d4e478e761e048a990fc9277043c570893b03aa359473a8afa90673a2441982ec9c4b18cc8e44e0f8b661a326b2cd65158d3736258913a9acb35947ca8afc9acb1bfc57585551a8b419c70746ff821e2b8423784711a8a2bf2192c64108620c9422f84550a3e1204230810f15c2104c37f83bf0ebe2c8c38a81870e3e110c56346ff8bae043c20f8ea1158e060478886ff1b9a03d40c3893b02863892192c641021e34f42188ae110b221741ca839b1d7e1ebc7af849d136605ec33090931c2e2b1c57f8463064a0dd41b7834d065a3fdc14b4325821e2b842098d6515fa0c94730893b0766342c6ccc7070e7935960878ae1156e104c2eb843122a63e5c3c287870e0e1a1c39f8f1f15e619046b2839508de0eca6b2c10f15c2115422f8461029213940ea893a95a712bc57f862708f523a657d810f15c22bfc209915315a511ee0878ae11b32391c49d847b15fa11bc6cc88e9021e2b8457f8d3d1d120bb42c8840b1ac9391e6cc88e9021e2b8457f8e471d120bb42c8840b0cd21e6c563873f08ce137a723c10f1a793666474855b1b32157c57e4d9995e6043c570846f1e7a1e1c39f8e0d156d23a64748aea9a8b083c49d48e995f623a4579810f15c21bcc512c6a315f923a657f85451bf6141488a8794821f043c6cc414d895623a4826410f829a043c6a244b7a0f2) (ReplayFast.packedGroup 6 0x86600a82191ca105e601380131ef63db4132817901652c3605d84a095ab0d8c84d4aa38c562a8a549c96f0a8e3a124cfcb9b08da25fa12ccb9b08ca2f6a026c2e104b6096402682bb06dd263e0e78370923f3de4762490783c20dca42cc1e9226520ce23689d88f2342ec1b791210bf91a2e19e8ff28acb0cec48343dba31a0f6a290c2dd1a6910f67c38294828b05142aa85570a9e2fb429081450aca10f42c6814500fe150c16c85f70bfa107420d8f911b562c6a2b2c5210aca05142a182d90b1a3a247d9891e8acb051421e45218a9e15540a28ae90a9e15540a2898e89e323c41b9443d8a9e155483c42d181920a5a143ca931a8e0ea474341e5820623720d9c32108f205320b1c99f228644ea0a2c1450aaa155c0b1846908de2e5c3848b8682c705142ab855520f601fc0b181b3172e2cc43158aed03ca25ec19e8e5f140645f45de41e59fde07dc6988daa836701fc2a1885882c7155c2aa81b320f605142aa816300fe150c16885b322261c2464884af09ae3bf42fd840b03ca18ac789855d170e429c5ea8b5f1762087e07b852083cb2c545978b25161a10f458f4145828a079410f90912132423c2aa855717f6163483d8b350c5603dc19e8f45140e2f043ce817711ca12a42678a332221087e0f2917703ca05142aa8f370efe1c7410f855712f62bb48a58b96843f0a1c561833d043e276a143cf370efe16343c3873f0e3a1904323807f0a863a241768833043e16442da85b708163a943f582631db21ecc25781d101ae381c7d881e909ca11fc67a8bb0843f163403f85431d1220cc88a8ea503c23b620f2c14503ca15542ab821f17f507960a281e50aaa087c2ab8469172d087e03f8543202507960a2855506420b540f2855715da0cf475b8a0283cb163403f85431d120bb489382dd0b6e3a941b981e51c0d05160a28555238905160b1814502c6453c2ab85551e6e1dfc38e821f214a288419f8689135e1594532421f869a0d3c83d85551e6e1df4377877f0e520d043c884af14e6164432086470a860a1c8b982e9043e1a2c29d8ad50a72042c1cd861b0c1e3be484e847f02d23afc7e28df5050a13c20b1d14f0aae15547f8816315d93fc62ab8555237a058e42d864100fe150c190834d05c20dd40fb88f10b6a445c1cd8163217617ec30d861d0c1e3e647a7845f213a3fc471a4145828a42fa4acc47508d225628a7c5550aae06cc1708373144e45160fa80a88a6314c426e4da59c2e3692023c043008e06a2183c25b060e095a8a1c33b133d296619d8a58a27f0c6489ec2d51f0544ee19f89b49c5344fc5c6847312bd0bde326877f0e3a1b9c71482f6a19707e4865837109f63d2c2805133898613f2894c41d08363f927c3cf87052d3a961a083651d4a29ca555caab1df5449e8ae807f0a8617ce74482ed0be62cf2892c2d9003141ee83d882d869620b2891c013011944862f98374a23b153c5f848e58862239288cc1fd06e5445e2da839b0a6d44562c885b50b6e29cc77e80b30682406a888c07f0a863bf488880b289e301fc2a185fb09e23bf40f484fca20b0d6c1ae80b2a20719742fe50f7883a106c05944f18cc213c42fa50e38cc2140285fc469214942f631384b11e2542ee33085f6a14f155456e50a58aaa2b0a84cc55515e142462aa8b9aa11f15544bf508d839e02ca83ed107080e1a32189c2eb06960c4c70c42ef867a2bc208ac2ef022941ee3238f5d02b111161aa84449ebb0d2c18c8f5ca0f32ba44ffc33d13fd41b64f9833d15b935ae0fd8d6aa0cb0754291505986423ada1a3c5dd054203141a350578642432a827c58b04d63ad442b904ea0ab3ad4827c5bf0b8223c445180b28df3164437c503b8b56417276fc1f91dbd40e625e8cf488af13bc1b943998952042421887af08fe039c22e8457073236020a6c1f50fde053425c4eab9d5634323d4c5bf0b8202ca37ac0330f5114ae2df912307fa1bd21c0c3810a55404e1908832a01703241b950018b5a17d27ffc633064612227fbc3511fdf0c8480444458c7e0c6c2224fe3a07619ea7f0c63b09113f760fb8dda9fb7198414d4fd782de385a7eac4d50165362616a87de87a739f473d83d31b1134c631e84d51a613e9e0eb8f4c83c73e9c0f180b3019a3fd27ddc0a11e8302b47a04fb9838e455a7d9c2e11a6b0d448a3901b05a234d27d5c32109113ea68a38f8b85be3e2a72ec1fb0165125e26084968013002472e456f801215ba462c0091189376e0048dda8873002421c4489801212224e6c009139917ce00485f2829b00240a6444580121112419c0091065335e0048cd69f4f002488e427b801209ea78dc0091e35035600480d49a6b002469a45a38012168a7b7c0091edd001e004800692270024489413f801204fa1ddc00907753e2e0048fa69efb002481c4f7b801245a270bc0091c2d36ae0048daa9c0f0024703416d801205b20f9c00903e53c760048f1c822f002408b40ef801203ba359c0090d6523c600488f0850b00241424bc380122f0a7bcc009224d3db6004914e9ecb00248364f6180123fda0f1c00903c53d6600490009e9f00247d44efb80123bea7a5c0091fb93d1e0048fb29e3300247d54efd80123c6276bc0091df902ce00480b290b3163442c489d89560264808801a906f1aa470e457589a2083c218883706b2441c44e86330952))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110a858c32d2161121e30284869faf09ac6d883351c9210047eb46bf8b1609ac70e86bf0f52243a6a4c0c71a9242f2853cac1214e24d28a9c5911c912ad68928f970f0a1a1c313801904d60b0455a8019058209ac7cb87850d0e189c8a884b7131a291c2cd8adea2a32b8c23d8ac8956b2ae44c684b70b362ad28a7c9f3140646045004a7b867629ea1dfcab7077d0bbe1778a069ccf166c86b43bf88de38342078e1109620f541df83b2965711ec13b862b165529ee53d847b14c128fe4968a3f14c211b473351439f2e1dfc890913ba0ce1a2a89ac46f1c19412e323917106762bd2562c1771a1244c4257861320963432012c02502fd128603b807b0941296677e84f090872ce4324877f0e8a1c74421915f20ce2964562484394ca1a244214d4b9a9614027dfcfbf06e503663bc80d9097144ce18c834b201135b60fa84ab21e5036606c8d6c82af05440ab4e5d83d23972266c4b9099a1de41fc81f506a23ea43ef4ea9882a42f2698cd311d51401e1a88ed8943b1e1c39f877f0e3a11948038d589357287419f89aaa24311a434551178546030c0d88f4ca22b0d445ad509183d242427f1c1fb01a9287e1a883731e1243047b049ad8c7a3f8a35dca1f13591a2e34586baa22711d42b2d113067a1592889c91d067e2422888c46f156143a62378f3f9e7e287e19f833d143d273e76989ce822318f40884b6588222d9286cc4cd016543562928658a18f07240594cf588ca33d285fc14908bd429e23682769d433a8423685ff04ed429608985e7090542764b483b912a5411e1fd83f90cfd40de5b68bbf07722fd280fc5c50b8602ca754cfd51ef92c9639c87671d51251e4a38b24962709dc5c4494784ee2c4a3dcc7b91ece251a42ad159218e1eda2e4c3570b9120ce42a847310653fce2c6809d059a0adc21e4e6983a20d9c81b84e094a709dc5294dc38b1a1f8a69fce691b8634fa171c2e304ad25961c4841f117a11fc4b24ee788223fca687d1351a1d392e1e185c30afd19ce3398e4b0afd3ae606a85809d6708ac11885f69d5f14142944ea7880e1e7a733c62b04ed14de11d85369197232c68f437986f2177a4b1c96308f625da681c3f7203d256e4c289870b2a262a090c95b0242340a6d7c8bd08fe399a4b2c9651d5d0b8e01f8ee705c601a269cc177095210dc1e384a2973f34e45cf8dae8cdb33c42d0866c814f11fc0534ea3813a027c2e941578072055c0d44d39975a34e45d44db59d4636d4759839f1d4d3a8e75c8eaf07423a8a715cbab0b2a2eba650ce2b04b5301665082949747261c4c1904712f92bfe6028afe8cdb19b45d1509ba2ce155c2aa897aa1333fac22f507fa1b211fa13fc63d0b8609fa602cc050a9615445f84dff8f5214ea67ac46d12ed25be2898586801b25bc0068e8496ff164c67a4afd95fa262a336c66d1712364c5bf46b391ca37fc3594fbb9672192a73bca830aa62a5271ec25b0a66094a6f1cde31cee0bec71e4f5f88be04f422a427b8c8209ec2a04da39fa229fc22e4d6d87f2108a4adc95b025a049c6d14d5b814e3d4418acd5b21320ec41d58d5482270c540898d6d20fd399e20f8389213138861968f5e9b870e8c733470d8e1a370a6add0991ab60eb47594ded9c42356c0938dec9a27073c7dd41218242344a715c52f04a525464a889730822252a2f9c5f322b937fe1e080b292a3103c20a895092cb3b3c5ba8bab12ca2f92487c90f0b011ad62ad86b49ae338ac6b881271bfd426675c8eaf075e355a848c1fb03e5354e1c48d408be742bc2f94d2d9aa634b2847c09d015a07f271fd0e9216d354e72083a31c7d00c6018802f11b9159e69b8d5d0ace354a35ac6b506dd41fe0898d5a9a970fe427d4287850e352a746c5950ed135066a08e7c817307fc05c8ec29a97352c74983a31d191abe357910a9f931db427e4fbd881e2dd26a0d1551a8135be76a8d6e831306241ee4ecd9e123ef254fc5450a0a2b823a6c74d0c952a7654e847b153d268e4d18ecc9ecf104c8ac85230f6e17847e482a303623d9a14cc07900ea0a6281ec14514f9404e2ca90d6a00f061c2914b179262119449a4b11909205dc8d7499d84ee2b02336cb13162e2c743368b108d37165434d8c63207a26742ee4e7585463e9a678cab717392c8e73a8a0092bf2c8c678895e9fe710545af4fd589ae3f527e3c2d90b1a3f1a7f8c911067a24da7e3c29505363b447e34ed3867a043a0bcc01f02f1247e8a3891e90b3129c42c499ba1aa3b4a23dc46508f52126013884881730a7c05c431d863a266a78ed1471e39298e2548a6283bb02f40ee4361815a0d822bec0c30af901761d7805c95eb3fc457a4f7ba28e3dea7f8c46908de295220cc62b1ac108062ee841904021b4a73ac14504ee277a6edc2c11ce9171e2e38dda9fbb11a423a89628abb11bc23a855c9f0316543b387951f02177a1b1c363168e347226ac5ed09aa36aa4d3c2cf06ca269a7d8c3511fc53e1e52187a49edb1f7c1a890c11a62172409f4f4583a21f7a77cc63d1fb9344603e83dc980b2fec2a38c0491e723cc80688d882eb05d46884eb783aa401c2914e8786a23472728c2b520fd381e54f84651539351e16a90569a6b07542724cf58b2a2fc22e8c3fb0ba1324656e846515852cb63158629165922260438888962b05ec58a84a10c3e2d1a58ac17b0945) (ReplayFast.packedGroup 6 0x19e0b0832105c2019c5138fad1052233c2f9834b04ce0bba033c10902c2019c2d982190b6f0cf423780e0843304240b08067064207dc41682e104321962033c32105c2150c0a280670b122a6a2d9c1090c8e058419091710b662b745788ab3135e43f4207833f0f0e288439f868522b916ce41681610212191c19082e122e207dc40e86490efe44ec10cc58d119e17cc10c82ef856a1ad20b0c16105de41ec4204419962e0d6623990a685df058418c81030212191c177841902c10bbe64887eb08fe36ea0b0c5b302c205143708551122105860b08647021216cc19e835910660b5432787850d0e16dc17789cb0032453a2dbc647021216cc0b0833d1066193c3be8ed50f0a1a1c070835906761ec42db85fb9e6a27922dbc2d50c8e042441985b70fce1f9400c869b139d16de323883323023cd48ac859b1319058608485b3103a05842db8add19222bb449b8ab3135e1fac75b8ac28b6f1544714895f1ac22b220b0c81d021216cc2db864b0f0e1cfc0b08add192224dc5599065135d05862d9835904e616dc0848161040217ea2d9c1090b66245c2a181450b1241742d58b391526130c19d868b0fba358248bc5b31083042419e80e10c8e20cc327877f0e3a21043f58d5913b521063238109067a20cc327877f01c221044d189e490830cf432787870e7e1e14383877f0e261d146a283bf139119666a2868a8b67042440e85b30a8605142c4905d0b562a4c261868b144e151c32c8d608b672074084864b0f0e1cfc2d98add192224dc5598d0b135d16ce17085b3003229f408745fb956a043a2fac9811a4224a22b9cf350d15042608485f503f215ca08ac115020d17d608491330bea289a2d9c161222616ca2fac109083341ec899841884ab0b842ad82548b673e5c89d877e88331a2c8898d4482c32b344dc8ea1128104260b08109122205120b0c555021304246a38160821316cc08488410bea106419e85fa88331fac5618937154211b420c45f586b209cc16a89c3122e0cf42fa86271d1517d619e85f49387043c10089179a6617241a884568403141c40e882b0c963b8c2ca8f2f0efe1e143ab8687040215b2488cf89144d21067c48358905725047948acc821304242db8e0b0f630cf44f08f29122d1b867c481628c2f0d4467f45cb867628fa2dbcaed159226d4750893c8b6716cc0b08d470b9616dc19e85fb0bea18a431589c28bf7244440d8a068beb192c3bf89a314fa277a2dbcaa3021e29f42db45cb9f1205822dbcf6b158516ce40d81611a8e042459c81030c8e15841c484c30b1613c43f58dca89e319243bf874520ce29f467844c385aa34bc728829480cf019c16f825a82c344840b04359a22605863458d45144d0426084854305c205147e1841b00fe1074478854305c205147e1841b0b1241742d8845682130b84084855b02c242bc1768e89083a106c2db830f81660d3c22b416182c204241ac85b3061d115e8a38e5d06e50d66084855b05c217ec2fa82e10212156c1ac8161222617ec1b984f709de2a9c420410985c2042422b90af1052233c6a38fc7098613c4848900689e342bc2c68d7f15d6106c6d5867f09de3b62261cd4705c2130c2c884f10b960dcc1a08edb1fb9172e15c81e903f615bc7b0808b080a004c2e544f189860ae42c88b3905c2192430b83411db213c40f481fb0ade3d84045840500263e6c22e46178efe1d143c2858d1db60bbc57c8e9d04d63782278c58d05c23b640f481fb01163efc00986130f61130e6a390af0b1a0b846bf8aeb083634040458013002e0e7426184f10c2e0adc7b29129039e2c0a30bced909de172e7cd8b0289e3106c5758ed109e23bb46728c53192a435437044c389ee13c222bc81b15190d662fd835108ae19fa084c4a705c204242a1807f028a162430b8fc30bee107420d85910b5616c405981e9098613ec23083590983155488e4359905629ca084c4a706b216348578d470cc6183408484c10ab60bb4671841d083613dc4788ed889830d646a384a70b9613047704109894e118481c84bd01ce04221acc35915a605841ac830f8ab60c3c420c10301e60e246e5435985c22a344208b1503f23b7c6d0835706b243da58ac4c1094e3b82359c0230d6525562898e4a8b8f0c8477c45b98c76171a04bc0971b4912862dc8bc2805712840154859830225522e5ca8d10523b4417088cf056a094c190858d13aa040c1c485cb01e631322e5ca8d0b1a275430884a710523b4417088cf056a095c2e585910572179c4688859095e127427e84011ec1172e546858d13aa184417088cf215e35fc57585cb0836129c24e8b1509de2962546cfb521d23ed41709057222526ae3a28a8c932b26ac19d833d13292a3657c833b156e2a327dacb390c921dfc89d8a2695f32adc57c45f5883a106c1d288f0861f450c51342d3861e185c2d6858905a60b942fa8f6f06b219ec7da86191e8e3c328b3c26b01121f222ccc35104ca3b648608f610b72411c6bf45978826193c2e687850f0e1a1c39f8f6722b21edc29185990b2e06c47d34b1189522c428b2c58b003223046a78075010e3f5c4788ddd0c3a1aa40b99052a2af252c72f8b52931b277c4f089dd04d626328aacf970f0e1cfc3c28687067a27cc3fc87fb1396280c4ed84651ecd268e3a289a292231fac7cb877f0e3a0cf448889db08da)) (q (ReplayFast.packedGroup 6 0x6d6853833b14aa3cd453b40fd81b207f4825801b03fa463c323810901b2412c1c4847f03c603f40da83731cfe09341258dae836b191c23f8389083e451c0fe81e103e202cc2ae85b708ba1dec2018483036a36d411e8e8f0ac11176323847f08b916de1e28eac8abb039c08e82f306651176873845d0ac2101455344f186660bcc8d740fd83fa02b40d58335066205dc073861f01f9078e327877f0aba28fa06cc10903fa036416a8f910682351c1a681e3095e34347ee864f0efe1d1427890671c222ea2278c7ef0b16221413586130c1e215c35f41e383fa036416a8f911a8e0d3408484ab03ea3e0c05587030972102c0f184610ba213c432784c30f0a0e5438383b281573e7c05581a289e32ce427844c38c82117c30d805704763a3a0f1c58b110a09ac6bd860f07ea161206cc1e3021207f400d84610972036425781fd20ae3e446c285b683c7078c16f81fd0fde0b3c6b6816f0166042406c84c3209a11e41a081fd0b6e3b6c26285910b95130e1c481e305be07f43f782cf1ada05bc05981770212036423082c103ea0c84126824b0466039c32784c50efe1c0c3a2871d08161db42e68dff098637b42fa41e383fa415c7c88f83069a0d3c1a081fd0fde07d425585b71db634342c884af0f3a1c0c2e5809f019a078c0d28f9f1ce20cb4301861b0c2a143484c45cb8e060d341a787ef11e235b47b783f7065a039c6e485868b8f07247a045b78b9620aa084c1fd1f6604222d7c3511f2104262e381fd10b616bc2c682dd0c8e22f423f81090432258c2db862b05d219243be86ef0bf60d04180810b0caa17cc1768a9b06ce034c6b846558bf6222442d858d0caa05c41238d4e8cab0d3c323847f071201a46d18d7f0b46120a2fdc58d05ba43c476c901b0bf62a6a084c5c703fa216c32388bd0b5e163416e81090be62a6c752901a821307f42d7858d158a171c42d81090ab619541a090f11db217ee2fd82470c263c8a32acf970efa3b543bf87451db619b432388bd20cd17ee2c690f11db20ccc12381911a5d171e0fe885b021216bc85782dd1f22171c7ee889d069e0d34309828505da35fc381855b1555171e16e8f910682163476d85911afe2bac20d88f0839f09ac42b410983fa16bc8578109039d16de7948b1c839f07f442d8647117a11fc2c682dd22ca09ac6bd88571536091c8188cb91fd904260b0885b0b1a0b7425581f51f220264308860d0c1e24ec0848d4f010a3462084c4ab021202cc7f28fb9039e39c453545af8b5e07f405485af03fa216c2db8fdd003516de0fe82e11f220d042d78dd51d5516ce53d82188b5f07f442d864705c2058459c85b30b5e22f42c48ac5108516be7c886f90b5d16ce4d58fdd10dd16be2c488690c1e3e442c08aeb065a35b22cbc3411e4d15ce17989cc8acb09bc7bd455d8676419c5664551882a34d22a3c5910bd9130e56b8d8b159111ee0f48fe2885342bc6bf8b3d22ba16bc0fd891283fb15540fe833d00ce084421489210e921e14325864f0c56381a214c0670422421440d881c856f156c2f941fd8aaa0adc0fe80670422130c2a3842908f5151e315864b1dc61dfc28389a313bd130e03382110986019c108847b0c563e3c325877f134627743458ec113c911ee4de847b137d130e214862b210910a640d89c6856f07f44dc82b70aa2130c4da42b783fa0adc4dc43a584fe171a15bc9a50c56019c10882b72116043a15bc06704223e3c30b89b083fb155403382111f2e10ec3bf4163802e1952084c589015a0adc75c40678212019c0b183a5144e41b413982d50b6e0d447438ec106e63fbc2578145218207f40648ff11a5e11cc21483d91406272c3fc859714010e96084816300ce289c83683a505aa3fdc5968ff108e619343c3873f06a2234c00c8373211e3c247348a1f119e173a261c54305a605120b1c067074a058c31d8fab00ce0e940b181090aba019c1d28163098616dc2d98067074a058c26182d50b9218ec0848ec106a23a1c50f867b06e612bc149859103a2193c12e877f0f0e1d5c39f91bf09c220d408744c386a23c542b943a591d20e94192416380ce04242618ff721d20c841a8848911a6447c7d68625058207440b185470c921e143c386870e7e177c2c8867f095e138479f44c380ce0424261856505aa17ec34245658aca11cc79f44c38cb2130c32c82d500ce042435a83510032234c1b9908f1e12193c50f85cf0f0e0a4c39f825d1cd21b8419e89f513f234f44fb46e195be2b8c69e810e8d6b17ec32cc5550cb1130e2a181450b16130a342c35100320dcc84789ac8bf7019c2ccc8290b32233a2dbd0af1b85151e2a3855115120f82177c46f20d909661518f5682c316242ad903a80cf058419082ef00ce150c0a28a2705aa162c504406785de019c0b0811f021216dc648915504b116de1778067021216dc19e8a271396281c16a801921fa41dc8a745b785de019c0848add15e22bb455989af1586287487e42ef80ce16cc17781090b6e0bbc084806702c2047c2b982d5067a038434285fb14251a16139862721fa1e143be86871daa1a144e887e70fca006434d8b228d0b1e1c39f87850d0e1dfc4d189e10fda1fa47b345738ae6058a177c06705de16ce0a285510dc10bbe0338647021208648b8810922a243f43bf85730e8a0b5400c910b021d0866573847b1599) (ReplayFast.packedGroup 6 0xdc470c836f05d61dd40de8f8b078a0ff42d2826d05be335c0768e3520c10aae15583f30692199c2d446399e3607c4059461b828a3b6a303ca671b2d180e25581f51f2217ee19681a48beb164423945e591e205dc51942ff8c5e0bfc5218f328ba70c8c2af85f28b9b18bc7c382fe81fb0514797406381fa2bf2018c03100c510d614f8df286c70d8c21a45cb83520694072800a81b30d4406c91668b6f414c30e891a826b141c76e81350e561cb43a087170a2e17648db45b38aa6435c870851c8acb141c28b90810a8608441768e891052233c205859104ba01f48df904907b9157619087cc82630854554412f828a192a094c07121a5049637b8131025204940978d04825304c40948cf68a8f36a469181231bb113c66e08db289c318e432b44cd87f6174a25fc6f518bd12de3b6854088e741ec76d42d185a210f222ec54d1ccd10661a08e58877f137c4418dfa86bf166c5fb435d94be03e44d0435b8ece1b0216bc2eb05b216346bd902520a609ac042835d054e3ae20f1c2eb204a078c829835b054e1afc16b86fa854f144c0b986a9139a021c460400f8a8a22dc2cd8f27001e1d0c3a282a71daa1d9c6fd85dd0bbe12d47824359853e1e3a18ec33d12310c0e45e847f0a150bf6175834b063909de235914a84d31d5422042598bca398211ec4a7097e2034579421b9602151457b42198822427a109c2eb2049081e7678fbd17c9078e175835f204900ae134802a835701e403a8296821b05cc19b41099d4e15fa015c4a9146200aa07eccf522e900362aa800c81b70b5482c40d99fae35ea049cb1708da11cc560405190ae23c2006c051012603640fe82d520b211842668351228e3db400640d981b207f4028809306761184266864710160da41d280a881b307f4028809308c21334888809300a207f406c82d520b216bc7038b170c560d6206cc1fd0126014423084cd1c0e18ac32587850d0e04240fe8461099a381c315915106a202a48a385ed074a16448ac90a6812707f402880d905aa4164327877f0126036c06387870e7e1c741a887df03560744086862b01fa455c5a2410d960e2c2c4a187bb1611036e08480510c9e1dfc3a287850d0e036483380db05aa1e1c39f81fd06a21f7c8a3901b03a207840868855036a442c5c541b5a03e3922086cb8d01fb464427040db85aa16bc0fe40d980a20424327809306761e1c39f81fd01b628b4526862b10360cec522880f01b1036e08480510126193c3bf906706761e1c39f87850d0e07f40c08a5d145e204440a82e9103629543db8a4722b2148c7b383f3021a39d2049c05103fa0424327877f0f0a1a1c04980c7153a18ac4ce91510f0e1cfc13980db21f62ab206dc71320ce1edc80a8a4722b2148c41d83f3222d031e16a85ae81270424028864f0f0e1cfc3c2868703fa024c54e91510c562674063883901b30d4405480d90582151c25b40d986a2406c3ef88d303c2407c73440c7948e148c1608f448127206c028c0d900a229a408480d90c9e1dfc02880fd04e60864049906716a1024e32787870e7e1e1434381fd03022cac5d688a911562e4458e87b70a46291c8ac8f6705d20fcc086825880a303f408480d903c601442378f970efe07f40498f970efa3b543bf8745134622648388b8b0b164594135821110ae1f3c28c80db17120d0475a88a30f51024e4d18b8c80a3078c7cb877f0e8a189c07e82d504e6042406c81fd0302031c08f832103da0db41a08d0d1db612bc2c88207096209dc0498051036a00648338b4a836b084410d85191336140c70e8b5880a31df4377877f20ce0804028805305fa21aa063cf970efa3b543bf871d04e604240fe8207060606d404980c70682343476d88c9095e12c42c882130f3a08f45a542139d6a3c045ab40c79f2e1df476a81ab04262d0c5a59153018d084e7cb877f0e3a0efc11e40939f2e1df476a87850d0e1dfc3ab86271e5e36548068d2b04261a6c04986d2847b253c3dd8b58835705dc2548ead1d8a08f419a8a330c3e06ac66b9016877f3e5c3bf916504d636c41088335076e181c0bb8d8d01ee25220dacf970efa3b5431384b30f0e1cfc3c286870efe1c4c0c09067082646043db8523036a42f425781d10f42227c004888e8607189c08481fd06060d0468684af096209de13b879d17010c0e0848f970efa3b543bf862703fa419c1818a7d17490c0e1358e49066a16440bb80c71701081e7cb877d0dde3b543bf87450c4e09cc0fe894705d20c0c1df845d0b16081c8b2826b083208441a080db0a3111767cb877d1daa1e14343862704ee225c34d8b8a88333e5c3bf87450c4e162c8b2826b1c92084442b83350f9e05bc3d48b12877f419c5c642018f0e1cfc3c286870efe1c4c80a8f66836b3cd4523901522b21edc29181b50f71078e31380fd04e6042406c81fd22a2078c100810f22ca084484341e381fa0b5482c81fc836b0a8c25a8fa681fb03642d980fd06823434257810901b207f40da81ed06d202a400483bf0676412c31381e30962294a1dfd04b0c4e0efc4ce400982ee12a480b8d170011078e13b8a54836b0d0468684af0c4e04240fe8419036a12c40548f0114a60cec0f141178aca045a1dfcf970f0e1cfc3c287070efe1c4c3a283bf155e3aa455c44198c4e191c405833b083108f60bb84a909e1078e4998f29157d))) (q (q (ReplayFast.packedGroup 6 0x3d242e544d5881e06260c48a6e894309941a6833489372bb424d8ac908d2351224dc55515d9120e81e810e87c30d0489641018b2a40b2020c04101ca065408043778d4624e21b1c6290e9a14a21a3c02100f2004403d821d0b16161210dc3e104350aae0438296841b08347018a550ba60b5419186a3170e234c155420d971e08340068b86841b2e3c7018a5506ee20b45c5907b05f2224c44b8b8d041a2e447cb80fd0b2a1e1446884730d0e0d1a106ce0314aa2264346835520fa18fc560833d13b20bac1068fb106c604fa0c9c4a903250aae5c48b911126225c5c6859b0a8a380c52a8483171e00342398e451e863cb415581bb0f0a0a7c75d4483971215142cd862d21720c8c16a8341135208441bc80191715113e2558066888f13547c6408f8c52023a212cabd02fd10262778a7e880f0fdc1fe8fd110d2022a1fec9931eb50b26164857d0db50ad615a809900710eae20380b28717038c5244381889e111c1c04269871238ea0e7cc550cc5073618c8cbc832705dc71c402b8b160a6c7bb80870055063e57b818f071506461a882dd05da3a241fd88f1163603346bd418f83220d441d5818f0b1a23bc0c982ed1d120fec47881cf1635064e0c985910a860eac0c78ba115ee216c4c18bef08d6169c10881cc8327150c1d5818f17422fbc42d8983223611ac57086af0a0638745ff41918756063c2c68b3d1db2064c7448247119e102450581911ace3fb20c9c2690756063c16e819317fe09ac1e6c5b11e39064e134818f07563b6416e8af711de158c1c583fb1f22078425088e70d3a0cd4309819284d3063c1d58b3d0b1a0b7417685f90a86091c2c88bef039b4494414857117fd063e57b818f071505e60bc80b302fe3802044c58b04d639246d880890936100475181b59de210f20c7c3fd18060eac15e81b5013a02c413282cb066a3e440bb8b71084a2f7c5e28413039a07b40c781911306039c7db829317fe0f341b783b91bf209146e881231ad107361fe83ab036a0b2c1b941b587fa300c1d581b5015e05bc1998269066a18645ef8d6504d610542e7867b07560ff40b7833504d60af4768826917be0ccc30f8b37180e2a1c7278e9b05f637f40e690171d9212c45e241b587fa0eac0da848317fe162c812826b0c3a243a241c1b5090613fc60383fd18060eac4778bdf0fb22f142548ec502ee187c5199017099e02ca27fc3fd0daa0eaa0dac3fd075623bc09f809f036a26b2241c3fd07560edc6d88ead17fe2f141dc8b7087fb0ff45f74409867a2bda1fec351069a0eac47783fd0b1609ac487861d066e0a9c1c58af687fb300c1a88c07057a2cdc317834115ee0ba45ff8cef0a0e1e943ca87570ee6074c2158b71076e2bdc19e83b914160ef45e243798f4a1e6434388f521ca0de474643ab95160cec57b438d871a364a1cfc3190f99064e0548ed90326346a15ec64522660af21c5c33d14150af6076889484d33e440fa84ab1a2e069406586d5011909067ec87a883cf007415e8ed1121d023e318862d1681008e1c484ff03f613fc27c86610956023c033824100460c5485284050bd2244c123836e804700440118d5b07160824852408f811e079c2af84f90cc217f411f865a848309046bb41e784d2079c047821109f2129c255866109fe160c1cf8a0f1a860cf44f7439f8e421d2428e85430bfa0b74303426983ce023c10884f9094e2b64565839f085a11041348721021e1d242d58ab715ed079e0f38aee873f13e4255858309fd079e27c84ab02db0cf4502408f82da17a432984f9095613fc0b682d9011e17a41c484a71b6a101477783fd1dfa079c08189b31b96371c1d58dc482db0e2427c84ab0cc213fc2fe855f0aee0e7c718840909060ad40a5829b1e1e05b46e345778bfa157c1c48577214a08244fe8dc50b0707e44d9457784a239f21cfc4f90cc217f42af8389073e102424182511cf1102627c86610bfa12ac27f8209002e3f0427c8661053613e4255860687fb004400f8803111a219c453810701f21c321e2c3f92119086e10d8aee855718a4737899082af41ec006415185c20b3c16f8321055615dc032824f046a0f142d48151080e10242dc8e9482a30b8416f8321055615dc12783c50bb215dc17082df06420aac032824f078a0b541fe815103da055c33084ab06e202a4196858282a307b42ec815112ad17661c48db48b53008c86e838b02a236d22bbc3c506420b8416f8d5305570aac8268ef285573d2c3f782aa878b0da41e2403d9df601d401e44099fa642821e2c1ed0642100c1e243fd83da0c8403d83ff078b263c7c5435d967e0034598431381da02a2155c0a508490a1e003840709f903b61a5831901da0a1c82686451f8a0c4a143c31906960dc418c8f5d105a0d2c17e9185050e056420f836f046e081c7494287905a107c15581ed05fa11fc17582ab03da169417e834b105a3d7418c80ed1c32461413681f1118a417c143840502de15bc2bb819319fa43b2143c2870812114443b8b28850f114c1b78237046a0a1a155c31906960aac1b7434996e22dd46fd8b7885570bac70c834b124646547d1416d86ba28a2076c5a505d61dd4192882d030615e418c826d1c320d2c2b1837106de05b416f8cd701da0c641a5836f06e2386417c8193230a198c11b8cbf197632dc6578cbd0bb20aaa076c34b0632) (ReplayFast.packedGroup 6 0x10e3bf8729007a01bc039882d001a010c4594467807a236431f88f28177124405d42058efe00f4102800d08ce122c29f82730f4e01ac46b835101b209ac8b38335032e16c229fc77f08ce122c01e800d0efa3b54389807300da21c446b88e30c5609ac2ba853f068206344619005110114fe33588c90a7d15d63fd833d10a114fe2c890df0725122e01e800d0eae01cc038905122c640741c985910d2a238a233c03d001a208419d803d001a2142102c77f0eae0814806872900de01cc23380ed03be22e47fc88a088cf1dfc1028757201a03b43e342058efe1d5c07688d7040a407485688e2840b00f4039807110c61a320f5d0b70ffa403207ac0f70419010e7fc889a807b010c01e81eb008600f48a4847d08c20814233868306ee1f847e680f5094e410c4224467a29211f4230862307b2275423387ab1d2e1efa233c0f720860cf43f842059d3220fa0f5c3d903d500f601e8707100100f6021806b040a1d0c01e88f7110a183c1ebcddd00a3162c1358050807b1d0c1028341008612ac0fa807300e20d441a7834b069a240c43a862f122a23f468d858d05ba184c2bb8285010a442401e85f8840b21940218f9105aa1caa0c6c8850c264092021c043031a08141eb87d508ce0d44432833d231e2002233c043031a0814432807300de010c0c68205117622947fc872f0f36240c23383d70faa14fc43a862f0cd216446c98341067a20040f6872b1c923b6447b900f11f9119e021818d040a22ec25784b10e16240a1ebc043031a081445d8865114a03dc2339042840b08141eb807300de15d42459045095e18dc84988aa8aeb01cc036872d0e2e408c43d43d780e601bc8a484611b0d0816107914908c221143df889101ee21f4039806d07ad063602188cd115e4524230820f0aea08343e180f72085010e021818d0c4608141ec9131041e1eaa102c33d03ab083c1bb418da2921184311806f00da08141ec91310df61c9c0ea80f5031a1ae438f8f528e4f01cc03687e10fce03dc1ebc40f088646341eb46fb8df615d2102c623107e0f6419e91310fd9010e02188f70e0e200425488cd022201bc03980a902ee1284519820511fa346c586861318d62d1c1ff83ba840b240c393888a80872194383880100d634e40bb833b105e09ac8b2905310ba010c7bc40cb82ee12a4035806f00e601b403886631a12184c6338c6b185e0ffc2f28205019603342fc474390ca1cae19d882e8e4f01cc036807120b64012383c33d10c91bee19e87f48df3019c108863f0da51b0600682730c730c6436041a7920e18e2074c0e701d1013608f804d20fe0e248a488bd1cfd013608f86f91ad640c441682e11ae6231c79c855f009a18640d38ef7002a34ea37cc11f105a28ec08186550d670e246db433988fe22f465c40a38022289203cc07900f6028c05283388b9728cc25086b28a8f343c2a345c58c7a1222168c58d05ba0b448ae44478b96274a188c35506320c4213fc27f0c7a3df422385c51fa91bde0068e848deb312c331419d833a0dd21d5c1c30755179647883328aa3070c851447188e2154209fc4a9027e1e7426785e481d30cdc074833483430a6c8588292823b039c7b9811d22460682377c7190ebd1b866f78d5d024e388a36dcdd71a3e048c6d345a982ee16a2369c10f028a42da279d07b0c9508662a98218804713cc01145b9a22a02a22b1c7750b7103f62b180fc8253014c09446c181da461a204c0d708111afe2c490008d77126c58046b5a17e11fa357c0330d5519ce30a8672812f026c04b413f91ca1e742678177094204fa346d07b1f2d14fe18d853e8d0b15d4572864915c62b74416800c8aeb192457185d30ae91926342864905fa2b92324cadd0c921a1656e800d15ca175c10785531562104420f8389154a28da2bac68515c61abc56f854d0d1a2b941918add0a0a1ad41bb86bb08c2083428b874b0e462b3c2218cf3156210442ba872715cd1aee34688c715c91ad6346820f15c91a1634285890d1a2b94426869c8d5f1a343518ae48d3b188c331855f05c20c8c3c8468d8d762b74189800c8d0b02a435d46498d0a19245734685909a0c92336c507132d196e6dc86511ba519662cd854b1e59195e4958a2901ee297a32ac9b303fa1faa2ecc4110bb104c60988a3c8ca70cec49546458c8a24aa31ac6351231191619d83768c6b0cf41bbc93706ee135649b8645127e24bc26a893d071210442a98635154a107c51b4635926e191449f8477126e191449f8941125e135449e84110e4e194a26ac92f0c6a135449c4635926e191449f86350c8a472449f44d5926e24c455b874b0e321c8c39f8655126a2a9448584d51c1a1a241db8909095e1ebc4994655926e19146ba893e86ef19141bb893e8ca7382449c4645801a191448e864911d22502324c63f021e051483846458c8e09cc322437786ee18cc2a48649125e2adc1918f2b0e8a118459290cf12691926712893c8c8b24fc0068f0b127e18fe076800c8bf7103c2ecc3dd21de2ada2e7c07d1af5172e19e8aba89eb42744c2402389ea13a401185f887170d3c1b9413d827a0e2a2dcc8f1066116c63318613066104c60988b328b533c8419b43798b2a0de22c1c33d01c115f6267879c8aef17ec14b45718f523ad20f2c9b303c9007e00f80b287fb069468b80cd07f914a601c85ca89ff)) (q (ReplayFast.packedGroup 6 0x289a053c1390649025e144800d144e029c69985c906a23a1c8a3809721b1029e1a88289001a17240a886471a3a289c1888315228e0b541b985511e9e029a18ac289001a3fbc5134311851200345138fef051200345138151228e18ec33d85bd1e2a19dc68e84530b920b541b985511e9e1124287831520de095a144c151220e0d544438453062108be24d89af06ee11c4342415182a2019c1238fe082a3191c2b081510632091c0068599144d0546323856105c2234a0a6c15120b104be7d483728237465c80f4115825e072476b4107803e3eea049c46f08c62e0a031c59b0a8a141417c801f06c6391432c8f8f08e61e1421a87530d0e1a9c2938f1f07c603141ec403b88de083200fc4f30c52007c01d811b00c6024c1aa8887088a135c19d88268127007c29f4063803e41ec3278f970c8e23a4525403b803e41ec3278f970c8e018c049833b11d2202a00fd07b1f2e163c3278fdd20f6193c23084f30c4a07e418d811b029a43347b18d1500760454144822f046a034c1a9801f020d08be7b18501045e113a29fd07b0c9e3e5c53444d7a0f645bc32744258c7a1c2c8618351022202a41b084d702fe26ec21242c98c1e1eb201ec03d0591003e01e800e8a3700f43574503807a1a6a27ac03d0ed5138e01e857a89c300f44864491807a1aaa247c03d1e09122e01e85da88cf00f47d241db807a076a000c03d00010fe601e869e87b700f489743d9807a1ffa1c9c03d0d41025601e8094870f00f43c64381807a1e0a18ec03d1e99057667c815d00850b3620a8a18833b0b748ae819d1fda32d419c42afa192063a144c2bb055e0db213cc6651ffe07aa12ad0c10fbd08162dd82cd0bed01b61a8806d1d8202220f5c1eb17a2083c12a41eb84aa07ac102885b179e09e42d28f5d01da0a22102c20515b50a2612e8bc71a7a2f2a12acb8512d609545e88289179e013418c827885132b6c12a8bd103d6155c327833d0efe27c41448bb721f62f02144c1f5124609e60068bc084ab25ac5e0863715b607ac5c2914b23921a8c3908bcf1bca2f1a0f5cbc103d620f45c241eb83d6118418f825509c22f4212ac469170907ae0f5800d17a1081619e89f083d711848a441dd83ba09f41418c9a83bb31ec13c8c7c831b46bc081418586fe0e1c2a04035825a061401a8b7a82f326cc83d8654827f19fc00384fc825f0fe486340d987ee0e02065c34f02de0e2c0d181a5212e0cd2039c6bb1756032c02180f700e5032e23c84b880e712e435d8073167e0ba45d584610e06102c40d8813181a2f34317842d0f662dd4390871b06761c5c3408a9507aa46dc28183b712363022039c34b03ea0dcc35d833b05aa2a52038d14702f101be5088a0d0b2a2852021c377063a01bc1db804309ea10c41de406f8c8a01c44c3806f04ba010c4c2897d1ff61d643a0856512a501c6021898500de097403887590e82217c4be4071808626147fd897c80df19144b083770fae01bc10882d5052601f419e82f5123204fc038406f8c8a010c4c2897d0a0e0b5403789530b1a0a5c03e851a80df2584021898512fa141c1bb806f06a2354419a861902d219ec19e859112321dc40bb896880df16944a2898700862614283806f12ea0ddc4c5895b0c5e1f648808969067a12bc3bb891880df18d4005c06f01e207d42558953008626144b0800b00fa06940b4807312d2350c792918280e701bc7388043097a3f147cc8702801701bc738873312c203c40fa818109b6010c0388849235a002c0828d7d19da00b40ee407192a6010c4b484f507b6350a037c4ab03ea068c0b48d6300fa254c0218985226e25a427a896120d6460a021c97d0086262c1bb87d706760cf4495891900db0d4406c826b0f92392404283350392407a021c3770086162c3294043807a1994021898706ee1f5c3e8833b067a24ac48c826b22ca215c108806b031e2e8c1a0818d001e25d2035c26b20a9010e1bb865300d614340c782dd12a625f402189750b9e17ea035c95312fa010c4ba8161031e242c1db891a8087010c4b48377067a204c48c404381da237c4c58377128a18bc1748161031e25f4563842d12c100f601e804300de051403580711cb621c2035c03d00de0514035806d008600340f5868d00e623ea037c03d0c7e01b4021803d00de238c1028f9680df4454036406b80da00f4035806f001a032c471812f0b1209543f18392825f00f4037800d10e218ac021812e84ab00f4037800d092221c2065c06d007a010c0658f96840b05842a7839280df01bc03840739c1e0812038c03d00861a3483d806d11c6383c144406f842200f4021806d04aa0812036c06d007a010c46c800d0d1a2404035832480db00f4021903f007a18a41c986270c561804036806f00e601c41ec886d10f23a1c1a884af0bda123c2c885bd028a46a443943d987b200f2036c03d08ce0034036848b11b1124631580430a9e192a245c03d08ce00340218111007a467c4714467808600f483d864b07b318a47ae83928513192c3148392840b26441c9406d905a00f4006804310e218ac03680cb8a8605142a7858920760e4a036c64b0079010e3bf8757040a119c021875700da403401e800d03be18fc3e3406d80d601bc039806d00e2214419e87fb095205dc1ec8663185e3424065861318d6319c1ff8d391d8a138c47882891a9d) (ReplayFast.packedGroup 6 0xdd2019c623006500763118147003a00ce27b80d7028611fa00ec147006602f460b8c1f000e306c00e851f182a06bc1258c190172138c60783df019a0fd42138c2509d60fac615424b985a08fe11d8c1c844f188c11f40338066051c05e80070c46096c113823f89ee3bfa019c1470066089c06bc0d71dea13dc21383f70819089e00383728437188c23f81e989d61032019c1470c4600cc228847f09ee13ac00e851f000e335411d8389198e33046518c75199e324c15080bf035e0fbc002403383d200cc0a3801d017a001c08f8149028638f46508389196633046518cd318ea06bc27a41e9817a0e246404147828e40d40e6c3891999051e05e81470333321c640837b0e661c020a3c01d028e14cc1fb851f08460e240668183031b001c651418b988e02e446e4183992602e461d415f8c4642ac669847508d638ac5d34147985a338c096c65f0cba03047a88049006f016c0e7401d806e107c0968c2d198a339c00e8ce3074e03047758cd8803b001c6558c2d017a322c15084f718ee00746c0845119b631941f58380803b30b405e8c8b19b200740834037825a00dc668412d8c46158201bc6231dd6158405e8c8b198a336477a801d985a00cc0038cab0542197c32e8c77035e00741f48cdb1ffa0df46208733006e073a00ecc2d000e32ac05f8491074e007205ec38919aa091c09680bc827b11e420f412d99aa091c3118c2119a2030466684510642318484d847f024e13dc63a41098c4623aa083c05f017903061d88cd0817b334402bccc70752308200ec65f0cba30b463b8ce3025a049c0e7813d18c9001e3068613000e00748a6834b000d007600382270039001e00e82e1059e0b7c10d8007046608dc60e8cbd00fe063402b8fa12006060a02bc60f0c1a19741cd852b1966015c1d185d1196d001e10d82cf003a183c30680bd014a02bc1cd80070a7a09340c540bd8c2602f43ba8f8a817b007410d82e1014202f408f8321020e359465b80c1030502f6050821b05be0b3c0af814709b607a408480bd0486093463f8c1d039a0dc463981811fca12fa05ec21b003a183c3068c2d0a7a32f464b8c7708a20d9405e8c65033233120a3c623067222f40a3415f84360b84311815f1aca22f423f8cdf075e30a20afc2e10cbe07a4264815e846b1b6c610812d1899086e16f801d0c1e183431182350496093c29e821b0f1607343878338843701947a88cb0839b197c311865d020609fa0c6c60d1a610306121851f183a09a463f80c107461b3c659868f0a5a3da48958cbe830732f465b83af1839057e80184fc828f11fc1268ce2800f183c3068007096d007631182e10ac20072084c65f037e057a071ce850d8237da00ec2e10c460074071821b05aa0cec57d40e3803a197c311865d197a0d941b58cc518ee0b5418c823f0466092c1908131192e30b402182fb025a31940e780e301ce0632083c65f08f2432a00ec109039a0b8400e8109012e0b045f681070f0a1a1c0a38bd3148e2d9a0a3c01d02122ba44ff809717e2189c5c98ae908d2338c23c89791cbe204c5dc410985c203463118158803b153c307809705c2007432e82ad121e03440c18ce9059a08cc65e40d1812e0b84307865d003a0ab4306861102121e7c2bf84cd080a103422a86cb19a200fc0a380d0859b325c2928d8119b107360e6800c85130a242d0859317f500761708097028a00746748b9f05a60c0c0878beb18020b347cb4303812e0c0c5bf8bec8607051418142d3828a025c16985a10b262fec181c00d003e1dfc178c74522150b4e0a28097021e0a24006801f059b268c3bf428986be2fca13fc6550de908fe645823f1979087e1c48cd0843b1b2c7748cd0831730740c4ccb7074632ca0c3c40f030e110c390871d0e2e1ce40c44187881e061c0c58a6f20c60f720fcc62d06f106ae042808704260bac88290531bba05cc35441a58422019a0bfc2cd0d0904fe2ca813e82a33d243c58ff4827f1d643cb880480a301442868ddc82230bc4723403b88d200ea053c0110fbd008630a8619004101c605486068043409433a8e1c8023025c7ff8351002207b47f7860680230d448a380a7092e07d40fd8011212619ec1b083aa8023029c0fa8fff012e125c008835103f6430430c8f0d1a0e05fc009802701160f3c4d9802100e2411c1c8870d088d029e7ff8097014e040c4d98302814f00442128fff012e14844b240118c2e0042010c0970c0d00460088323012e0d9c186827f16b607c40368606802300440538021012e010c0268560814f18cc2444021841e00440fc85610b5a162484a8351208e357a008c01111d20b542c581ab20120d5c41180cf04fd004646980a722c2025c16f80111c5a40bc13f401182220084008821c82230b7c13f40a7a2c20b4c0ac409795aa04fc04b80a70152025c1a89147232e09fa053c13f014e003404b811106a205440a28d8903a207b437b863d0cfa12bc6a6868517622d7c4b68bd5043e08320a8c0970222162c0d2815106e6385c2e189550cf619cc33f41a5812e07c48a3901f0bd9054603b80752152069209fc09703ea12ac0658097025f0d440fa84ab0fde3e4409784cb027d025e0888097051205441a891670c7a0d847d8425594060cf424d415185120544102c2ed05ba3a242c6820506a23c743ef825511cd0a260538139801a)))) (q (q (q (ReplayFast.packedGroup 6 0xe9c23080270006001c306865d0c2200cc22d8031006b440c2fc82b30d8d00c6306802908c2188c3088027221a0e9c019845b22e222f41d8812d08123f440b280cd067600c457a403380b6188c45e8453189e04ec6594031800e19746f34029a21a00a40e68449004d00a61c48033020e009c00180070c4600c46518cc7081213ac2f38c7508fe334c226811f05460fc463081db196203740a98c4c804f18343088029004e1152019c1191999009e01980290286335488680270006197c1fb803d09b613ec1c48035008a197c27d860d0c22116402d8141189a39c43e04045871200d42f380bf009e339415183f306ce330c0dd86670e62025201ec02907123354666860d0c46184445e805b08b204ec626403581823332019c389031900a61c4802719aa050c8868003044e31d430686230c2200a435a847f1fa2054c0668c4d006a30ea014c4db005200cc1f983eb19a633246c085ab1d7d00ce1138c7509b600a42288c61024e106c20e80071946013c2eb865f0c4618440198cd30bce334403f803d19820afc05981c7093e31a437f8cc9090a037c6268153008615544b3403388a2318409381b1000e328c05f865d0b220a8c2fb851b048e3202014c22718ea06c40038ca3017e013c0838cc70bce0fbc66984e105461b8c1c987350052318410d812702a61374626402998ea06c432f8623029212ec3338cc11f3e0c2405586551899009e01380290006001c32e85f9220600cc1c48ccd08a200c2019c40d05663182018ccc719960e8c6104027800e000c32e85f92206042c2068209002e009c1598ccb1842328c66783e5037200c40008c93047632c2018c11f0246041462640298052000c613803100b63142018c65f08c213e4003865d0bf2440c30686230c2222f436382b31ebd00a61d6910c803b262407b8bac800700c400e80070c4600a460c8c210006095c60b85610a3e02e47fe8c0e800700a46108003184e41bc1bd8c230742296a014c003005200740198389192500ce1d1803300ba091c658804b196500ce018829f075a007400180070c46095c2b0803300ae3204643837b008a0acc22484510e6630cc6468c8918b231141f381b9016900ce28f829f07460eb400384e71f3a3d541c48cc7199a14b42288cd3089231841f383f9199d00c600e8003000e188c6538c1b191e139c018868f1ed20e8c1d78ca3194a32ac02582b30ac231f41548fde8063001c65183ad074632a4652837b008a1ccc624803108a2048c62e401d800600cc311801d00b205646704059847632da00ec03300b201d400e80bd06323b4205ec23b01a201260038cab191609d464f401d80ea08ec02c8007009200cc00e8ed1060e0c2c1d780070006013c6558cc518ca06dc245821d19d1007603a823b00b2001c001804909ce00cc32e8295003a32ac6458c9f0d9608746c08ce904c2336a00ec623003a2bea03ac059000e00cc311869080b30124118805c806700cc02c8533043d0166001804900661b2c11d818880af1f4c6424049849600ce8868003075e00a61c48cca803b183c32e809720f605140f38dce8007000c2a180bd000e096c19080030c46056405e80070a86095c00e841f0712044c1fb8535084600a40bc810318990076001807f0a8602f4003862302b200cc12d8257003a0e2402b83f70a6a04f484d847f06e608d408188f10053001c30786230cba03346a786030b0200140a28e76803b001c228814900ae0dcc78886d0800b001c0ee8c39186609d461b4003a21a02f4001801d0332188c0018005000e158428f801d0a6600a402c8f51008a012402d818b189101660018623000a158428f801d0a5a14cc014841f0c1e19740c68c9303063e7403a83f51ed215fc347805902bd00a61fb80071952325405c917b187d00767f381cc800b30b4671812d1fcd000e06b801d017a001c31180030ac20c1c12b867100523ebc7f58106800700140d780d7006602f4003851f02120dd40198007028e08ec228800318fa31c46568c8f18ba0fcc15483808007013c05f81e918da323463c8c5903620fcc27083db024e000a0f4c1e907e60fac64c8cdd01720fd462141e9817e07a46378c570372119a0f4c0bf0362119c64c8c5b05460e02084c0071956322c63b899919d2114415183f307023192002c005035e007406b80bd000e0fec7e58ca102120c1c11f410987f63f2c32e82bf0ba23f6428f84af0066001c32f860d0c461844084852f0d6a094c0f481491eea3f9405580cd0caa31240c58c44800b06bc257801d017a001c30686230cf20014183856102123284129c31f0612086a002c1af095e183433c80d7017a001c311823f0ac204242978ca1000a0e246514005895e184430686230d6a125c33c85bd0a3e00cc23080bf04a631b46418c7903620fbc14f800484a702fc257860d0cf20fec04b917b000e197414d8253050630d46188c3d053e07fc0d883ef070d094e3118a91152a29b452f884b150508fe1fd800704ae08fc1c48106847f14d43e58029073906be6d68142828f1834311823b0591050e1c48cce81af00cc05e8c2d182a035c2758c2b047e06c43118c2d0ac2147c05e8c17000e306c60c80b909c6303c1f583f51849035e60a86230ac2147c60b8007183611fc08f80d7182606b411f82531832054c7ce8c110a621b3206bc0070292) (ReplayFast.packedGroup 6 0x2884027833f015226ba027c16115d23cf43bf871d00ae394a01dc2e1001a016c01d816115d23cf43bf87870e3a1cfc02b805d0d0a2b0c5598a6f1ab2074471987ea8077025c0068af1028a3e5c3bf877d1daa013c34282e100b6025c578805900762aca027c145009d016e23a846f06ee415c342403b800226bc2c6871d00b600144ea8ac30076061c342404f8002025c0068af11f2e1dfc38e858d13aa013a02ec0010b1a2754002800d00b7362c561405980020b742c68d492262001202bc0010b1244c4027cac31b16001602b800522920164191907f0712013a02cc20f0009013e02b804f083e39f420784111765015e40b8004809f00148a48477009e3e54002404f800a2d0c5a9841f0932083c1918aaf129203dc025cdb900930e3c73e40458b2a043a01fc001013100f60d588c0806f0d042fa4029860a0f72002c029000a22d4112800c800b00a401f8037000a44cc00640058052025c0f5803d028a3e5c3be8ed50f0a1a1c01f803705aa09cc3138005116222fc5dd8edb06823e445d88b7d08ca140c5de80451ac100f6000803f006e0b54014809703d6001431f80ed110a459458f8ad117722ec41088b55007a3e5c3bf87850dce1a1c73680450bc62ef2022cad10092001201ec63f177209ac2c585430a962ef42fb82ed03220f3201bc029006e18fc5324037805200dc175803c807f00a401f800100523d7400680451776051458f88b1012e07ac002827305aa012c132805710d2013c5de8d1b10b6156c15b90bb0dee16d475281a6809f3e5c3be8ed50f0a1a1c313804e80af09cc014809703d63e5c3be8ed50f0a1a1c458862700ad012e1398029012e07ac7cb877d1daa1e14343877f0dce22c4313804b00af16345de804f8f4a03f48bf91a5068a0d0c247404b8002001416a8b5515a221a414a8bb1042246047368bbd0093216c4b380f716f90116002904f005200fe7ae803d801a299201bc029012e07ac0028145228a3e5c3bf877d12461d5c76a800d177240845dd40358c4e3e5c3be8ed509661e1c39f846f082a17ac3798d2709ca167c25a80c3063900c61908f83029a376c0f7402980522efc0188b5d179a10442a982110ec6001401a81eb0ad245945e440358ec600ce16a80a680630004002876304222efc16c858d053601f45ae80310ab6063c2fd8099176900c600082d90b1a0a6c0428099153500a65ae8bbf0ec600a45e68553082208642d98223058201f46bd8bc90b2a029c0f5402980022efc3b18ad9000a02645da8b830126169c42d8042804f078472640158b22166c1574007a1f21102002c007067a2b44003833d000a2b6400a842f15ae45242308abf20ce1ce4013847d10b2040c1c48dcb0ca236da013c68508e2075200ac007067a001456c8995067a211c2c6869c800b00140fe4007932a001c4f789e7002a1a8c4f4401584f207ac2e990b913da0d0412c4007800e07f44f3400785fa27bc002c01f0efa3b543bf875705d600144f380970c7e07ac4f590211eba27a2002c01f0efe1d1419e86f915a1000e06281d709c900060028cd50002000c003865d04a217da002ccd500060004307860d0c46001410f8159047214e2002c00107120944658400380023354001814f02b6001402d81cc800b0e246264003800a000c66a8001000e197c311865d048a3d2427f829b136600a40f28c4518920a0c1288239189a073c1718e76800b000c66a8001000e197c311865d019e0554122814b00d20c9c7a48015007e094414d8c4d0cae26cc0028f7f057209c40de80d50482056410f400399aa0004003865f0cba025c00181d102aa0914013803302963d24128829b188232ac64581cf050600c2019c0970002017c83d815722ee2e6c4bf8af1166a03dc09b86b10f11009e2c88cd5004e29cc0008003048a055406780691e92004c016803f04a208e40198f71001a00d42a78c81000e328c64981ff1d861b243628216806b001c6208cab1916325c1108c648067001c17c907b0f25009e0138cd50002000c0aa865f0cba11848bb80331c3e1dbc1288036806711840138cd50002000c1228155000e183432e861101c606fc22a829b052a101415c8f60804f33540008003048a05540678591000e188c32e84af038615bc14a802704c623440718543028a13bc2fe824102b1009e003865d19aa00040018245019e070c2b7829502aa025c013899f02ae00cc12880488067025c496846d14c1009e003865d19aa00040018245019e070c2b78295012e009c6548c87193a09d41288a8502ae338a013ccd5000613b40134031925a298407b8a2a800700c400184af012e164402d803304c6155c0a28555098216ac5fd40338062016c00184af012e33542c8800111a200cc0ad825119c500ce000865f09fe03ca018ccd50002197c32e803102b6053c6298469006609440e740338aae05142aa854f172e16ac5c940318002197c12284ff00cd00a6000814f0205000e0018cd500021834308803b004e333401f8f5108a9009e000862302b611fa001ccd50002197c27e84fb01a6056c122815100cd0006013800308a60002001d03500510006014910d0062000c019838918c2009c2778c75035a06341d8812d0bce334c151812b017e100c230860d0cba12f44eb8cc907da000428d8c931d663202019c0070cba00d2018c029221a)) (q (ReplayFast.packedGroup 6 0x3457880b5018303b400140b58936043c2ca80fd0c360b041a08f90812b20b40014067812e216c26a804d0632000a031c2db1c2e23c40bd833480bb00ac6ee891b070a00f648d826b00b900de006800517ee007c3bf87291c3205a45cd918316dd00360018097001a41ec00f877f0e8a025401b858b00f21474108803d00cd00de01b801f0efe1d1483d85170bfe007c3bf907b1346120a01bc0b5012a2d3404b8b5100c62d24313801f0f020034175813f1696084c01b8eb4816b025400f877f0eae02d406080c7174a141c0ef8005216a09742d240c7816a030404b801f0efe1d1483d80c722162ea2063c01f0efe41ec03182f11eba2e72060c2eb001a089400f877f0e521d1483d9053007a064c0b480d1042200141db848d0a3102d683d801f0efe1d140338211216e18fc6cf86d2812b003404a8211003e1dfc83d843a812b0b742c6806705360c6442d800b0339015e24e8004801b18e4006403f8f3a001201acb3f167640cc587400ba27a036c25581f505aa3e440558323073e02543f78003071213fc005803f001200d468980c703420214043828b016a1b0c21180b30dc21de438182bb150e11242258d2d0a3e3a3c13d8d3f0ab2232c30e812702ea015c06040b5895607d427f8389064600a400584c50e0601cc05a83fb0aa6130c2b08dec805300a4577816d15de035c06e8bd9000a2ff45cc8a3516d903760198806805300a440384a9086205dc80b83bd0326172c8ce40d9895205dc80b83bd032612845198cd71621035e88780d7166612ac0c08273012a2fd45b68aef05d200fc0198bf917fa1b541a08813000a40dc2ca862f0b9a1e9448a87950f2e080c15287290eae1bc412f856b06021b5c30286b702d63b7206bd13f100d0346153891a8127163404940cf82ee298c19a40c39d0239ec2428e04806b00d468c40c19a6e159c3b08d28817b024c00240018002036205dc001056902d6000840681330004820409580022212049c001226101fe00086d880eb000410540698002227202fc0012021017600080ea80b700047f64059800221a202bc00107a100fe0008d1a807700042f8403580020a42018c0011f9d00ae0008620805305b457740098002198a001c02b000600240068959012e00a43bf871d0676249c13b8a5680533cdc0994009801a000c5138003001a025c8e280030056189c42d800d0676207c5408557006200d453840038056003401d800300120bbc04b800d1bd60034139833d1e6e1e1c39f877f0e261b9c08f8067042227044f989cb1cda103c89a8a6f096a276c07d80288013000c03382110c8e025c006803b00563a146f58f370efe1b9c19e89c10caa39b2001c02b0076060404b800d00062cd45ed88e116de18ac237864d0efe1c74004811f10b62fec2ab8200801325fc13b8b9a80070004015803b001a189c001858d10b644c474280050c9a1df476a805912da397c10640038c4e0b5401d800d0c8e000c2ab8bd716d611bc2078f13217a12bc00290590731000e01d841f001a191c7cb87870e7e000c5eb8b6b226a103c25784b1000a0e241cc83211cf9000e01d8f9705aa060400682731dce00fc742804f00062d7c43f82730069000e0808f970f0e1cfc3c286870c4e09cc22e90d71a4e16442ce859f00ae3aa43db85230006001425781d10f46002446a405797aa3ad45e940038f6e148c00181b10639013e3e2894d040225b201fc181023e07b4190836d1c2a398c1a080c31a1a3b6c0d8859f03b21a4c161403b800200ec4428145095607d4015800d0c8e00fc3138f970efe1b9c68d8663009e03c402d8ee506ba39b410882d500ad016e00080f1110a12ac68d8663028a07d40068bf3165e2da473684110422349c16080579a8e3e440d08087032a0a2c83a404f800212ac68d8885028a3e5c3bf872903ea025c89b8ff511b6068c16a808702d23e0c7c883411a8e343430d8959015612bc2c8828909fa101c6fa8c6309862faa01fc03b001a025c01f8bfb16de000404b800d166a18ac44281450c961dfc3898bf7095607d43f784111a4e0b047c8804f000a05dc519823d11e1013e20891b6807700ac00680971bd600ec015833d028a00347cb877f0f0a1a1c00089db0e3a28040a289cb2026362c50180051f8a02ec68d403b800200ac00680970b1627540028deb0c4e00ec8c589da80770cf4015c001001a025c4278aa115e218ac01d8aed0aae013c71b877f0f0a1df438e86871daa015c1398503021e162c0158d47110a27541bb89af158610fc002402b801a2bb42ab8aa10c56013c71b87850d0e025c578884f0efa3b541398503021e0b543c3873f0c921054015822f064213940e883748057192416a8097001a2bc4429805b095e12c400287af005628c41e389cc80b7192400690831541015e0068aa10c5600ec576804f1c6e1e1c39f8557012e2bc402b8649082a0404087805b12ba001202dca21067e26bc4298ab30f6e148c25781d10011015e01d800d154218ac576804f1c6e1e143438557012e2bc409c81f509562acc208845d1c4e178457485910582415c1b98375068202ac68684af09860e540cd404f88d22b0a01dc2e100b60004006803b1442013c02b858910d2394a02bc00105c2025c5788145067e26bc43481f509563e441c58341069a343425784fd050a106c19583fc809f) (ReplayFast.packedGroup 6 0x15240144135885a04d206ac0a501aa00120b1c48109b1001624f800482bf128c002415d894a00120adc17b000905661e3800482af0f040024155899e00120a9c4d3000904b625e8004822b05dc002410d886e0012074c4a90009032e2538004814b10c40024051872e014201ec0af007902860f080ca811316940744075872e15c2038c00b1ad901b633083fc807b029414340218142171a00fc077054d003e00f80210c7640ac00f80090d76042400780270cda00a2010c01f00121aec08480210d0a104c0078027005205242c987f6804304240078027003e00a428380090d7600842c8899680433c0c00fc0210212175c014800f003e00f2031c063001e009a031d0330211003e007802180461aea007c58b04d6175c099800f00da025400a80ed01c618bc010800505aa01ac75a850d0b8216fc48d83b700c61e54334866b09620d0422b868480d70b5400c82110052175c0a485970111003e09985d70b1609ac139812d0052002c42b806d22ca1a1403580950422003c0a440638e2646c40844055804605140148059095607d403480cb08c2438c6a5841d14b100fe33484af096200fa01ec5530822025486b87670e2615a401385b304220b546888054804b162c13580191bba459403181631809008601088c10b160a640c9801904d600946ee8062804b009403e80290a1a17640a440218042064c03a4021804201c41a3891b007a0f1c2b9407184d61874289877500e101d603a82110052009470e85910b6501d62c585d700f209ac30e851300e30cdc0be89cc80c315b480c87a4804b0424008c33d01f90026712800900c2008c2dc400980ea01c488a83512186171400887df0bd217bc004867b0cfe124c30c81c9004a269a03ac0710abe008a038c20500c2043435f80750c6601c203ac1150cc2004403a4115821a17f414086bf06a2430c84982e5228e0452086cad521b60d4400887df208e3bf206ac4d10009018640b80610212035419d810e81ab205c011406191be205c24b8005004e0ee440b802700521c247818061029216442a48e3e80c3009c24b8f030e1200142c881490a92008c4128109042a043a02dc2f30219008e02d82dd0b1a018476c802300110186030805b05ba055406a81fb06ea054c16e858d0bf21644030854300520974356826b004d035616e858d02aa17e42c8838900c2150c02d800b005242bc21e825d0d5a009c23d80d50852072c6a38251008604f40818d9d19f5055602d90af0836107447840618b1a016c00590af05ba0bb47448f070836107415c830e80b70b742c68155008611fc45e8157030200241c4806100b6067c0cb8f491641018616e8e6b009a09cc4678d91048a08b46ab8e4300c20d620abc155117a11fc09e81030a15055601490af05ba16341908fef10b615740fb91270be60adc0e08149105a05542fc85910b4603540f98027011e3a7c3a78eaf0d5a0b742c685d704e6097410182a510520a5c12f82490dfa3e1469f86dd058905560aa83211fde07dc42d858d001234941688e21095905560fb885b1fde42bc77d8d7f1fe60f120a9c2471051053e283825d216900d619e80fa8007000c01a4029800600a200ac003002901c6001807080e7000c039414b80060572037c00300dd010e00180428263000c09841498006063a0a3c0030691051600186068287000c4b241418006081a09ec003136504ee0018a868273000c675413780061442099c00310cd04b600188608257000c4014127800623fa091c003120904660018b4e8227000c587410f8006293a084c0031575041e0018b748203000c5b140fd8006274a07dc00313f503ae0018a1081c7000c55440e180062b2a06fc00314bd03760018a9481b7000c53c40d980062a6206bc0031061033e0018be4818f000c60640c180062de205ac00317d1025e0018bae812b000c5824093800628f2043c0031429019e00189b6809f000c4e240458006278a01bc0031755009e0018027000a011401b8c0b009e002c5f18d7916e6456c5d34027821e000c7098003008a23e42548177094228cc0338087004e15f405940678006011447c80670b520ef4133843880cf000c02281770942024c01b899b0d4a12bc2548a331812002c5f18029181623e41ff8cd711e21794067891f0c322dcc75f836d08263c5c0c7818504760a72027c0031da62832022c00321a100de001810f1c26043c01b80030676002c5484037806602a200fc003160a011435d400d942e0c4a001c0c70302003406080d71d0a0254001907b003e00dc027897a806f000c00f877d1daa035c3bf8757018e00340608e85016a025c11280db03be0bac7ae8067172a00dc8108b9280cf1c7405a80c100ce03dc8a087b30856036400240d7816a002c063c0c700ce003424a40c7801a0304063846d1fe1031e0638627001a03043f58067034a0bda063c00d00ce025c6f540c181ae02d41398067012e003419e80c7140e1fe43138d4701c2119432687850efa1a1c76a80c1028a2804281809504a9036e16b81e2818f02d416a8321018d035e05a8067001a0cf416a832113b6031e0f6836d0696000a05ac003016a285c0018313016b019c00687b480cf00340338a272266000a033c09700ce126c0068ac315e202d4006868508ca2acc79b87870e7e104c3db90bd095e00fa05ac067012e))) (q (q (ReplayFast.packedGroup 6 0xf400f8029009a009c2ca800302020ee40e987590e821c7c10690811a860bd40074003804e16540148507096240cc08c842d0006097440c8a9707c2044a001c4b10bae0cd419b834105ce0bac79d862f000501362eb801f0b1609ac8298079066a00ee30e83d6803f00f4014807702d205bc0b980230076033c16a8101009a009c2c5826b22ca007c6bd8857055627346ee858507ae1f6c1bf81630ac60db46df832101110136283859507721dc4106403b804605a401e80290076003c02680270a0e009c25880030c5e0ba401b9033234a1e543949089023100de08383b91fd210b401b404d807600f4258816f02d2162c135804d1b6239241db8591208a1cbc3cd8669011e052442b8074809b01dc00f83d6807700a4028804d0e5a1d6c2d280ed00750136028816900ee00f4822804d076e03440134051804605a401e802905d612c408c90890e5a1cbc3ad879b028e190c02880270a1a0172028c10702f634ac80c866e809b0ee48229183041900f6011803d01d20134023c4a1146601060528041000900f6060803d0052011c013800f012e10b48db87150e821c7c7659080808f0134023826b00a20cd2026c047024605bc026826b0a1a01d46ee80851c2e3eda026c11502d2031c0148027018204d404b4047818205240148023018e00f4023813b0fed011e01480c10292141405a8123018e00f457f87f3008709ac02d858b0bba291c2c882c1055620da020c15302aa0eea01ec0c7082602d2018c09102e20232010c1b30021006e0088d4703660512008c031000300840538011102e12ac00d805f00e600a4003805900423e441a0870308163e0c18c81f5015612e40218553007a027c06680d300da358c195838f0082052428680f7008e038c31787691bda164411d80011d1d011e014855301ee102c02081490632154c205833b1bda024c11d80010c5e3a0c74740419cb203da01ec4ab0142004438187ef00423e441a6801b00be3e0c18c81f5102e01c44788f6f02a205cc19683fb0b0e145450d86a90a1a08a402382568037004440b80070972118400d80288063205c0a28007902e002c01e80fd007a205c007800b0022008401880072266013c02a8817005200f440b80230042002c053806f004e00c42838041077215ac3ac80450e3e350a020c817004e00f401180210016010c00880a700de021c075800f0062032c02087590e3e047402240418a0e34ac0e9825d076e169402b804f0856187c174862f0ea204fa003c00b014e021c01180eb001e1ba4376875b000e009c03780290a0e34ac0e9825d076e0ee42d280cb009e015c174862f0856182a003c6eb0e461ba43a4800b006200640228211000e00a201ec817067a003a01dc14f004d004640b8041001e205c020800b002204b440b8043004200ec18c8041001600f40268027014e008c25783b9067a05d4043806f0c5e403c2439100809b12bc018809909d20dcc1a08055098e013202ac5d51cd9013637286eb1daa1c8c08e8f33012d00f6005803c8083013419d88170082035c02a404d902e010409980548083205c01080410b5e0512020c81700760c64257804300820d04026809501c63ccc3ca871d00620474070404d80820d0440b802900760c6425780310676037408780d901260ba479982ff0f2a1e643a286e70e261a1c73684110aa639841ee80b90bc1010640b80211f22051201ec33d009d00ee6b5881700423e0c0a2881700860084026803b1f0600c43e684e909de026418b803d098a23c201ec127014613c201dcf8320120512010c81700d204240998021007a0b3c16f82d5028a01c482681730c723d1c01d804111e101a6010803d059e0b7c16a8817028a0cec25587ef00e241340b986390142043c78c8f8b0076010652483ff00820f4a010c81705aa01a440b82d505c2008468180e6804300843208817008600f47ae807f0216117c21982d5028a12ac294814b0e66105a08ec46b088501fe010803d05be0b5440b8031028a0dc42558071014204741958d9b00fe1ccc6ef40f782ee0252034c1f5028900f640b82d505c2008416f8233049a0d941b5914701ee198401e80af11da07240388144807b0b3c7c5803d0a76100c7e4402180d2205c16f82e1024201c4010812e81ef205c16a80f682430b540a240f780b20512034c81705aa0b84160806881cf1c0c0a240698292059403440bb81c20cec06f40698052457c3a2876700d20cec06c91a701b901a604a91a70d7500c640b8031027a351c0a24039810e1e6c33585911d6a01ba018c0f11ac6002c25581f500d213f406684b9006211dc72a80390846400c039804307ee0fec006811d0296130c0a4854d0ac20482034c0f103ea12ac0d181c900d21fbc18c8f83098a3e2a034c14d006203c40fa84ab0346002c6b180e7102e010c01c812509d6151c03480f70232104401b40698d761044084403b83ea12ac0d18817029a039c0058d6306ca00e40a5403181e207d425581a300161fbc6b1803b03920b847c880bb00d241cc7ac803102f901a63bc846100d211dc014403b895607d427e803b03ea12ac27e80f11ac6002c01c9073083610740d187ef1f22071c01880b302fb0aec12b417b820e1654060417582ea1aea0b5c16b0d7505e619e808682ef0cec06c4175801605b619e80ea82d70cec06e41658292) (ReplayFast.packedGroup 6 0x7b400f401d8036004c0fa801703da00744bb8b65003f0014025401d8006004c8a480192272150c00d81d10016118420a84e50e721cf4389871d0d0e0cec8c98b51115a298402191b71751006e001800100362eb417e8b190c5e004c0fa8b4d041a005c8a484612272103c00c84b11b9a3a441a0844d06de08dc6f1401983e207d400c80212289006e001801303ea07b48a482fd03e20744000800b08c2007c00e8021085a006c593897322821c6c3518bdd08422f5a010c0e9022a1284020401d8006004c0fa81ed2272005c000800b229211845f3801d16ee103c024865a803f07d40f881d10016451400c801f0036288a00fc00b067629da00dc003229211848348a750e710066074811500820d341368334802f004c0fa8001083d004e1ba82d500060dd4009824f2271004e001820f00060064000800f083e05c4351837106ea0ac48a490b30712005c08280e521e603a46a080131b02030a00cc001001e0dc40c0802d002a0e2400b82bd1eea105c1c4800f083e25446aa8e1b051a37a200bc003083e452400b8cf908a2350200bc41f12a239f200ac20f0005004e22483c51a81000642d80032292000483f40118d46000a007c81700050036001841522921184833873906b5002e001914908ee002c31b91c902fd002e001863723920c8c00583891cf9002e001914908ee107a004c4df1b320ed2003c415077d001607a86848007004c007800d2266008419e804f000a021c3178009000e000c135800b01f6175c16a806b1f6e143403e803112360d041db80390e32401400f400b800a003419e82d5001a002400380030b160084043826b002a44cc027862f0bae3edc00c803104220d040e24007800e0032004c00b0012008c0a240098d760cf419d800901d5001600280110016019a008c033001b00840a24005806604da001c027000609cc043800500520bac7ae803a800b000c07d80270006011402780870052141c00284b1085a46947638062800b009c0018087025600141088029001a1054547400d8aa600a2002c003000a026c057834f02b6179419a861f04d60b54006803706e6005c0e183cb02b90036002815b013602bc2f2861f05aa0d3c056815f001a0dca002c01b013a0b2c13280030526022c00b834d06de02c42b180110009006e003801b00560b54002c00f0c3a009401a8f790c3e000c0238661007a0014195803e808f0a5414d8329010600fe7f79118800b057c8ce800480570b5400b801b0c3e003c0018035006e00f4059808b02ae00ac149403d8032008c6c180270c3a186430f800f005200f414980c906ea0dcc195815f000a0edc75f84af14a2052429b8540807b187c011800304ba0cbc0af83b71ff60cf43ae80eb01f61bbc07e40378cc23f6c602808b0652402a015c32f02bd006e011800f000605b400780371f12009c00d8029067a000c7ae804f0c5e04fc3a0885e8037009c00181490a1218b4015854d0292009c00d8e6480770524284862d0056165409f85530e821d1c0fc8383216e39942ef852700a60a7c3de80c507c61b7c18e86a7068a0b1a01bc00f006b000c0bc403184d639246d88401066a162c03c8031006a056c0458017079100d61358e491b6210042c58075036900c6135833105e60cd46d8809b0106409c0ac8f7880571d9c3b287571daa0182008c3210021007e08c80f901f9001e6a380068037105401a4013828a002e005801b0286000c00d80a90012162400f400b8036000c1898181023e0c8442d81ed0016004c01680ff00ca052c1c48141083e059c70d8eb116f63552005c01b0012002c00fc33b006d002e01d84330006006c054851306d207b400583a510b60c84014866106ea02840fb837100620b047c590f506820cb419581a9078625bc01580f10b22189400f403b8036000c054836903da216c190811f00120604077811704de0d3c01d839106ea05347c583df0282107c70d8eb11cae363c0d8827d016e076471786bd045604a4720403b83ee0232005c11501d2002c0888d1701dd008619d80098042000c06d8009081e043a004c003007a002406c803b01be036c01f84b11e6100fe0018af4807b00ec00180db007a12bc258870b01b100f6001803b0152162409c80df01b62bd4798403b800602a405e810f01d2017c09c811501da024c05280d5000a057c06c84af076e15e41ea83351ade1c4201bc0bd01c210b43428009012a12c401b86bb0212104c00180a901da038c3179171077e1edc73981490e6e0edc2868ed50afe164401f40378d0a03840048095006e05a408a84b11f26216c4044037800600240548029012a1a1407080bd085a38640b0885b01c60524404862f0a0a00dc51c90c4806f02540708685071a038a00fc16b0aa605ac2ef87670eca1c7476a8d430cd6025a006c0b319ae070475e80048013002405e400b821a05640af40098c7a000c02c80a906a240a48a38009051e046a004c003014e0b0431e90290b220024006801f00160b9c0a480290a0a154c2ef87670e8a1dcc3e7863102610026004816a803f016400186170151003621680ba80170034001c0330016000c0748115008d000e00f800304d616dc829833500f600ea001c023004e000c00f803d019e00dc70c835c806f041c1dc84b10052141c31780370c120b9c87583330e5e0d043cd8d928007)) (q (ReplayFast.packedGroup 3 0x1600780110b8a2f845f88553001900060018fff0006004c0f881e103a20604005914908c2006c89c854300320074000841520d212c439c873b0e7a001c389871d0e0a1a1c19d917f000610548a484610d1200241d98005148e0f743af80bf005e020434b90fe800b29045a4807516950006001801b003a004c0fa81ed2292006489c854305fa00040058461041a1a2400b87250e3a254420886ed067600145858e6d148a18bc1088f8122ca2d8200bc003002607d4106801b003a07b48a480192272150c00584610d121c8438b8687067645fc00b894b124a25c41ee91650b1609ac03e8243052d005e00981f5002e) (q (ReplayFast.packedGroup 2 0x1c0088001001a001483c400d8002003c2e2800b082a160a002c003000a166c0008015001e1fac8a4907f020636e46de8ecd0d320dd2002c003001200548a485c50002002c23080f3000a2a7c6f54009800217140058df10006003c10684152272150c008800100160cf434589dd083242e2003c00d0b05) (ReplayFast.packedGroup 1 0x60c8c001800f0002452400a810320fe00144af86b2800b000c00791390a861714000800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29202 : (runProg 6 (evenMask 217) (s29202,get4 s29202 0) p29202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h34 h36 h64 h84 h90 h93 h96 h100 h102 h106 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29202 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4115,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5043 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2019 71),Z5865,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z7337,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R (R Z4531 u102 102) u114 114),Z268,Z268⟩,⟨(R u30 Z1087 30),(R Z5300 u114 114),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2295,(R Z6370 u34 34),Z2295,Z2295⟩,⟨Z3319,(R (R Z7745 u28 28) u34 34),Z3319,Z3319⟩⟩,⟨⟨(R Z487 u90 90),Z4727,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1364 u28 28),(R Z5415 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2506 u128 128),Z6744,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3649⟩,⟨⟨Z652,Z4895,Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z5765 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2767 u125 125),Z6955,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4231 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R (R Z5202 u90 90) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5998 u34 34),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7466 u34 34),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4575 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R (R Z5321 u90 90) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2345 u125 125),(R Z6494 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,(R Z7798 u34 34),Z3390,Z3390⟩⟩,⟨⟨Z547,(R Z4774 u106 106),Z547,Z547⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5486,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2619,Z6786,Z2619,Z2619⟩,Z3712⟩,⟨⟨(R Z699 u94 94),Z4935,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1824 36),(R Z5781 u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2836,Z7049,Z2836,Z2836⟩,(R Z3934 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4276 u90 90) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R (R Z5258 u102 102) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6094,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7607 u34 34),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4648,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z5375 u90 90) u106 106),Z1182,Z1182⟩,⟨Z2430,(R Z6570 u34 34),Z2430,Z2430⟩,⟨Z3471,Z7825,Z3471,Z3471⟩⟩,⟨⟨Z578,(R Z4798 u90 90),Z578,Z578⟩,⟨Z1553,Z5508,Z1553,Z1553⟩,⟨Z2665,(R (R Z6840 u28 28) u34 34),Z2665,Z2665⟩,Z3763⟩,⟨⟨(R u71 Z739 71),(R Z4960 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1908,(R Z5827 u114 114),Z1908,Z1908⟩,⟨Z2864,(R Z7145 u34 34),Z2864,Z2864⟩,Z4022⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4305 u90 90),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1046,(R Z5276 u106 106),Z1046,Z1046⟩,⟨Z2242,(R Z6202 u34 34),Z2242,Z2242⟩,⟨(R u126 Z3207 126),(R Z7690 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4689 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z5399 u90 90),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6682,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3548⟩,⟨⟨Z595,(R Z4866 u106 106),Z595,Z595⟩,⟨(R u93 Z1594 93),(R Z5734 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6865,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3823⟩,⟨⟨(R u96 Z787 96),(R Z5018 u106 106),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u7 Z1981 7),Z5846,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7250 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4191 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z5047,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2024,Z5869,Z2024,Z2024⟩,⟨(R u57 Z2947 57),(R Z7373 u34 34),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R Z4546 u102 102),Z294,Z294⟩,⟨Z1108,Z5304,Z1108,Z1108⟩,⟨(R (R Z2318 u46 46) u61 61),Z6390,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3337,(R Z7750 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4735 u90 90),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1373,(R Z5456 u102 102),Z1373,Z1373⟩,⟨(R u57 Z2518 57),(R Z6754 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3658⟩,⟨⟨(R u30 Z666 30),Z4902,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R Z5769 u106 106),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114)⟩,⟨(R u126 Z2800 126),(R (R Z6993 u28 28) u34 34),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4239,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R Z5206 u90 90),Z969,Z969⟩,⟨(R (R Z2082 u100 100) u102 102),Z6014,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3020 57),Z7479,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4585 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5325 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2384 126),Z6518,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R Z7803 u34 34),Z3427,Z3427⟩⟩,⟨⟨Z553,Z4781,Z553,Z553⟩,⟨(R u93 Z1484 93),Z5492,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2635,(R Z6798 u34 34),Z2635,Z2635⟩,Z3735⟩,⟨⟨(R Z704 u94 94),(R (R Z4942 u90 90) u106 106),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1828 36),(R Z5785 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2849,Z7077,Z2849,Z2849⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4286 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1012 84),(R Z5263 u102 102),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u107 Z2220 107),Z6126,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7613,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4659,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5379 u90 90) u106 106),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u107 Z2434 107),(R Z6606 u34 34),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3500,Z7847,Z3500,Z3500⟩⟩,⟨⟨Z582,(R Z4851 u102 102),Z582,Z582⟩,⟨(R Z1579 u29 29),(R (R Z5712 u102 102) u106 106),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u36 Z2669 36),(R Z6844 u28 28),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3780⟩,⟨⟨(R u71 Z746 71),(R (R Z5002 u102 102) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1919 u102 102),Z5833,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2869,(R Z7149 u34 34),Z2869,Z2869⟩,(R Z4027 u114 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4311 u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1056,Z5288,Z1056,Z1056⟩,⟨(R u36 Z2256 36),(R Z6262 u34 34),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7707 u34 34),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4699,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z5403 u90 90) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2484,Z6710,Z2484,Z2484⟩,Z3568⟩,⟨⟨Z599,Z4881,Z599,Z599⟩,⟨(R u96 Z1640 96),(R (R Z5739 u102 102) u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2738,Z6869,Z2738,Z2738⟩,Z3828⟩,⟨⟨(R u96 Z794 96),Z5031,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u7 Z1990 7),Z5852,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2911,(R Z7267 u34 34),Z2911,Z2911⟩,(R Z4081 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4213 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z5054,Z864,Z864⟩,⟨(R u36 Z2042 36),Z5958,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2952 121),(R Z7436 u34 34),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4559 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1121,Z5308,Z1121,Z1121⟩,⟨Z2323,(R Z6410 u28 28),Z2323,Z2323⟩,⟨Z3352,(R Z7760 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z515 u43 43),(R Z4745 u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1389,(R Z5465 u106 106),Z1389,Z1389⟩,⟨(R u121 Z2548 121),Z6760,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3671⟩,⟨⟨Z680,(R Z4926 u102 102),Z680,Z680⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5773 u106 106),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨Z2825,(R Z7012 u34 34),Z2825,Z2825⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1000 84),Z5214,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6042,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3033 57),(R Z7542 u34 34),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4625 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5366 u90 90) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2404,(R (R Z6538 u28 28) u34 34),Z2404,Z2404⟩,⟨Z3439,(R Z7809 u34 34),Z3439,Z3439⟩⟩,⟨⟨Z561,(R (R Z4789 u90 90) u106 106),Z561,Z561⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5496 u114 114),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2647,Z6812,Z2647,Z2647⟩,Z3754⟩,⟨⟨(R u7 Z714 7),(R Z4947 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1838 36),(R Z5817 u114 114),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2855,Z7102,Z2855,Z2855⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4291 u90 90) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5267 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u107 Z2224 107),Z6150,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3117,Z7636,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z366 71),(R Z4674 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),(R (R Z5391 u90 90) u114 114),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2439 107),(R Z6622 u34 34),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3517⟩,⟨⟨Z587,(R Z4856 u102 102),Z587,Z587⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5716 u102 102) u106 106),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2677,(R Z6856 u34 34),Z2677,Z2677⟩,Z3787⟩,⟨⟨Z758,(R Z5009 u102 102),Z758,Z758⟩,⟨Z1923,Z5837,Z1923,Z1923⟩,⟨Z2875,Z7158,Z2875,Z2875⟩,Z4041⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4347 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R Z5292 u114 114),Z1072,Z1072⟩,⟨(R u36 Z2260 36),Z6306,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R Z3237 u61 61),Z7713,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z440,Z4707,Z440,Z440⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5407 u90 90) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2491,Z6725,Z2491,Z2491⟩,Z3575⟩,⟨⟨Z629,Z4885,Z629,Z629⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5745 u102 102),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6879,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3833⟩,⟨⟨(R u96 Z798 96),Z5035,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u7 Z1996 7),(R Z5856 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2920,Z7273,Z2920,Z2920⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4222,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R (R Z5197 u90 90) u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z2049 36),Z5978,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2957 121),(R Z7461 u34 34),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4564 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),Z5312,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2336,Z6446,Z2336,Z2336⟩,⟨Z3382,Z7777,Z3382,Z3382⟩⟩,⟨⟨(R u107 Z526 107),Z4749,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5470 u106 106),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6771 u34 34),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3677⟩,⟨⟨Z689,(R Z4931 u114 114),Z689,Z689⟩,⟨(R u107 Z1805 107),(R (R Z5777 u106 106) u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2829,Z7038,Z2829,Z2829⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4272 u90 90) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z5218,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2128 121),Z6058,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z7557,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4635,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z5370 u90 90) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2423 u43 43),(R Z6554 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3454,(R Z7813 u34 34),Z3454,Z3454⟩⟩,⟨⟨Z573,(R Z4794 u90 90),Z573,Z573⟩,⟨(R (R u93 Z1499 93) u125 125),Z5502,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2661,Z6822,Z2661,Z2661⟩,Z3759⟩,⟨⟨(R u7 Z723 7),(R Z4951 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1879,(R Z5823 u114 114),Z1879,Z1879⟩,⟨Z2859,(R Z7132 u28 28),Z2859,Z2859⟩,(R Z4011 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4298 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1021 84),(R Z5272 u106 106),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u107 Z2238 107),Z6178,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3121,(R Z7663 u34 34),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z370 71),(R Z4683 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),(R Z5395 u90 90),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2451,Z6646,Z2451,Z2451⟩,Z3524⟩,⟨⟨Z591,(R (R Z4862 u106 106) u114 114),Z591,Z591⟩,⟨(R u96 Z1589 96),(R Z5728 u102 102),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2697,(R Z6860 u34 34),Z2697,Z2697⟩,Z3805⟩,⟨⟨(R Z779 u32 32),(R Z5014 u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5841 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2884,Z7197,Z2884,Z2884⟩,Z4046⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4367,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z5296,Z1079,Z1079⟩,⟨(R u107 Z2275 107),Z6350,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7741 u28 28) u34 34),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z459,Z4716,Z459,Z459⟩,⟨Z1341,(R Z5411 u90 90),Z1341,Z1341⟩,⟨(R Z2501 u128 128),(R Z6738 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3613⟩,⟨⟨(R u93 Z637 93),(R Z4889 u114 114),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u1 Z1672 1),(R Z5752 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2755,Z6910,Z2755,Z2755⟩,Z3841⟩,⟨⟨(R u96 Z803 96),Z5039,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u71 Z2012 71),(R Z5860 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2928 u128 128),Z7278,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4097 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5044 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),Z5866,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z7338,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z285,(R Z4535 u102 102),Z285,Z285⟩,⟨Z1088,(R Z5301 u114 114),Z1088,Z1088⟩,⟨Z2306,Z6374,Z2306,Z2306⟩,⟨Z3322,(R (R Z7746 u28 28) u34 34),Z3322,Z3322⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4731,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1365 u28 28),(R Z5416 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2507,Z6746,Z2507,Z2507⟩,Z3651⟩,⟨⟨Z653,Z4896,Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5766 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2769 u125 125),Z6964,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4232 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z5203 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6002,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7467 u34 34),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4582 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5322 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2346 u125 125),(R Z6502 u34 34),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,(R Z7799 u34 34),Z3422,Z3422⟩⟩,⟨⟨Z548,Z4776,Z548,Z548⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5487,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2623,Z6788,Z2623,Z2623⟩,Z3713⟩,⟨⟨(R Z701 u94 94),Z4936,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1825 36),(R Z5782 u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2837,Z7051,Z2837,Z2837⟩,(R Z3950 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4282 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1009 84),(R Z5260 u102 102),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),Z6098,(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z7608 u34 34),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4651 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5376 u90 90) u106 106) u114 114),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2431,Z6586,Z2431,Z2431⟩,⟨Z3472,Z7828,Z3472,Z3472⟩⟩,⟨⟨Z579,(R Z4802 u102 102),Z579,Z579⟩,⟨Z1571,(R (R Z5709 u102 102) u106 106),Z1571,Z1571⟩,⟨Z2666,(R Z6841 u28 28),Z2666,Z2666⟩,Z3775⟩,⟨⟨(R u71 Z740 71),Z4961,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1909,Z5829,Z1909,Z1909⟩,⟨Z2865,(R Z7146 u34 34),Z2865,Z2865⟩,Z4023⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4306 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1049 u29 29),Z5285,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u36 Z2253 36),Z6206,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7692 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4691 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5400 u90 90),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6694,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3550⟩,⟨⟨Z596,(R Z4867 u106 106),Z596,Z596⟩,⟨(R u93 Z1595 93),(R Z5736 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2719,Z6866,Z2719,Z2719⟩,Z3825⟩,⟨⟨Z788,(R Z5019 u106 106),Z788,Z788⟩,⟨(R u7 Z1984 7),Z5848,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2907,(R Z7252 u28 28),Z2907,Z2907⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4192 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5049,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,Z5871,Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7378,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4547 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1112,Z5305,Z1112,Z1112⟩,⟨(R (R Z2319 u46 46) u61 61),Z6394,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3339,(R Z7751 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z493,(R Z4740 u102 102),Z493,Z493⟩,⟨Z1375,(R Z5457 u102 102),Z1375,Z1375⟩,⟨(R u57 Z2525 57),(R Z6756 u34 34),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3663⟩,⟨⟨(R u30 Z669 30),Z4903,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5770 u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u126 Z2807 126),(R Z6994 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4243,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z997 84),(R Z5207 u90 90),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2083,Z6018,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7484,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4587 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5326 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2390 126),Z6526,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,(R Z7804 u34 34),Z3428,Z3428⟩⟩,⟨⟨Z555,Z4782,Z555,Z555⟩,⟨(R u93 Z1485 93),Z5493,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2642,Z6806,Z2642,Z2642⟩,Z3737⟩,⟨⟨(R u7 Z707 7),(R Z4944 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1835 36),(R Z5786 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2852,Z7078,Z2852,Z2852⟩,Z3975⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4287 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R Z5264 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u107 Z2221 107),(R Z6130 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7614,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4666,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1210 96),(R (R Z5380 u90 90) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2435,(R Z6610 u34 34),Z2435,Z2435⟩,⟨Z3501,Z7849,Z3501,Z3501⟩⟩,⟨⟨Z583,(R Z4852 u102 102),Z583,Z583⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5713 u102 102) u106 106),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2671,(R Z6846 u28 28),Z2671,Z2671⟩,Z3782⟩,⟨⟨(R u71 Z748 71),(R (R Z5006 u102 102) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1920 u102 102),Z5834,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2872,(R Z7150 u34 34),Z2872,Z2872⟩,Z4030⟩⟩,⟨⟨⟨Z194,(R Z4329 u106 106),Z194,Z194⟩,⟨(R u93 Z1058 93),Z5289,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u36 Z2257 36),Z6270,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7708 u34 34),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4702,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5404 u90 90) u114 114),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2485,Z6715,Z2485,Z2485⟩,Z3569⟩,⟨⟨(R Z620 u29 29),Z4882,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u96 Z1649 96),(R (R Z5740 u102 102) u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6871,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3829⟩,⟨⟨Z795,Z5032,Z795,Z795⟩,⟨(R u7 Z1992 7),(R Z5853 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2914,(R Z7268 u34 34),Z2914,Z2914⟩,(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4214 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z5055,Z873,Z873⟩,⟨Z2044,Z5962,Z2044,Z2044⟩,⟨(R u121 Z2953 121),(R (R Z7445 u28 28) u34 34),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4561 u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1123 u94 94),Z5309,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2325,(R Z6418 u34 34),Z2325,Z2325⟩,⟨Z3353,(R Z7761 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z519 u43 43),Z4746,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1390,(R Z5466 u106 106),Z1390,Z1390⟩,⟨(R u121 Z2550 121),Z6762,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3672⟩,⟨⟨Z682,(R Z4927 u106 106),Z682,Z682⟩,⟨(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R (R Z5774 u106 106) u114 114),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114)⟩,⟨Z2826,Z7017,Z2826,Z2826⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4250,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),Z5215,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6046,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3045 121),(R Z7543 u34 34),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4627 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5367 u90 90) u102 102) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2409,(R Z6542 u28 28),Z2409,Z2409⟩,⟨Z3443,(R Z7810 u34 34),Z3443,Z3443⟩⟩,⟨⟨Z564,(R Z4791 u90 90),Z564,Z564⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5497 u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2649,Z6815,Z2649,Z2649⟩,Z3756⟩,⟨⟨(R u7 Z716 7),(R Z4948 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 (R Z1839 u34 34) 36),Z5820,(R u36 (R Z1839 u34 34) 36),(R u36 (R Z1839 u34 34) 36)⟩,⟨Z2856,(R Z7118 u28 28),Z2856,Z2856⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4292 u90 90) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5269 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z2233 107),Z6154,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3118 u128 128),(R (R Z7644 u28 28) u34 34),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4675 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1217 96),(R Z5392 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2440 107),(R Z6626 u34 34),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3519⟩,⟨⟨Z588,(R Z4857 u102 102),Z588,Z588⟩,⟨(R u96 Z1585 96),(R Z5725 u102 102),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u36 Z2678 36),(R Z6857 u34 34),(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3789⟩,⟨⟨Z765,(R Z5010 u102 102),Z765,Z765⟩,⟨Z1928,(R Z5838 u114 114),Z1928,Z1928⟩,⟨Z2876,Z7163,Z2876,Z2876⟩,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4355,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z5293,Z1076,Z1076⟩,⟨Z2261,(R Z6310 u28 28),Z2261,Z2261⟩,⟨Z3254,Z7714,Z3254,Z3254⟩⟩,⟨⟨Z452,Z4711,Z452,Z452⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5408 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2493,Z6728,Z2493,Z2493⟩,Z3579⟩,⟨⟨(R u93 Z631 93),Z4886,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5748 u102 102),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2745 u61 61),Z6889,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3835⟩,⟨⟨Z799,(R Z5036 u114 114),Z799,Z799⟩,⟨(R u7 Z1997 7),(R Z5857 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2923,Z7274,Z2923,Z2923⟩,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4223,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R (R Z5198 u90 90) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2064,Z5986,Z2064,Z2064⟩,⟨(R u121 Z2961 121),(R Z7463 u34 34),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4567 u106 106) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),(R (R Z5316 u90 90) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2339,Z6450,Z2339,Z2339⟩,⟨Z3385,Z7790,Z3385,Z3385⟩⟩,⟨⟨(R u107 Z529 107),Z4750,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u96 Z1426 96),(R Z5471 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z6772,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3707⟩,⟨⟨Z691,Z4932,Z691,Z691⟩,⟨(R u107 Z1808 107),(R (R Z5778 u106 106) u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2830,(R Z7043 u28 28),Z2830,Z2830⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4273 u90 90) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1005 84),Z5219,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2140,(R Z6070 u34 34),Z2140,Z2140⟩,⟨(R u121 Z3055 121),(R (R Z7589 u28 28) u34 34),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4643,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z5371 u90 90) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2426 u43 43),(R Z6558 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3455,(R Z7814 u34 34),Z3455,Z3455⟩⟩,⟨⟨Z575,(R Z4795 u90 90),Z575,Z575⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5504,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2662,Z6823,Z2662,Z2662⟩,Z3760⟩,⟨⟨(R u7 Z725 7),(R Z4955 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1893,(R Z5824 u114 114),Z1893,Z1893⟩,⟨Z2860,(R Z7133 u28 28),Z2860,Z2860⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4299 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1022 84),(R Z5273 u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u107 Z2239 107),Z6182,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3123 u128 128),Z7668,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z386,(R Z4684 u114 114),Z386,Z386⟩,⟨(R u96 Z1222 96),(R Z5396 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2454,Z6666,Z2454,Z2454⟩,Z3545⟩,⟨⟨Z592,(R Z4863 u106 106),Z592,Z592⟩,⟨(R u93 Z1590 93),(R Z5729 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u84 Z2699 84),(R Z6861 u34 34),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3806⟩,⟨⟨Z780,(R (R Z5015 u106 106) u114 114),Z780,Z780⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z5842 u114 114),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2888,Z7198,Z2888,Z2888⟩,Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4515 u102 102) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1081 30),Z5297,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 Z2278 107),Z6354,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7742 u28 28) u34 34),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z460,Z4719,Z460,Z460⟩,⟨Z1358,(R Z5412 u90 90),Z1358,Z1358⟩,⟨(R Z2503 u128 128),(R Z6740 u34 34),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3620⟩,⟨⟨(R u93 Z641 93),(R Z4891 u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1689 65),(R Z5761 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2757,Z6920,Z2757,Z2757⟩,Z3854⟩,⟨⟨(R u96 Z804 96),Z5040,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u71 Z2013 71),(R Z5861 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2929 u128 128),Z7283,(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4099 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4189 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R Z5045 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2022 71),Z5867,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R (R Z7354 u28 28) u34 34),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z287,(R Z4539 u102 102),Z287,Z287⟩,⟨(R u30 Z1093 30),(R Z5302 u114 114),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2310,Z6382,Z2310,Z2310⟩,⟨Z3326,(R (R Z7747 u28 28) u34 34),Z3326,Z3326⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4732,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1366 u28 28),(R Z5417 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2509 57),Z6749,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3654⟩,⟨⟨Z663,Z4899,Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z5767 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2770 u125 125),Z6976,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4235,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5204 u90 90),Z943,Z943⟩,⟨(R Z2080 u102 102),Z6006,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3018,Z7469,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R Z4583 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5323 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2347 u125 125),Z6506,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,(R Z7800 u34 34),Z3424,Z3424⟩⟩,⟨⟨Z550,Z4777,Z550,Z550⟩,⟨(R u96 Z1439 96),(R Z5488 u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2632,Z6789,Z2632,Z2632⟩,Z3715⟩,⟨⟨(R Z702 u94 94),(R Z4937 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1826 36),(R Z5783 u106 106),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2839,(R Z7072 u28 28),Z2839,Z2839⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4283 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R Z5261 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u107 Z2216 107),Z6114,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7609 u34 34),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4654,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5377 u90 90) u106 106),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u107 Z2432 107),Z6594,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3489,Z7829,Z3489,Z3489⟩⟩,⟨⟨Z580,Z4811,Z580,Z580⟩,⟨Z1572,(R (R Z5710 u102 102) u106 106),Z1572,Z1572⟩,⟨Z2667,(R Z6842 u28 28),Z2667,Z2667⟩,Z3776⟩,⟨⟨(R u71 Z742 71),Z4964,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1911,Z5830,Z1911,Z1911⟩,⟨Z2866,(R Z7147 u34 34),Z2866,Z2866⟩,(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4307 u90 90),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1051 93),(R Z5286 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2254,Z6226,Z2254,Z2254⟩,⟨Z3211,Z7698,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z418 65),Z4695,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1228 96),(R Z5401 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6698,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3563⟩,⟨⟨Z597,Z4876,Z597,Z597⟩,⟨(R u96 Z1637 96),(R Z5737 u102 102),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2731,Z6867,Z2731,Z2731⟩,Z3826⟩,⟨⟨(R u96 Z790 96),(R Z5020 u106 106),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u7 Z1986 7),Z5850,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2908,(R Z7253 u28 28),Z2908,Z2908⟩,(R Z4077 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4211 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z5052,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z2035 36),Z5872,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2949 121),(R Z7415 u34 34),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4548 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1114,Z5306,Z1114,Z1114⟩,⟨(R (R Z2320 u46 46) u61 61),Z6398,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3341,(R Z7752 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z499,(R Z4741 u106 106),Z499,Z499⟩,⟨Z1384,(R (R Z5458 u102 102) u114 114),Z1384,Z1384⟩,⟨(R u121 Z2544 121),Z6757,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3665⟩,⟨⟨(R Z674 u46 46),(R Z4921 u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5771 u106 106),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u126 Z2813 126),(R Z7009 u34 34),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3868⟩⟩,⟨⟨⟨Z35,Z4246,Z35,Z35⟩,⟨(R u84 Z998 84),(R Z5211 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2089 57),Z6022,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R Z7529 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4588 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5363 u90 90) u102 102) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6530,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3430,(R Z7806 u34 34),Z3430,Z3430⟩⟩,⟨⟨Z557,Z4783,Z557,Z557⟩,⟨(R u93 Z1487 93),(R Z5494 u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2645,(R Z6810 u34 34),Z2645,Z2645⟩,Z3738⟩,⟨⟨(R u7 Z710 7),(R Z4945 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1836 36),(R Z5787 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2853,Z7080,Z2853,Z2853⟩,Z3976⟩⟩,⟨⟨⟨Z88,(R Z4288 u90 90),Z88,Z88⟩,⟨(R u84 Z1014 84),(R Z5265 u102 102),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u107 Z2222 107),(R Z6138 u34 34),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7623,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4667,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1212,(R (R Z5381 u90 90) u106 106),Z1212,Z1212⟩,⟨Z2437,(R Z6614 u34 34),Z2437,Z2437⟩,⟨Z3503,Z7851,Z3503,Z3503⟩⟩,⟨⟨Z584,(R (R Z4853 u102 102) u114 114),Z584,Z584⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5714 u102 102) u106 106),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u36 Z2672 36),(R Z6848 u34 34),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3784⟩,⟨⟨(R u71 Z749 71),(R Z5007 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1921 u102 102),Z5835,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2873,Z7153,Z2873,Z2873⟩,Z4031⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4339,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1064 93),Z5290,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2258,Z6294,Z2258,Z2258⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7709 u34 34),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4703,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5405 u90 90) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2487,(R Z6723 u34 34),Z2487,Z2487⟩,Z3570⟩,⟨⟨Z621,(R Z4883 u114 114),Z621,Z621⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5741 u102 102) u114 114),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6874,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3830⟩,⟨⟨(R u96 Z796 96),Z5033,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u7 Z1993 7),(R Z5854 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2916,(R Z7270 u34 34),Z2916,Z2916⟩,(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4215 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z5056,Z882,Z882⟩,⟨(R u36 Z2047 36),Z5970,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2955 121),(R Z7448 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4562 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z5310,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2326,Z6434,Z2326,Z2326⟩,⟨Z3357,(R Z7764 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z522,Z4747,Z522,Z522⟩,⟨Z1391,(R (R Z5467 u106 106) u114 114),Z1391,Z1391⟩,⟨(R u121 Z2551 121),Z6766,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3674⟩,⟨⟨Z683,Z4929,Z683,Z683⟩,⟨Z1765,(R (R Z5775 u106 106) u114 114),Z1765,Z1765⟩,⟨Z2827,Z7020,Z2827,Z2827⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4251,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),(R Z5216 u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6050,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3046 121),Z7547,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4628 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R Z5368 u90 90) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2411,(R Z6546 u28 28),Z2411,Z2411⟩,⟨Z3445,(R Z7811 u34 34),Z3445,Z3445⟩⟩,⟨⟨(R Z569 u28 28),(R Z4792 u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5498 u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2658,Z6817,Z2658,Z2658⟩,Z3757⟩,⟨⟨(R u7 Z719 7),(R Z4949 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 (R Z1844 u34 34) 36),Z5821,(R u36 (R Z1844 u34 34) 36),(R u36 (R Z1844 u34 34) 36)⟩,⟨Z2857,(R Z7120 u34 34),Z2857,Z2857⟩,(R Z4006 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1018 84),(R Z5270 u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u107 Z2236 107),Z6162,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3119 u128 128),(R Z7645 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4677 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5393 u90 90),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u107 Z2444 107),Z6634,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3521⟩,⟨⟨Z589,(R Z4860 u106 106),Z589,Z589⟩,⟨(R u96 Z1586 96),(R (R Z5726 u102 102) u114 114),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u36 Z2680 36),(R Z6858 u34 34),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3801⟩,⟨⟨Z771,(R Z5011 u102 102),Z771,Z771⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z5839 u114 114),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2877,(R Z7192 u28 28),Z2877,Z2877⟩,Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4363,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z5294,Z1077,Z1077⟩,⟨(R u36 Z2262 36),(R Z6318 u34 34),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3255,Z7723,Z3255,Z3255⟩⟩,⟨⟨Z453,Z4714,Z453,Z453⟩,⟨(R u30 Z1305 30),(R Z5409 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2495,Z6731,Z2495,Z2495⟩,Z3611⟩,⟨⟨Z632,Z4887,Z632,Z632⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5750 u102 102),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2748,(R Z6893 u34 34),Z2748,Z2748⟩,Z3837⟩,⟨⟨(R u96 Z800 96),Z5037,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u71 Z2007 71),(R Z5858 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2925 u128 128),Z7275,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4227,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5200 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2076,(R Z5990 u28 28),Z2076,Z2076⟩,⟨(R u121 Z2962 121),(R Z7464 u34 34),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4571 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R (R Z5317 u90 90) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2342 u125 125),Z6478,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,Z7792,Z3386,Z3386⟩⟩,⟨⟨Z540,(R Z4768 u90 90),Z540,Z540⟩,⟨(R u96 Z1427 96),(R Z5472 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z6783 u28 28),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3708⟩,⟨⟨Z693,Z4933,Z693,Z693⟩,⟨(R Z1814 u100 100),(R Z5779 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2833,(R Z7045 u34 34),Z2833,Z2833⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4274 u90 90) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1006 84),Z5220,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),Z6074,(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7592 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4644,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R Z5372 u90 90) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2428 107),(R Z6562 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3469,(R Z7815 u34 34),Z3469,Z3469⟩⟩,⟨⟨Z576,(R Z4796 u90 90),Z576,Z576⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5505,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2663,Z6826,Z2663,Z2663⟩,Z3761⟩,⟨⟨(R u71 Z733 71),(R Z4956 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1894,(R Z5825 u114 114),Z1894,Z1894⟩,⟨Z2862,(R Z7136 u28 28),Z2862,Z2862⟩,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4300 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5274 u106 106),Z1023,Z1023⟩,⟨(R u107 Z2240 107),Z6190,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3204 126),Z7669,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4686 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),(R (R Z5397 u90 90) u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2463,Z6670,Z2463,Z2463⟩,Z3546⟩,⟨⟨Z593,(R Z4864 u106 106),Z593,Z593⟩,⟨(R u93 Z1591 93),(R Z5730 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u84 Z2701 84),(R Z6862 u34 34),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3808⟩,⟨⟨(R Z784 u32 32),(R Z5016 u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z5844,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7200,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4056⟩⟩,⟨⟨⟨Z247,(R Z4523 u102 102),Z247,Z247⟩,⟨Z1082,(R Z5298 u114 114),Z1082,Z1082⟩,⟨Z2287,Z6358,Z2287,Z2287⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7743 u28 28) u34 34),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z467,Z4723,Z467,Z467⟩,⟨(R Z1362 u28 28),(R Z5413 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2504 u128 128),Z6741,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3644⟩,⟨⟨(R u93 Z644 93),(R Z4892 u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1692 65),(R (R Z5762 u106 106) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2761,(R Z6938 u34 34),Z2761,Z2761⟩,Z3858⟩,⟨⟨Z806,Z5041,Z806,Z806⟩,⟨(R u71 Z2016 71),(R Z5862 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2930 u128 128),Z7286,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4190 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R Z5046 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2023 71),Z5868,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R Z7370 u34 34),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,(R Z4543 u102 102),Z290,Z290⟩,⟨Z1105,Z5303,Z1105,Z1105⟩,⟨(R (R Z2316 u46 46) u61 61),Z6386,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3335,(R Z7749 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4734,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1372,(R (R Z5454 u102 102) u106 106),Z1372,Z1372⟩,⟨(R u57 Z2512 57),Z6752,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3656⟩,⟨⟨(R u30 Z664 30),Z4901,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1704 65),(R (R Z5768 u106 106) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2771 u125 125),Z6985,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4236,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R Z5205 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2081 u100 100),Z6010,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3019 57),Z7470,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4584 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5324 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2377 126),Z6514,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R Z7801 u34 34),Z3425,Z3425⟩⟩,⟨⟨Z551,(R Z4778 u114 114),Z551,Z551⟩,⟨(R u84 Z1440 84),Z5491,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2634,Z6791,Z2634,Z2634⟩,Z3733⟩,⟨⟨(R Z703 u94 94),(R (R Z4941 u90 90) u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1827 36),(R Z5784 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2848,(R Z7074 u34 34),Z2848,Z2848⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4284 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1011 84),(R (R Z5262 u102 102) u114 114),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u107 Z2217 107),Z6118,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3071,(R Z7610 u34 34),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),Z4655,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R (R Z5378 u90 90) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2433 107),(R Z6602 u34 34),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3498,Z7844,Z3498,Z3498⟩⟩,⟨⟨Z581,(R (R Z4849 u102 102) u106 106),Z581,Z581⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R (R Z5711 u102 102) u106 106) u114 114),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2668,(R Z6843 u28 28),Z2668,Z2668⟩,Z3778⟩,⟨⟨(R u71 Z745 71),Z4965,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1914,Z5831,Z1914,Z1914⟩,⟨Z2868,(R Z7148 u34 34),Z2868,Z2868⟩,(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4308 u90 90),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1054 93),Z5287,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2255,Z6246,Z2255,Z2255⟩,⟨Z3231,(R Z7705 u34 34),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),Z4696,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R Z5402 u90 90),Z1235,Z1235⟩,⟨Z2482,Z6702,Z2482,Z2482⟩,Z3564⟩,⟨⟨Z598,(R Z4877 u114 114),Z598,Z598⟩,⟨(R u96 Z1638 96),(R (R Z5738 u102 102) u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2735,Z6868,Z2735,Z2735⟩,Z3827⟩,⟨⟨Z791,(R Z5030 u114 114),Z791,Z791⟩,⟨(R u7 Z1987 7),Z5851,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2910,(R Z7265 u34 34),Z2910,Z2910⟩,(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4212 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5053,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z2041 36),Z5954,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2951 121),Z7419,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4557 u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1118,Z5307,Z1118,Z1118⟩,⟨(R Z2321 u61 61),Z6406,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,(R Z7759 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z514,Z4744,Z514,Z514⟩,⟨Z1388,(R Z5462 u102 102),Z1388,Z1388⟩,⟨(R u121 Z2547 121),Z6759,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩,⟨⟨Z679,Z4922,Z679,Z679⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5772 u106 106),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R (R Z2821 u102 102) u114 114),(R Z7011 u34 34),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4247,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),(R Z5212 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2100 57),Z6038,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3031 57),(R Z7541 u34 34),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4623,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R (R Z5365 u90 90) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2401,(R Z6534 u28 28),Z2401,Z2401⟩,⟨Z3434,(R Z7808 u34 34),Z3434,Z3434⟩⟩,⟨⟨Z559,(R (R Z4788 u90 90) u102 102),Z559,Z559⟩,⟨(R u93 Z1490 93),(R Z5495 u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2646,Z6811,Z2646,Z2646⟩,Z3739⟩,⟨⟨(R u7 Z713 7),(R (R Z4946 u90 90) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1837 36),(R Z5788 u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2854,(R Z7099 u34 34),Z2854,Z2854⟩,Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4289 u90 90) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5266 u102 102),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u107 Z2223 107),Z6142,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7626,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4668,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5390 u90 90),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u107 Z2438 107),(R Z6618 u34 34),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3505⟩,⟨⟨Z586,(R Z4855 u102 102),Z586,Z586⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5715 u102 102) u106 106),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u36 Z2674 36),Z6849,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3786⟩,⟨⟨(R u71 Z751 71),(R Z5008 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1922 u102 102),Z5836,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2874,Z7154,Z2874,Z2874⟩,Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4342,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1067 93),Z5291,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u36 Z2259 36),Z6298,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7710 u34 34),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z436,Z4704,Z436,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5406 u90 90) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2489,Z6724,Z2489,Z2489⟩,Z3572⟩,⟨⟨(R u93 Z628 93),Z4884,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5742 u102 102) u114 114),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6876,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3831⟩,⟨⟨Z797,Z5034,Z797,Z797⟩,⟨(R u7 Z1995 7),(R Z5855 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2917,(R Z7271 u34 34),Z2917,Z2917⟩,(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4221,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z5193 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z2048 36),Z5974,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2956 121),(R Z7451 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4563 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),Z5311,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2330,Z6442,Z2330,Z2330⟩,⟨Z3373,(R Z7769 u34 34),Z3373,Z3373⟩⟩,⟨⟨(R u107 Z523 107),Z4748,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1392,(R Z5468 u106 106),Z1392,Z1392⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z6767,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3675⟩,⟨⟨Z687,Z4930,Z687,Z687⟩,⟨(R Z1791 u43 43),(R (R Z5776 u106 106) u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2828,Z7027,Z2828,Z2828⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4271 u90 90) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1003 84),Z5217,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u121 Z2126 121),Z6054,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7548,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4631,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R Z5369 u90 90) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2415,(R Z6550 u28 28),Z2415,Z2415⟩,⟨Z3446,(R Z7812 u34 34),Z3446,Z3446⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4793 u90 90) u114 114),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5501,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2660,(R Z6821 u34 34),Z2660,Z2660⟩,Z3758⟩,⟨⟨(R u7 Z722 7),(R Z4950 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,Z5822,Z1871,Z1871⟩,⟨Z2858,(R (R Z7129 u28 28) u34 34),Z2858,Z2858⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4297 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1019 84),(R (R Z5271 u106 106) u114 114),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z2237 107),Z6174,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3120 u128 128),(R Z7662 u34 34),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4679 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1220 84),(R Z5394 u90 90),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2446 107),Z6638,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3522⟩,⟨⟨Z590,(R Z4861 u106 106),Z590,Z590⟩,⟨(R u96 Z1588 96),(R Z5727 u102 102),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u36 Z2683 36),(R Z6859 u34 34),(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3803⟩,⟨⟨Z776,(R Z5013 u106 106),Z776,Z776⟩,⟨(R (R Z1946 u34 34) u46 46),(R Z5840 u114 114),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨Z2878,(R Z7194 u34 34),Z2878,Z2878⟩,Z4044⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4364,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1078 30),Z5295,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u107 Z2274 107),Z6342,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3257,(R Z7736 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z456,Z4715,Z456,Z456⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5410 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2498,Z6733,Z2498,Z2498⟩,Z3612⟩,⟨⟨(R u93 Z635 93),Z4888,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1659,(R Z5751 u102 102),Z1659,Z1659⟩,⟨Z2749,Z6895,Z2749,Z2749⟩,Z3840⟩,⟨⟨(R u96 Z801 96),Z5038,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u71 Z2010 71),(R Z5859 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2926 u128 128),Z7276,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4229 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5201 u90 90),Z917,Z917⟩,⟨(R (R Z2077 u100 100) u102 102),Z5994,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u121 Z2963 121),(R Z7465 u34 34),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4573 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5320 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2344 u125 125),Z6486,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,(R Z7797 u34 34),Z3388,Z3388⟩⟩,⟨⟨Z546,Z4769,Z546,Z546⟩,⟨(R u84 Z1428 84),(R Z5482 u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2613,(R Z6785 u34 34),Z2613,Z2613⟩,Z3710⟩,⟨⟨Z696,Z4934,Z696,Z696⟩,⟨(R u36 Z1823 36),(R Z5780 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2834,Z7048,Z2834,Z2834⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4275 u90 90) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),Z5221,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6086,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),(R Z7605 u34 34),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4646,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z5374 u90 90) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2429,(R Z6566 u28 28),Z2429,Z2429⟩,⟨Z3470,Z7823,Z3470,Z3470⟩⟩,⟨⟨Z577,(R Z4797 u90 90),Z577,Z577⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5506,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2664,(R Z6831 u34 34),Z2664,Z2664⟩,Z3762⟩,⟨⟨(R u71 Z736 71),Z4959,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1897,(R Z5826 u114 114),Z1897,Z1897⟩,⟨Z2863,Z7140,Z2863,Z2863⟩,Z4019⟩⟩,⟨⟨⟨Z141,(R Z4303 u90 90),Z141,Z141⟩,⟨(R Z1044 u29 29),(R Z5275 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u107 Z2241 107),(R Z6194 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3205 126),(R (R Z7689 u28 28) u34 34),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4688 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5398 u90 90),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6674,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3547⟩,⟨⟨Z594,(R Z4865 u106 106),Z594,Z594⟩,⟨(R u93 Z1592 93),(R (R Z5732 u102 102) u114 114),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u84 Z2710 84),Z6864,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3818⟩,⟨⟨Z785,(R Z5017 u106 106),Z785,Z785⟩,⟨Z1977,Z5845,Z1977,Z1977⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7249 u28 28) u34 34),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z4529 u102 102) u114 114),Z267,Z267⟩,⟨(R u30 Z1084 30),(R Z5299 u114 114),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6362 u28 28),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7744 u28 28) u34 34),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z477,Z4724,Z477,Z477⟩,⟨(R Z1363 u28 28),(R Z5414 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2505 u128 128),Z6743,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3645⟩,⟨⟨Z647,(R Z4893 u114 114),Z647,Z647⟩,⟨(R u65 Z1698 65),(R Z5763 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2766 u125 125),(R Z6951 u34 34),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3859⟩,⟨⟨(R u1 Z814 1),(R Z5042 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2018 71),Z5864,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z7288,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4107⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29202 ok29202)
