import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s23039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008918473160097803) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 16644882518) (lf 12953329823) (lf 12953329823)) (lf 1468216364241534982) (lf 141303956299961)) (node (node (lf 614411) (lf 8265123215508996046876) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 101164197281800) (lf 26941055131685) (lf 26941055131685)) (lf 7449731143) (lf 3490077)) (node (node (lf 10805715081) (lf 125359358738484) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 999900282413105174) (lf 12550856883) (lf 12550856883)) (lf 122610245001371) (lf 3342681)) (node (node (lf 120407060603027) (lf 109964048384064) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309487) (lf 101166210547750) (lf 105015911309487) (lf 105015911309487)) (lf 131407143297191) (lf 94566456066059))) (node (node (node (lf 1204357) (lf 125358956036107) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 126458870612064) (lf 15235063971) (lf 15235063971)) (lf 114362699792520) (lf 14093884496544902529086)) (node (node (lf 112711552835717) (lf 8043645201829859950636) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511117) (lf 7453178237092054122508) (lf 103915728511117) (lf 103915728511117)) (lf 123709085573325) (lf 3522861)) (node (node (lf 10403111059) (lf 1026926280371077174) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 7453250302382673575962) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 69825498701911) (lf 3285391)) (node (node (lf 51129505521685) (lf 126459139588160) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197744801) (lf 101166881636400) (lf 141300197744801) (lf 141300197744801)) (lf 129757540335786) (lf 100061329932299))) (node (node (node (lf 4630585349) (lf 16644866059) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 936831193717538838) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535388921869) (lf 3227913)) (node (node (lf 81605370723245044590002182) (lf 1117012565898772524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 909828289194442764) (lf 4228243495) (lf 4228243495)) (lf 6107586579) (lf 3375425)) (node (node (lf 1237015) (lf 1008906380545622070) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 828753601639006240) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 53332690018337) (lf 3359103)) (node (node (lf 846764701413179532) (lf 13422805078) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161584323) (lf 108863999901766) (lf 14161584323) (lf 14161584323)) (lf 16040911023) (lf 918839882200645643))) (node (node (node (lf 73735) (lf 125354794975260) (lf 73735) (lf 73735)) (node (lf 401417) (lf 999910175803162698) (lf 401417) (lf 401417)) (lf 114912724033677) (lf 3195157)) (node (node (lf 1187857) (lf 13422477364) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 828747003763834900) (lf 4362477613) (lf 4362477613)) (lf 48934106488855) (lf 3342663)) (node (node (lf 87970997764232) (lf 136352865140794) (lf 87970997764232) (lf 87970997764232)) (node (lf 12685107357) (lf 792723700276658212) (lf 12685107357) (lf 12685107357)) (lf 1876195) (lf 981870486713761803)) (node (node (lf 12819095707) (lf 1035947774753587276) (lf 12819095707) (lf 12819095707)) (node (lf 13758931139) (lf 8191291226307494019142) (lf 13758931139) (lf 13758931139)) (lf 2023651) (lf 13422911574)))) (node (node (node (node (lf 548869) (lf 112158642372619) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 1035951074228043866) (lf 15100813469) (lf 15100813469)) (lf 127007083520195) (lf 17181909176)) (node (node (lf 1663115) (lf 1117015863359963164) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 8191291192222633558024) (lf 26941055082509) (lf 26941055082509)) (lf 14966989007) (lf 3244321)) (node (node (lf 14027071633) (lf 15436906548) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 7674737329858134196246) (lf 12550824083) (lf 12550824083)) (lf 122060489179290) (lf 3473755)) (node (node (lf 120409073868947) (lf 109964048711744) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 8191246172719034187814) (lf 864796144299262110) (lf 864796144299262110)) (lf 1108012517094375590) (lf 9060401204))) (node (node (node (lf 1335431) (lf 136354072715354) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 16644866174) (lf 12013887651) (lf 12013887651)) (lf 12175202411205714526218) (lf 17248821441)) (node (node (lf 7527046280383705464964) (lf 1116998272247398444) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 6493992581253686394892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 123709085524113) (lf 3473717)) (node (node (lf 14161240211) (lf 981894682144096310) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 855785094605422618) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 105784551419033653416149022) (lf 3424627)) (node (node (lf 10478164980977407000588) (lf 126456723128384) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602264933595545776) (lf 8191246178216592326704) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 892973) (lf 136351656763446))) (node (node (node (lf 2483200005) (lf 15436144766) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 936836691275677728) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 51132727140365) (lf 3195149)) (node (node (lf 1433745) (lf 136354878292012) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 7305766414088694906892) (lf 12819243183) (lf 12819243183)) (lf 14698569923) (lf 3506497)) (node (node (lf 12282224791) (lf 136354878373942) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648923) (lf 101165807894560) (lf 103916399648923) (lf 103916399648923)) (lf 12986944728738600452128) (lf 3473791)) (node (node (lf 6375612447) (lf 119860190232666) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 114361558040656) (lf 15235342531) (lf 15235342531)) (lf 7449976881) (lf 981890277923356683))) (node (node (node (lf 1122439) (lf 1116994972638724124) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833034) (lf 8191029983444245594120) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 936861435992506508) (lf 3162391)) (node (node (lf 5435957261) (lf 15436677172) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 5903651740395191353366) (lf 864788446912544912) (lf 864788446912544912)) (lf 189122443157590) (lf 3375437)) (node (node (lf 101165808386184) (lf 102263037804602) (lf 101165808386184) (lf 101165808386184)) (node (lf 1564735) (lf 891813892295540772) (lf 1564735) (lf 1564735)) (lf 15504007363) (lf 136349911932956)) (node (node (lf 14966841503) (lf 126459139686476) (lf 14966841503) (lf 14966841503)) (lf 125907840344261) (lf 1859763) (lf 15436677255)))) (node (node (node (node (lf 286731) (lf 15436144726) (lf 286731) (lf 286731)) (node (lf 15101075617) (lf 136354744451162) (lf 15101075617) (lf 15101075617)) (lf 1035941177349128326) (lf 893021)) (node (node (lf 80999653353768227677749252) (lf 6863008545114027376684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 7010438364923710062604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 16040714443) (lf 3162411)) (node (node (lf 1812111379) (lf 16644030516) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 6272613645666841002010) (lf 1499191) (lf 1499191)) (lf 6241869901) (lf 3211615)) (node (node (lf 8043618171440365453450) (lf 126456722800704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 936849888971980842) (lf 35738356162593) (lf 35738356162593)) (lf 15906463915) (lf 15301246987))) (node (node (node (lf 1597579) (lf 125359358738443) (lf 1597579) (lf 1597579)) (node (lf 3557138469) (lf 792710508485935116) (lf 3557138469) (lf 3557138469)) (lf 13758980291) (lf 3260675)) (node (node (lf 139271) (lf 136352865026092) (lf 139271) (lf 139271)) (node (lf 8707709974640019669132) (lf 7010528436916257636364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1008921229322190992) (lf 3359035)) (node (node (lf 1243008891726479364) (lf 126456051712054) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622839) (lf 855768597501820954) (lf 16711622839) (lf 16711622839)) (lf 1008928926708908190) (lf 3219847)) (node (node (lf 103914386186389) (lf 126457529040972) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602263833815416992) (lf 891817192172601406) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1941677) (lf 864793387331960843))) (node (node (node (lf 11074084997) (lf 8043555121041219354652) (lf 11074084997) (lf 11074084997)) (node (lf 2617548809) (lf 101166210785318) (lf 2617548809) (lf 2617548809)) (lf 100344827939107644646129676) (lf 3211535)) (node (node (lf 1695883) (lf 136351656099892) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 7453376395475658784780) (lf 16040452267) (lf 16040452267)) (lf 1720468) (lf 3195205)) (node (node (lf 12416376981) (lf 8043645209526441345082) (lf 12416376981) (lf 12416376981)) (node (lf 102816351084699) (lf 8191246169420499304480) (lf 102816351084699) (lf 102816351084699)) (lf 141302345375905) (lf 774704900767711243)) (node (node (lf 4228112407) (lf 123158725116000) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 130854232637528) (lf 1613893) (lf 1613893)) (lf 663601) (lf 136352327852096))) (node (node (node (lf 1122313) (lf 125357748617244) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 828752500516749320) (lf 102815948431523) (lf 102815948431523)) (lf 1695823) (lf 3326231)) (node (node (lf 3288604689) (lf 123151745466420) (lf 3288604689) (lf 3288604689)) (node (lf 105564995960976) (lf 7010483406417541988374) (lf 105564995960976) (lf 105564995960976)) (lf 52232909840411) (lf 3211601)) (node (node (lf 50031738707987) (lf 1117015865373229114) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 828755801064947750) (lf 69823216705591) (lf 69823216705591)) (lf 130307497435301) (lf 85770362912779)) (node (node (lf 53328528777233) (lf 126458467663958) (lf 53328528777233) (lf 53328528777233)) (lf 125907571875973) (lf 2023543) (lf 16644636811)))) (node (node (node (node (lf 548899) (lf 9060728918) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 136354072608858) (lf 3422904355) (lf 3422904355)) (lf 114912455598217) (lf 1941693)) (node (node (lf 95118293082253) (lf 7084387488397454164012) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 8781325796003048243212) (lf 95119232770189) (lf 95119232770189)) (lf 1712209) (lf 3391789)) (node (node (lf 10134659219) (lf 1035930181090885686) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 6272640667264605274138) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6241755165) (lf 3375457)) (node (node (lf 18143888236557) (lf 1026940574693539904) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421873) (lf 855785096081817648) (lf 106115691421873) (lf 106115691421873)) (lf 15235375275) (lf 8456142859))) (node (node (node (lf 7158066364012550996100) (lf 123154363039840) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 936825696159399948) (lf 125355869642914) (lf 125355869642914)) (lf 14698504387) (lf 3482023)) (node (node (lf 253963) (lf 126455380623404) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 8781415867995595816972) (lf 4228259887) (lf 4228259887)) (lf 6107619411) (lf 3506491)) (node (node (lf 10537312389) (lf 1026940574022451254) (lf 10537312389) (lf 10537312389)) (node (lf 34638576115739) (lf 7674755346455666966554) (lf 34638576115739) (lf 34638576115739)) (lf 122610177917086) (lf 3441021)) (node (node (lf 720662262378037388) (lf 123158724870230) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 999903583229689918) (lf 5033746499) (lf 5033746499)) (lf 1957999) (lf 981886979388424203))) (node (node (node (lf 13221601413) (lf 864776894657495068) (lf 13221601413) (lf 13221601413)) (node (lf 319497) (lf 936853183950094398) (lf 319497) (lf 319497)) (lf 114912724082829) (lf 3326223)) (node (node (lf 1433759) (lf 136351924568116) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8191264172823892541452) (lf 1450033) (lf 1450033)) (lf 48934106587207) (lf 3162439)) (node (node (lf 10805747849) (lf 1116998273186922554) (lf 10805747849) (lf 10805747849)) (node (lf 846779546229620890) (lf 828755800930730020) (lf 846779546229620890) (lf 846779546229620890)) (lf 1153045214564843680) (lf 864776894657298443)) (node (node (lf 10805829783) (lf 16644882632) (lf 10805829783) (lf 10805829783)) (node (lf 178125514752004) (lf 8191291221909447508030) (lf 178125514752004) (lf 178125514752004)) (lf 974899) (lf 112163608428555))) (node (node (node (lf 1138699) (lf 1026932875696111644) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 828759097586614280) (lf 12550791339) (lf 12550791339)) (lf 7449747535) (lf 3375389)) (node (node (lf 9731940489) (lf 125358956036148) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 8191102048734865047574) (lf 3959857203) (lf 3959857203)) (lf 104576584816600607743361050) (lf 3408215)) (node (node (lf 87421711769747) (lf 136354878406714) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405495) (lf 882806693175001126) (lf 106115691405495) (lf 106115691405495)) (lf 129757741613220) (lf 94563771711499)) (node (node (lf 87046201075363972919820304) (lf 136354475016278) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 15369543813) (lf 16712130791) (lf 13422911614))))) (node (node (node (node (node (lf 90117) (lf 125358016397323) (lf 90117) (lf 90117)) (node (lf 123708011454623) (lf 15436070998) (lf 123708011454623) (lf 123708011454623)) (lf 1468220762757849094) (lf 17181909238)) (node (node (lf 1155211) (lf 1026940572277620764) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 8191210127429340741640) (lf 26941055131661) (lf 26941055131661)) (lf 7449862223) (lf 3522845)) (node (node (lf 11879456905) (lf 126458870366260) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 7305766419586253045782) (lf 12282388643) (lf 12282388643)) (lf 120410684874907) (lf 3359067)) (node (node (lf 120409073885339) (lf 125357748912192) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 999900283486847014) (lf 105015911309471) (lf 105015911309471)) (lf 1108016365720846534) (lf 100059182432267))) (node (node (node (lf 1335429) (lf 136354072313863) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 136354475262048) (lf 11476983971) (lf 11476983971)) (lf 114362699776136) (lf 14093884496544902398014)) (node (node (lf 112711552966797) (lf 8265006130714777223212) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 8191048000041778364428) (lf 130304007577741) (lf 130304007577741)) (lf 123709085573321) (lf 3375413)) (node (node (lf 12013723795) (lf 1035933479625818166) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7674611231267590848538) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 69825498701903) (lf 3457393)) (node (node (lf 10477894764999764770828) (lf 136354744238144) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557105825) (lf 999900284157935664) (lf 106115557105825) (lf 106115557105825)) (lf 130857051963562) (lf 981884780365135879))) (node (node (node (lf 1409392645) (lf 16644866187) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 765696607303057434) (lf 100617059360931) (lf 100617059360931)) (lf 42336231399437) (lf 3260681)) (node (node (lf 1187979) (lf 1026943871886295084) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 936849886958714892) (lf 7449600047) (lf 7449600047)) (lf 1794259) (lf 3408193)) (node (node (lf 10256632915856606773254) (lf 126459139506230) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104749883086422042) (lf 828755800662294560) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 53332689952801) (lf 3383707)) (node (node (lf 2214846491) (lf 1008926176720978010) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 999907981276201030) (lf 15235326147) (lf 15235326147)) (lf 131407076245678) (lf 105562176667712))) (node (node (node (lf 188423) (lf 136349911253020) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 999913474338046032) (lf 1400875) (lf 1400875)) (lf 130306155323533) (lf 3227925)) (node (node (lf 1140957193) (lf 119860189937716) (lf 1140957193) (lf 1140957193)) (node (lf 532529) (lf 828750302298767380) (lf 532529) (lf 532529)) (lf 47834326425623) (lf 3162443)) (node (node (lf 101165808402580) (lf 109963646058554) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953559213) (lf 8191147092427720228900) (lf 12953559213) (lf 12953559213)) (lf 15369789635) (lf 981870490002604060)) (node (node (lf 14966579355) (lf 1117012568046256204) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 999913472794493008) (lf 125907840311491) (lf 125907840311491)) (lf 2023635) (lf 123158725222496)))) (node (node (node (node (lf 155655) (lf 119855827861590) (lf 155655) (lf 155655)) (node (lf 123705863938193) (lf 1117015867520712794) (lf 123705863938193) (lf 123705863938193)) (lf 127007486189767) (lf 1040507)) (node (node (lf 1155085) (lf 136354743943196) (lf 1155085) (lf 1155085)) (node (lf 11068262641749675245580) (lf 999873890375893000) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 16040730831) (lf 3277089)) (node (node (lf 14027202705) (lf 16644866100) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703204) (lf 8191246163922941165590) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 120410617757850) (lf 3490139)) (node (node (lf 6862900449933387776138) (lf 1026932878112030784) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144030826654) (lf 999890383050309670) (lf 864796144030826654) (lf 864796144030826654)) (lf 1108016365720617126) (lf 119852807651339))) (node (node (node (lf 1597575) (lf 119855828156506) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 16644882558) (lf 15235113123) (lf 15235113123)) (lf 12175256455500754599946) (lf 141303889002688)) (node (node (lf 7527046286980976582794) (lf 864785694911365164) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 828753600296828940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1008921229322191048) (lf 3522869)) (node (node (lf 1220629) (lf 125357748830262) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 909828290133966874) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 105785658228184424664121374) (lf 3252619)) (node (node (lf 88521223397525) (lf 136352327778368) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595545760) (lf 8191291214212866113584) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7315497005) (lf 136351656099851))) (node (node (node (lf 4630683653) (lf 16644104318) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 999887086058979360) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 59928820162573) (lf 3244301)) (node (node (lf 1695889) (lf 837769590141796404) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 7453340366678639755276) (lf 16040468655) (lf 16040468655)) (lf 14698569875) (lf 3522881)) (node (node (lf 819742003734659206) (lf 126456052039734) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916399583387) (lf 7674701306558673305632) (lf 103916399583387) (lf 103916399583387)) (lf 141302345490641) (lf 3506559)) (node (node (lf 2080595991) (lf 125359359590496) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 999913478834339920) (lf 14161633475) (lf 14161633475)) (lf 909393) (lf 981890281211904064))) (node (node (node (lf 1237127) (lf 8043645193033766928412) (lf 1237127) (lf 1237127)) (node (lf 10994520702000933650442) (lf 8191047997842755108872) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1062963875027697804) (lf 3211543)) (node (node (lf 2214731785) (lf 16644636724) (lf 2214731785) (lf 2214731785)) (node (lf 105564995961004) (lf 6272586621870053474326) (lf 105564995961004) (lf 105564995961004)) (lf 23086178390) (lf 3457357)) (node (node (lf 1269787) (lf 1026940574290886714) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 936849888569327652) (lf 35738356244535) (lf 35738356244535)) (lf 15504007331) (lf 136349911056395)) (node (node (lf 8191210140627843104918) (lf 136354744336460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 112713432342661) (lf 1728691) (lf 15436677131)))) (node (node (node (node (lf 548875) (lf 15436177494) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 125358956331098) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 114912455614661) (lf 1711434936395595868)) (node (node (lf 81000833945388945089052676) (lf 7084369473998944649260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786243596) (lf 7453160222693544607756) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14966972615) (lf 3195179)) (node (node (lf 1812127763) (lf 837769592020877366) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 828750302701420570) (lf 30239992635415) (lf 30239992635415)) (lf 6241869853) (lf 3244383)) (node (node (lf 8043618172539877081226) (lf 136352327450688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 999900283755282474) (lf 175926223028272) (lf 175926223028272)) (lf 16040878283) (lf 16644104244))) (node (node (node (lf 1335443) (lf 126458870685792) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 855760903269236748) (lf 125905692565667) (lf 125905692565667)) (lf 14698520779) (lf 3285391)) (node (node (lf 385041) (lf 109962706534444) (lf 385041) (lf 385041)) (node (lf 8707709976289488437388) (lf 7305676342096147333132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1008921229322158224) (lf 3391803)) (node (node (lf 10537312403) (lf 136351656362038) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 8191210137324945391642) (lf 16711688377) (lf 16711688377)) (lf 123160269373598) (lf 3375485)) (node (node (lf 103914386186381) (lf 136353133690956) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 909831590682116158) (lf 1597507) (lf 1597507)) (lf 15906676941) (lf 918836583665713163))) (node (node (node (lf 13221568645) (lf 1026915283509805084) (lf 13221568645) (lf 13221568645)) (node (lf 319525) (lf 101166210834470) (lf 319525) (lf 319525)) (lf 100344827939109294114897932) (lf 3244303)) (node (node (lf 1302663) (lf 864793387331960884) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 7674737324360576057356) (lf 12819226791) (lf 12819226791)) (lf 14094467220) (lf 3227973)) (node (node (lf 10805764233) (lf 8265006138411358617658) (lf 10805764233) (lf 10805764233)) (node (lf 855787295844221098) (lf 999887084515426336) (lf 855787295844221098) (lf 855787295844221098)) (lf 140752589668560) (lf 85765396856843)) (node (node (lf 6375596055) (lf 15436906696) (lf 6375596055) (lf 6375596055)) (node (lf 178125984538690) (lf 891817185730150462) (lf 178125984538690) (lf 178125984538690)) (lf 1657385143260282928) (lf 136352327270411))) (node (node (node (lf 1188959098322862084) (lf 136352864895004) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611234467) (lf 6494001586253917896712) (lf 11611234467) (lf 11611234467)) (lf 5436465227) (lf 3162395)) (node (node (lf 5436088337) (lf 15435743284) (lf 5436088337) (lf 5436088337)) (node (lf 105564995944592) (lf 8191075027137100775446) (lf 105564995944592) (lf 105564995944592)) (lf 104576584825608357357961290) (lf 3244369)) (node (node (lf 85231410240267290920763402) (lf 1008908579568877626) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705567) (lf 828759099599880230) (lf 69823216705567) (lf 69823216705567)) (lf 129757741859012) (lf 819749693805658123)) (node (node (lf 53330676293661) (lf 136354072313942) (lf 53330676293661) (lf 53330676293661)) (lf 15369609413) (lf 8523800663) (lf 13422804999)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456421387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 136354744500320) (lf 11208532131) (lf 11208532131)) (lf 114362699792580) (lf 17181802684)) (node (node (lf 112711552868493) (lf 8043618180232095678508) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511141) (lf 6272586616372495335436) (lf 103915728511141) (lf 103915728511141)) (lf 6510223437) (lf 3440941)) (node (node (lf 10403094675) (lf 1116994974383554614) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 828753601236353050) (lf 105015777091763) (lf 105015777091763)) (lf 1826911) (lf 3408225)) (node (node (lf 51129505521691) (lf 1035947773948280896) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691421857) (lf 891813893100847152) (lf 106115691421857) (lf 106115691421857)) (lf 130857723248842) (lf 837769590141796363))) (node (node (node (lf 872488965) (lf 123153758814219) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 999876090942701580) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8043708269824413548682) (lf 3383707)) (node (node (lf 385035) (lf 8265123224305089069100) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 828759097855049740) (lf 7449485359) (lf 7449485359)) (lf 5839151171) (lf 3522875)) (node (node (lf 1286293) (lf 1035947773277192246) (lf 1286293) (lf 1286293)) (node (lf 34638576050203) (lf 8191291202118238208026) (lf 34638576050203) (lf 34638576050203)) (lf 1843297) (lf 3473789)) (node (node (lf 846764701413228692) (lf 15302459478) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 6644359235) (lf 909834889216999492) (lf 6644359235) (lf 6644359235)) (lf 8523735119) (lf 125356808290315))) (node (node (node (lf 11074183301) (lf 918820090991247388) (lf 11074183301) (lf 11074183301)) (node (lf 3288637449) (lf 936857581996605510) (lf 3288637449) (lf 3288637449)) (lf 112713566560397) (lf 3457297)) (node (node (lf 1695903) (lf 109964048203828) (lf 1695903) (lf 1695903)) (node (lf 4362477615) (lf 8781559983183671934988) (lf 4362477615) (lf 4362477615)) (lf 52232775721031) (lf 3211591)) (node (node (lf 12416458901) (lf 109963645730874) (lf 12416458901) (lf 12416458901)) (node (lf 855786745484361882) (lf 828759099465662500) (lf 855786745484361882) (lf 855786745484361882)) (lf 140752589553824) (lf 918820090991050763)) (node (node (lf 12819112095) (lf 15436677246) (lf 12819112095) (lf 12819112095)) (node (lf 178125984538628) (lf 999903577189843006) (lf 178125984538628) (lf 178125984538628)) (lf 1007667) (lf 13422477319))) (node (node (node (lf 106507) (lf 1117004868243521564) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 7010555456314998652936) (lf 12550758563) (lf 12550758563)) (lf 5302214727) (lf 3391773)) (node (node (lf 10805715085) (lf 126458467663924) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 855785094336987158) (lf 3959873587) (lf 3959873587)) (lf 104576584825607806998102042) (lf 3178841)) (node (node (lf 102815008792731) (lf 126456320475194) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405487) (lf 891813892429758502) (lf 106115691405487) (lf 106115691405487)) (lf 131407143526599) (lf 981879282806915083)) (node (node (lf 10625756967207516225552) (lf 15436906582) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 8412634141899923931268) (lf 16712130743) (lf 112159246434380))))) (node (node (node (node (node (lf 155653) (lf 136353133158476) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 16644030550) (lf 10805813393) (lf 10805813393)) (lf 12027664488512300269574) (lf 140754200477880)) (node (node (lf 1269899) (lf 1117012564825030684) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 7674737322161552801800) (lf 24741897609229) (lf 24741897609229)) (lf 14027448523) (lf 3178785)) (node (node (lf 14026940553) (lf 136354475016244) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 855766398478565398) (lf 12282388627) (lf 12282388627)) (lf 122060489244874) (lf 3391835)) (node (node (lf 120407194820755) (lf 126457260539968) (lf 120407194820755) (lf 120407194820755)) (node (lf 864796144299327662) (lf 1071957877524906022) (lf 864796144299327662) (lf 864796144299327662)) (lf 1108016365720846502) (lf 102258474123275))) (node (node (node (lf 1597573) (lf 136354072682586) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 16644882660) (lf 12013854883) (lf 12013854883)) (lf 1663051) (lf 17249018081)) (node (node (lf 6346382602072256233604) (lf 1026926279699988524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 8781343810401557757964) (lf 103915460010125) (lf 103915460010125)) (lf 123709085556937) (lf 3391797)) (node (node (lf 14161207443) (lf 1116998272918487094) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8191120065332397817882) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 69825364451415) (lf 3482023)) (node (node (lf 10478164982626875818004) (lf 125357211500608) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197630113) (lf 7453340386469849055280) (lf 141300197630113) (lf 141300197630113)) (lf 1941613) (lf 981884780365135883))) (node (node (node (lf 2483134469) (lf 15301853195) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 909811795379175450) (lf 127005875298467) (lf 127005875298467)) (lf 59928820162629) (lf 3326217)) (node (node (lf 1187975) (lf 136354744074284) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 999900281742016524) (lf 11879702699) (lf 11879702699)) (lf 1728707) (lf 3440961)) (node (node (lf 10256777031044682629126) (lf 136354744156214) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105016045559979) (lf 855785095008075808) (lf 105016045559979) (lf 105016045559979)) (lf 53332287299617) (lf 3408255)) (node (node (lf 2214846487) (lf 125358956937306) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1071965575314260038) (lf 13624729795) (lf 13624729795)) (lf 909421) (lf 105558888153099))) (node (node (node (lf 319495) (lf 8043600157037493141532) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1071971068376105040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 130305886822541) (lf 3277077)) (node (node (lf 2214731789) (lf 123158724870196) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 6493992585651732906004) (lf 106114751783085) (lf 106114751783085)) (lf 52232641372183) (lf 3195211)) (node (node (lf 101165137297544) (lf 8043699252721969889338) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953559197) (lf 8781442902787499622436) (lf 12953559197) (lf 12953559197)) (lf 15369789603) (lf 1008892084880637963)) (node (node (lf 12819095703) (lf 1026943874033778764) (lf 12819095703) (lf 12819095703)) (lf 15369543875) (lf 2023603) (lf 15302459527)))) (node (node (node (node (lf 548871) (lf 119852807929867) (lf 548871) (lf 548871)) (node (lf 123708011454621) (lf 1008926171754922074) (lf 123708011454621) (lf 123708011454621)) (lf 927851487757353094) (lf 1007707)) (node (node (lf 42333143932933) (lf 136354878160924) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068532859376786292772) (lf 828743704692031500) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 13893198023) (lf 3326241)) (node (node (lf 1204243) (lf 15301853236) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 7674755344256643710998) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 999919527894007962) (lf 3539291)) (node (node (lf 8043492070650799079562) (lf 981890277923536960) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 860289795624386718) (lf 7453277332776530870314) (lf 860289795624386718) (lf 860289795624386718)) (lf 16040960227) (lf 119856096297012))) (node (node (node (lf 1204363) (lf 119855223881739) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 999873891919446024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13893214411) (lf 3162371)) (node (node (lf 7527046286980775231620) (lf 109962706206764) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 7453232280287582666764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8265082710607389065360) (lf 3359031)) (node (node (lf 29139004465171) (lf 126457260458038) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 999900282681540634) (lf 12953526455) (lf 12953526455)) (lf 123710025195679) (lf 3449251)) (node (node (lf 88521223397517) (lf 112163608510540) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595480224) (lf 999895880608448560) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1941733) (lf 100064618856502))) (node (node (node (lf 9463472261) (lf 16644030475) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 792723702222815268) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 100344827939109294114947140) (lf 3326221)) (node (node (lf 1302667) (lf 864791188308672564) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 8191210129628363997196) (lf 11745452199) (lf 11745452199)) (lf 14161584277) (lf 3547567)) (node (node (lf 10805764245) (lf 136351656689718) (lf 10805764245) (lf 10805764245)) (node (lf 105015911276699) (lf 855771896036704288) (lf 105015911276699) (lf 105015911276699)) (lf 123710025113761) (lf 3539327)) (node (node (lf 4228112411) (lf 126458871218272) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1071971072872398928) (lf 15235375299) (lf 15235375299)) (lf 909361) (lf 1008911876090232843))) (node (node (node (lf 1368199) (lf 109961632464924) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 6125057697579801018376) (lf 102816082665643) (lf 102816082665643)) (lf 1062962225558880396) (lf 3227927)) (node (node (lf 3288473609) (lf 1008918473160097844) (lf 3288473609) (lf 3288473609)) (node (lf 97318457409680) (lf 7010456384819777716246) (lf 97318457409680) (lf 97318457409680)) (lf 23086235737) (lf 3490125)) (node (node (lf 50031738724379) (lf 1117012566838296634) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 999900283352629284) (lf 69823350956091) (lf 69823350956091)) (lf 1859779) (lf 136349911965724)) (node (node (lf 1318945) (lf 136354878554188) (lf 1318945) (lf 1318945)) (lf 15369576645) (lf 135255098540210) (lf 16644636807)))) (node (node (node (node (lf 286739) (lf 16644104278) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 136354878668890) (lf 1335331) (lf 1335331)) (lf 110514274869385) (lf 2105581)) (node (node (lf 81000834017446539126980612) (lf 1026920782141767724) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 7674521151578461880332) (lf 97318390292645) (lf 97318390292645)) (lf 16040714439) (lf 3309867)) (node (node (lf 3422740499) (lf 8264979114614571089974) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 7010483408616565243930) (lf 34638307581975) (lf 34638307581975)) (lf 6510321741) (lf 3318163)) (node (node (lf 1286173) (lf 105561572687936) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 7453340383171314171946) (lf 175926223028256) (lf 175926223028256)) (lf 16040878251) (lf 16643424267))) (node (node (node (lf 1597587) (lf 136354475335776) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 891789700288266252) (lf 125905692565637) (lf 125905692565637)) (lf 13893198019) (lf 3350935)) (node (node (lf 647185) (lf 8043699245025388494892) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 7453250294686092181516) (lf 1433647) (lf 1433647)) (lf 1008921229187940496) (lf 3440955)) (node (node (lf 1220755) (lf 100064014549046) (lf 1220755) (lf 1220755)) (node (lf 136352328261814) (lf 7674737332057157451802) (lf 136352328261814) (lf 136352328261814)) (lf 1008928926708908190) (lf 3391869)) (node (node (lf 88521223348365) (lf 112163608838220) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 936853188446388286) (lf 4765294659) (lf 4765294659)) (lf 15906676909) (lf 102263641784378))) (node (node (node (lf 10000375941) (lf 819740897712701468) (lf 10000375941) (lf 10000375941)) (node (lf 3288653833) (lf 909820591472197674) (lf 3288653833) (lf 3288653833)) (lf 114912724082885) (lf 3260687)) (node (node (lf 1433735) (lf 109963645501492) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 8191246158425383026700) (lf 16040452263) (lf 16040452263)) (lf 14094467220) (lf 3260741)) (node (node (lf 12416458903) (lf 1026926280639512634) (lf 12416458903) (lf 12416458903)) (node (lf 855787295844221082) (lf 6494001601647080685604) (lf 855787295844221082) (lf 855787295844221082)) (lf 123709957996704) (lf 819740897712504843)) (node (node (lf 6375858207) (lf 16644866248) (lf 6375858207) (lf 6375858207)) (node (lf 1459208065340948484) (lf 8191246185913173721150) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 958547) (lf 105562176995392))) (node (node (node (lf 13490069641) (lf 109961632792604) (lf 13490069641) (lf 13490069641)) (node (lf 12550774955) (lf 828753600028393480) (lf 12550774955) (lf 12550774955)) (lf 5436465223) (lf 3195163)) (node (node (lf 5436219409) (lf 8456421428) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 6493992586751244533782) (lf 1466419) (lf 1466419)) (lf 104576584825608357357961242) (lf 3260753)) (node (node (lf 85232590831888008332066826) (lf 136354744188986) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216672815) (lf 7010555472807673069606) (lf 69823216672815) (lf 69823216672815)) (lf 129757741858980) (lf 837764092583575563)) (node (node (lf 10625612834976808796176) (lf 125359358738518) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 13758931077) (lf 8523800631) (lf 13422878846)))) (node (node (node (node (lf 1106053) (lf 1008926169741606923) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 125359358984288) (lf 11476967587) (lf 11476967587)) (lf 936859236700815496) (lf 69826438225983)) (node (node (lf 95118293049477) (lf 837764097147093036) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 828747003226963980) (lf 97318390243469) (lf 97318390243469)) (lf 12396644407632502292496) (lf 3457325)) (node (node (lf 12013707411) (lf 864791189785149494) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 828755800259641370) (lf 105015777091735) (lf 105015777091735)) (lf 53332690034775) (lf 3490145)) (node (node (lf 15944730714125) (lf 1117012567240949824) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 909828291610361904) (lf 106115691323553) (lf 106115691323553)) (lf 130857723248810) (lf 864791188308672523))) (node (node (node (lf 1409359877) (lf 15436906507) (lf 1409359877) (lf 1409359877)) (node (lf 125355399856260) (lf 1071933685383413772) (lf 125355399856260) (lf 125355399856260)) (lf 1679437) (lf 3178761)) (node (node (lf 385055) (lf 1026940573351362604) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 855785093665898508) (lf 4228243499) (lf 4228243499)) (lf 5839151123) (lf 3162431)) (node (node (lf 1220741) (lf 1117012566569861174) (lf 1220741) (lf 1220741)) (node (lf 11585104751532957909034) (lf 8781587012478017601562) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 53332690051153) (lf 3506557)) (node (node (lf 846764701413228684) (lf 15436677206) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13356277955) (lf 936856486981271620) (lf 13356277955) (lf 13356277955)) (lf 8523735087) (lf 136351924568075))) (node (node (node (lf 13221666949) (lf 981870486713958428) (lf 13221666949) (lf 13221666949)) (node (lf 401445) (lf 999907976779907142) (lf 401445) (lf 401445)) (lf 130305886871693) (lf 3424531)) (node (node (lf 1695919) (lf 981890277923356724) (lf 1695919) (lf 1695919)) (node (lf 4362477613) (lf 8191291194421656813580) (lf 4362477613) (lf 4362477613)) (lf 65427317923927) (lf 3227975)) (node (node (lf 12416360585) (lf 1008916280176803898) (lf 12416360585) (lf 12416360585)) (node (lf 12953559227) (lf 7231916400593078714404) (lf 12953559227) (lf 12953559227)) (lf 1859683) (lf 85770967367708)) (node (node (lf 14966595743) (lf 16644636798) (lf 14966595743) (lf 14966595743)) (node (lf 13490495683) (lf 7674737355146901635140) (lf 13490495683) (lf 13490495683)) (lf 679987) (lf 13422878806))) (node (node (node (lf 221195) (lf 981870486714236956) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 855785093397463048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6375989323) (lf 3440925)) (node (node (lf 11879456909) (lf 136354072313908) (lf 11879456909) (lf 11879456909)) (node (lf 3959840803) (lf 936849887629803542) (lf 3959840803) (lf 3959840803)) (lf 122610245066955) (lf 3227993)) (node (node (lf 120407194837147) (lf 136351925125178) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405471) (lf 909828290939273254) (lf 106115691405471) (lf 106115691405471)) (lf 131407143526567) (lf 1008900880973791243)) (node (node (lf 10805829789) (lf 16644866134) (lf 10805829789) (lf 10805829789)) (lf 1630279) (lf 16577781943) (lf 112155958018059))))) (node (node (node (node (node (lf 286725) (lf 136353132675083) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 1026943874973302874) (lf 12953329821) (lf 12953329821)) (lf 113812943986883) (lf 16712122552)) (node (node (lf 1400971) (lf 1026943870812553244) (lf 1400971) (lf 1400971)) (node (lf 59926403964965) (lf 8191246156226359771144) (lf 59926403964965) (lf 59926403964965)) (lf 14027448519) (lf 3211553)) (node (node (lf 11879587985) (lf 123153758814260) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 8191210135125922136086) (lf 12550824099) (lf 12550824099)) (lf 122060489244826) (lf 3440987)) (node (node (lf 120409073901723) (lf 136352865189952) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299327646) (lf 8191210143922015158310) (lf 864796144299327646) (lf 864796144299327646)) (lf 1071983720075411622) (lf 105557411659787))) (node (node (node (lf 1138823) (lf 136354072313867) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 15436906622) (lf 15235080355) (lf 15235080355)) (lf 99739700883462732043010058) (lf 17249018049)) (node (node (lf 7526974222789667537028) (lf 1035933478954729516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 828750301761896460) (lf 130303739076749) (lf 130303739076749)) (lf 114912724066449) (lf 3424565)) (node (node (lf 12013756563) (lf 109963377295414) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 7674638252865355120666) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69825364451407) (lf 3359091)) (node (node (lf 10478164982626875817996) (lf 136354878455872) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7121298999747529801888) (lf 8191210149419573297200) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 893005) (lf 1008906378532012043))) (node (node (node (lf 4630618117) (lf 16644882571) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 936833392740794394) (lf 819750800901554310) (lf 819750800901554310)) (lf 44535388872717) (lf 3178765)) (node (node (lf 1302673) (lf 125355869323308) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 1071957875780075532) (lf 11879702695) (lf 11879702695)) (lf 1728659) (lf 3473729)) (node (node (lf 12282159251) (lf 125356540411958) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559963) (lf 909828290536620064) (lf 105016045559963) (lf 105016045559963)) (lf 12986944728738600517712) (lf 3441023)) (node (node (lf 4228128799) (lf 136354073215066) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 936859785516154954) (lf 14161600707) (lf 14161600707)) (lf 7449976913) (lf 981890277923356679))) (node (node (node (lf 581639) (lf 8043618171436002656284) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 1071978764957499486) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1062963875027697860) (lf 3326229)) (node (node (lf 3288473613) (lf 15302459444) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 828753600833699860) (lf 106114751766673) (lf 106114751766673)) (lf 103367511432038389123694614) (lf 3342667)) (node (node (lf 101165808402568) (lf 126456320147514) (lf 101165808402568) (lf 101165808402568)) (node (lf 12684992669) (lf 855785095276511268) (lf 12684992669) (lf 12684992669)) (lf 1892579) (lf 125354794778635)) (node (node (lf 14966579351) (lf 1117015866581188684) (lf 14966579351) (lf 14966579351)) (lf 13758963909) (lf 1859795) (lf 15302459531)))) (node (node (node (node (lf 155659) (lf 123151745466379) (lf 155659) (lf 155659)) (node (lf 12953329809) (lf 126459139801178) (lf 12953329809) (lf 12953329809)) (lf 1035941177416278150) (lf 1007675)) (node (node (lf 42334217805837) (lf 981879282806980652) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786292748) (lf 6272568601973985820684) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 14966972619) (lf 3260711)) (node (node (lf 1543675923) (lf 16644882484) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461588500) (lf 8191291199919214952470) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 6510321755) (lf 3162463)) (node (node (lf 8043618172539944263818) (lf 125357211172928) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 909828291207708714) (lf 1581121) (lf 1581121)) (lf 16040960203) (lf 123154631229492))) (node (node (node (lf 1335435) (lf 125359359058016) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 693631316683603980) (lf 1351717) (lf 1351717)) (lf 120410282221763) (lf 3195139)) (node (node (lf 139275) (lf 125357748748332) (lf 139275) (lf 139275)) (node (lf 8707709976289488486540) (lf 828755799320117260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 941365585509941392) (lf 3424567)) (node (node (lf 10182836931262867980292) (lf 136352865108022) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136902151184567) (lf 7674701303260138422298) (lf 136902151184567) (lf 136902151184567)) (lf 123160269373646) (lf 3187075)) (node (node (lf 86322065875085) (lf 125358017413196) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933327044768) (lf 882809992917844030) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1941709) (lf 100064014286859))) (node (node (node (lf 10000343173) (lf 774704901304713244) (lf 10000343173) (lf 10000343173)) (node (lf 3288653861) (lf 792723702625468452) (lf 3288653861) (lf 3288653861)) (lf 100344827939109294114947084) (lf 3162383)) (node (node (lf 1433739) (lf 125356539822132) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 8191237151226128269324) (lf 12819226795) (lf 12819226795)) (lf 1720516) (lf 3178821)) (node (node (lf 10134659209) (lf 864793388808405050) (lf 10134659209) (lf 10134659209)) (node (lf 105015911211163) (lf 8191210140623480274976) (lf 105015911211163) (lf 105015911211163)) (lf 141302345490593) (lf 85771235328007)) (node (node (lf 6375596059) (lf 136354475868256) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 122058139484248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7449747505) (lf 125357210992651))) (node (node (node (lf 1630343) (lf 1008916278163537948) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 6493992579054663139336) (lf 11745468587) (lf 11745468587)) (lf 1062963875027648652) (lf 3277079)) (node (node (lf 5435957257) (lf 119852807929908) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 7674539171474529533974) (lf 864788446912544912) (lf 864788446912544912)) (lf 1794139) (lf 3178833)) (node (node (lf 50031738740763) (lf 1026943872825819194) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956087) (lf 1071957877390688292) (lf 69823350956087) (lf 69823350956087)) (lf 1859747) (lf 85770967695388)) (node (node (lf 53328528793629) (lf 125358956036182) (lf 53328528793629) (lf 53328528793629)) (lf 13490495621) (lf 958517) (lf 16644636683)))) (node (node (node (node (lf 548883) (lf 16643702795) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 126458467958874) (lf 2885984291) (lf 2885984291)) (lf 114912455614601) (lf 2105533)) (node (node (lf 95117487743109) (lf 819749698637578284) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 8191029985643268849676) (lf 97318390292621) (lf 97318390292621)) (lf 16040845519) (lf 3375405)) (node (node (lf 82814444134824463330082835) (lf 1026922981836144694) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11437512784544503578662) (lf 7453223280784909303834) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510321693) (lf 3342687)) (node (node (lf 18143888236565) (lf 8265123235300205346880) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 8191210146121038413866) (lf 175926222913568) (lf 175926222913568)) (lf 16040681643) (lf 9060728884))) (node (node (node (lf 1597603) (lf 136354475016203) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 909804098797781004) (lf 94569074278532) (lf 94569074278532)) (lf 14698537163) (lf 3449251)) (node (node (lf 90119) (lf 1026932876769853484) (lf 90119) (lf 90119)) (node (lf 3288719403) (lf 8191120057635816423436) (lf 3288719403) (lf 3288719403)) (lf 1728595) (lf 3473723)) (node (node (lf 10537312403) (lf 8265123229802647207990) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 8191246166121964421146) (lf 1531963) (lf 1531963)) (lf 123160269275294) (lf 3416479)) (node (node (lf 103914654638221) (lf 119860189937750) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 104465953390654) (lf 5033730115) (lf 5033730115)) (lf 15906480301) (lf 102260353220619))) (node (node (node (lf 11074117765) (lf 837755296490618908) (lf 11074117765) (lf 11074117765)) (node (lf 401447) (lf 999895882152001584) (lf 401447) (lf 401447)) (lf 130306155323595) (lf 3293455)) (node (node (lf 1695879) (lf 981886979388424244) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 8781541968785162420236) (lf 16040583343) (lf 16040583343)) (lf 1605780) (lf 3342661)) (node (node (lf 12416376969) (lf 1035933479894253626) (lf 12416376969) (lf 12416376969)) (node (lf 855787295844155546) (lf 828753601907441700) (lf 855787295844155546) (lf 855787295844155546)) (lf 140752589668512) (lf 837755296490422283)) (node (node (lf 10805829787) (lf 15302459518) (lf 10805829787) (lf 10805829787)) (node (lf 1459208065340948484) (lf 936853182003937342) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 958515) (lf 105561572507659))) (node (node (node (lf 900799099506311300) (lf 8043699236229295472668) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452195) (lf 7010510420318724866056) (lf 11745452195) (lf 11745452195)) (lf 6376005711) (lf 3244315)) (node (node (lf 82209907429036952849055752) (lf 1008926169741606964) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3691421747) (lf 828753600967917590) (lf 3691421747) (lf 3691421747)) (lf 104576584825608357357895706) (lf 3342673)) (node (node (lf 85232590957989897410068490) (lf 125356808847418) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608856825886) (lf 855785095410728998) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1062975421309026468) (lf 864785690750451723)) (node (node (lf 10625756950164884652048) (lf 126458870366294) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 125907840311429) (lf 7986667575) (lf 13422805003)))) (node (node (node (node (lf 1138821) (lf 1008926172627337306) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 136354878718048) (lf 12013838499) (lf 12013838499)) (lf 110514207752328) (lf 14093884496544902529118)) (node (node (lf 112710479093893) (lf 864785692227010604) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 7010456379322219577356) (lf 130304007577765) (lf 130304007577765)) (lf 114912858317001) (lf 3506477)) (node (node (lf 14161191059) (lf 8265006136212335362102) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 7010528444612839030810) (lf 105015642841239) (lf 105015642841239)) (lf 69825498701915) (lf 3514795)) (node (node (lf 18143888187405) (lf 1008911878103760960) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744817) (lf 936849889374634032) (lf 141300197744817) (lf 141300197744817)) (lf 130857723052202) (lf 100064618528822))) (node (node (node (lf 2483101701) (lf 16644866183) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642884) (lf 936830094205911060) (lf 125355869642884) (lf 125355869642884)) (lf 44535388921925) (lf 3211529)) (node (node (lf 647199) (lf 1035947772606103596) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 882806691430170636) (lf 7449468971) (lf 7449468971)) (lf 6107586627) (lf 3350935)) (node (node (lf 10537312389) (lf 1035951071812124726) (lf 10537312389) (lf 10537312389)) (node (lf 11585104751532957909018) (lf 6493992592248802672672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 53332690018385) (lf 3539325)) (node (node (lf 846763051944411276) (lf 16644636758) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713411) (lf 936857586492899398) (lf 13624713411) (lf 13624713411)) (lf 16040911055) (lf 102263037575179))) (node (node (node (lf 13221798021) (lf 1008892084880834588) (lf 13221798021) (lf 13221798021)) (node (lf 303113) (lf 936859781019861066) (lf 303113) (lf 303113)) (lf 130306155323589) (lf 3178773)) (node (node (lf 7600842271574581133446) (lf 125357210992692) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 401453) (lf 7674521155976508391444) (lf 401453) (lf 401453)) (lf 52232775720983) (lf 3260743)) (node (node (lf 12416458889) (lf 125357748863034) (lf 12416458889) (lf 12416458889)) (node (lf 12685107373) (lf 7674638258362913259556) (lf 12685107373) (lf 12685107373)) (lf 15504023779) (lf 85767678558219)) (node (node (lf 10671579287) (lf 8265123241897275113548) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 7674755370644922777670) (lf 125907571876035) (lf 125907571876035)) (lf 111830139851395718072385586) (lf 13422477323))) (node (node (node (lf 352267) (lf 126454306881564) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 936849886690279432) (lf 1417261) (lf 1417261)) (lf 6375989319) (lf 3473693)) (node (node (lf 14026940557) (lf 119855223881780) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 101165136805910) (lf 3959840787) (lf 3959840787)) (lf 122610245066907) (lf 3277145)) (node (node (lf 102814874558611) (lf 918844288031883328) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691372703) (lf 936849888703545382) (lf 106115691372703) (lf 106115691372703)) (lf 135805726941383) (lf 136350984929291)) (node (node (lf 123705863954589) (lf 15301853270) (lf 123705863954589) (lf 123705863954589)) (lf 12027664488512300269574) (lf 136356019617974) (lf 981896874993221643))))))
set_option maxRecDepth 524288 in
private def p23039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45e39681168d5f1cb4357465d8e6e197234cc7370d3119ee39b867a8dc71cac37e46638e56198a327c72f0c9d18b6397862c8d9b1cbc37146cb8d9a1b2a35dc6cd0d751aae36686aa8d431b3435046838d9a1a0a38bc71f0e391c2e38f870a8ddb1c7c37646818e3e1a0207bc72501ed1bae39286ea8bbf1d0c2ef46bf8d7e1c5a380c6bf0e011bde35f86f68daf1afc36b46ff8e421bfa345c7210d151b4639886d08c271cfc30947278e7a184a32ec7350c25196e39d86128c631ce430945df8e4e177a08bc65d022d03de32d80f6803718c400d462d8c5a006a0b9c1c302e5326e2f78c9a9977183465d46238c16188a67bc5f90c0530160378c04980704146014c1d8212307221dc089087502b604180ac8153020c054424780da091a125c06d049509260368248849b01b4126427d810e09f25fec08717f9052e035814a814f020c05340a581060292055c083015501de034807697db02145f6418d810a06320c5c085031506460428190881f01bc2074c2b878a30aa330c63f0e6219840984cf58b66186a0b9c07d0222065c0b94cf38ada00e2678c6a90d3b1c9434e4cef88c61542676c5b708cd1046037841099d7077429b43af86be0d5a1d3c3af0c2e0e9a373c6bf0dcd19ce397867299d30ac407e82f099cf076406f4655818e032c29c40c18caa0302672c1570655338e085848901bd191e323809499c30b2c17846658e42199266fc39103e9333e36c863c8c6b01840408635199d337621e84ae99b71b6c372c7310dc9336604382c501bd31f60608c7d0289335e06580dd05d9335624b853899a700ec04a4cd181960bc2667c47300c20ee42004ccd80c2100232cc6590181332e32086f299930f8c2bb464f8c9e030263cc061008201ca38ac38f05e118be00d80c118f218ba34ac7150d291b4e39586d2998f087415746e18d7e1b82323c6470181331602b82991987087411b46518ca20302609c0c1093a304c3274cc181fa0ba265fc06101c602440398cbd8c82192a65dc50f0972147427a4cb98a3a2872391c06d0e4532de0f08cb585920e22656c0d91959099603f826499670b741cb4cb186da0e4a657c7450d671cdc3594cad818e0bc2652c0fd194932ae08382f099531bdc35f864c881b01bc24383bd0819323604180fd053a3232653c2110ab5329614e82ec99470fcc2bb4723858e1c8a650c7450e0b1cdc3824c5d85c60e4a358cc5d0d61195e32b80c0993f17bc17c830c993b0e4c630cc610d61188e2f985210c45326e17c830a871b07841c64c9985f60dc419f4c7181f631c264bc48b01bd325624b8534990f03e46434c918bde0be4648469384ce030463c86928d231cbc3484c938d121906395864099230c2c629833e991f1d0c35846498e62192231dc63b0c45323602b80a499171cc43494c898386066406080930c8f193c3978646990f020c02680a48c6b1b8406086350cb1194e32980c0990b030420086530dbb1cac36e4c83822618ca640c08918ff121406f46338c660302336c72b0cd931f6336872b0ca518ce319865498e3020c0da8c708cd31cbc3344c73818231cc31e466f88260fea319c6330cde050a33ac7310ce91b6639786d898f7030433a8c798e62194263bc68503ed063e042818e8d1f19bc390868e98eb1a1c11fc7310cc108e611c8023047d064e0428121032531ce397864e98e3015405247238436091a31cc6390e4531be0128037046d30360298c0c8e83188431dc7410c761cce399861298db0fb42674c6b810a064a1c3c4930a710e161c380d90709314e62986b0844b089411385ec8d4b1cdc3524c698986319e1f384ce98cb130c2684c598c26152462c8734865f17ec313832f0c09318e110803898c318ec3604c5f8bea188a62ec63b0d820e52356c6c10e861ab262dc0dd0a6d316639b871a98af081409d81ba8d4f182c31146378d4e0e5431b86c498ab1d04629c7430d4531461868c2d8c2630b435347298e52177a381c7030e8619e2627c70b0e3e1ae2626c7430e05312e106855a989318dc3578318988f19f4622c72d0d4d310e3128602898313041ea801b0d9e1cbc31644b58b5e10cc23344ab8956032c25a4c418bea0dbc18b4c3f843e08741ac4c3d89263092607c3c5181d30ee312860898730d7c1ac4c37892630d60f385308d7b1cbc35e4c3386c6186a1ffc06f081900160048005000211d427083ff028a1b7c618c7210cdd30be06880d7007130b639687388443087c11085ec985701bc246840c985301bc30185f90821309e24b80de984b07742984c238c4e1822610c5f90c0d1c3e397870e983f03140698212983b153460dc489096530661788c1781b2084a60ac49d0db2304e39786ee98230b2c2e14c0f8112123421d45518aa2186a2a5c54b0c35301e314861a8a6702241df8c068a5f14cc06d852e9807121c6014c0d80d2041420c8076981707742a68c09891214d2603c455090a10ea602c487082e1032601c4170965300630983930e6a1cdc3614bff89e6184c38187430e652ff6111827c97f70a345fcc6130d3a1c9439d4bf78b6e186a5fac5eb0bc6077c0f083248953143c27a44a3894612a406f4bf38e861d025f8c62517df0cc43024bed825206325f5c4c5098e00e25f4c60f05f60dac19e4be78a1e183428e84b909e511362d3851508992f9617085a90519) (q (ReplayFast.packedGroup 6 0x13fc6354e49844a091a723c3610c350f361e685ec9c8b031406183bf00ba00e2721c501181d3906092814a9c7f03e403b4e3d87f2016c2bb4e3b86ce06f40e0811b18d536fe1ae8dbe9c7301ac034821102c11c0e38181a6986718a46194c99883e32642114e3789ae13141fd4e3583b63742719c43308d938c62af85729c5f1584137859c9c5b16ac047865b0dd6114a715c50f0a3e10a2714c5150e5e1132713c3670b6e028c15743df87be0fc401c4e2586de0e52711c0590159347e04480871a3d384e2f78e129c43189c3024e1f87da107a570c0d1019e022404385e10bf22b8270ec089010a1422317c3b90c5d386e017824695c712942ad4ae18b86168a546cae315c206645464e198106021c15782a90b6a382270bc2f7061938560418085027606fa707c365010602147074e13985a326a708cd210b3d383e10681bc9c1b022404283c89c170abc06780c305e1382600f802f0479381e32d86390ba53816307865c9c0712cc2354cbd85f23142390c03b00e632f43904e01859a088c1244dff80b202a2115c229045617b26fec07f056e195a6fdc21b049137e66d18367014d37de29b8df5818e12c266dccdb085537ce08584b09be30ee42014def81fa0a5c0544ded820e37ae0ed80de9bd3041c6f3c1dd01bd379624a840e9bc70b141764de1843a09f26efc2e11801377665084f49bb7168c2d7843a9bb300ec6ebc4410125375627884269ba7012c0984dd1810e0b3c06f4dcf8b5e16726e6c12718d531f60318c7c9b97017c01c4dc98ad217f42f64dc785ce0d8c2db809b055d371615b82170502099a6e1c1df0242052a6acc519011e114c6ac81a885e70da4131835285d70bcc06482ea9b8331143624dbf86f20c041a94dbd814607021d8cdbd076136a61088da89b7b338c2ad4dbb8c4e186a6dcc11b031520f61f384d68fd720f43f58db78b5a0fb46994db58bce15ca6d9c13b18c936c6167838a9b5f130c2674dad892e170a6d5c0ff096136a62ad85570762338c1d54da78b5a186a6d2c5ef0cb5368e07f80a89b43180c2f085749b3f0bdc355830a9b3b07b42ab44f78a4a13da6cdc4c309a936661b683409b2f01ec03f8d6e86330bdc1b783189b2b1ad46228c9e9b2709d461c4d918a36141a6c7c09b08d536362b0859a9b1708341d54d89886614126c3c1830a0d361628f84f29b0717741a14d81859e0e226bfc6d10de135f624d85a7089d35ee09f84d49af315942b180389ab7145c6ad4d77898614126bac1831ae7130c28341ff841607fc06f4d71827613426b7c2e1051d35b61af861a9ad709d42ce4d698e1613e26b3c73305f2323c1a14d6586ba186a6b1c27506a5358637587089abf0be41a14d5d810201ec24d844e9ab701f403d81f3034d0e36167834f07193566375867e9aaf020c07d80de9aab008411b4d1783ea345c0484d5380b2029a6a8c05b0479353e0cf80909a9b159c2cd4d4b8082100466780729a9301340534d4783be04840c54d458b6e11b26a1c4ff17d935060488d1703ed34462d68d109a7f062c0c781290a0933ce08582ec992315bc679468f891214da2bdc035023a047c20885518af615fc2f643c98986142a1d2c3c9078e17b20a1c68f028506de0db83a3874a0e8c30d41b7836e154417882f301ba028c258439987320e7c30d42a3854632421cec6fd0e0e10a2174c2c9020e0e741744d3d82160bc269dc4770c9d34e603581e501bd34de65e80929a6b16bc2d04d338ac215ca693c38907160d846934d318a1e18c2697c2cb05d1339e0358ce69a5b0e741648caa9a570afc329432988f2193a150c2a1065134a61c58d2786020d62692c2c905e10df61be80de99c70b240f48ce29a4707a46134d218b86347e2b385a09a3b151424e4d1b876a100a68cc1190295345e32486869a2b125c67c4d1389261042613c2d7184d34462b085a09a1f159c2c44d0d877a342e24983fe9a130be419e4d07888e024a682c48707fd340e18586a50d860e4a680c54503ed33fe0a2868f00c9006e0a28c31003533f624384ac865303ec19442a78192031c1c442a5854e0a9430d4cfb877a0ffa097c71f025d31de3278c7699f30b5c2e14cef8e7207da669c1e90a6133361de8410997f0ed42004c99890e1042648c463015132262d882aa855b125406f42a9855a18641544c5f85ae0e2260cc5af0c351ce639c86888e871984039473f81fe1184054473d8b620aba39dc64b0e73198c09847378c261b2c1ca43c387860f042f6473585ae0e2a398c7270e2e151a397c6ed0e4d0ca62598cef095d0c8619085e50651191e03d86468c77182c31d44c181ca322225fc4bf098118d623d86348e5b03bc24e472b80f632fa394c10718311c9623a8ccc8e4301ec669471f8c1e324238ec60f193113ee3058c5e80e7018403944f78c1a13ea279c60d09ed10a630684f2812b01ec04a426780fe099a0bac07d02e905de03e81768803019c200409180f60242202c0810851100e03384048483019c201406580ca09020a2c0630289050e0318142884f0204213409380f6024a226c49b08990c362f7830c861f17bc187430b8bde0c2a135c07f04d510ae040842a8c3f182c30f433d8c1e0cf227cc60d09f113d630684f48953183425443438c1e0d0a1a0c60f06810cfe307833e8c43182c310426980fe09a237ec72d0e51) (ReplayFast.packedGroup 6 0x7cc712485b90b623b428c885e90b7145428b885a9e63130c797c05f00b613526cfc5ef1b3d3cb61b78c009e570c042fd85ec9e530dbc5c44f1d85b23c72793c20703813c9629289f49e4707cc76f4f2181f60292694c18d1a520d5a78fc5210c3d3c760f683969e3708442ab4f1985ee0c2a1e6c3cb079939c6738861288a3023c2284d9f9b3e184a78bc35d06020de41aa4f1580ae029a787c2f71e1d1cde0f987369dbf0dbc76f4f1381fe029a788c36907253c3e117830a9e1b132c0c485069e1703741c54d29831a34a2784cc391e0f0d4c0f0818c8cf719ec3614f0581420aba781c48509653c060448beb099e13441df813700713bfe2f985250c753bf606d838a9df714844f74d7b87ea35ea77cc3631b753bde2f787929deb0b3c779c1e107113bc625380de9ddf189430d4eed8bea0dbc3104c5398a6342265ec60f0bde32f2775c3bf0ae53ba662a86209dcf0fa47184ee5864a3b8e0ef812103193b8608484b29dbf18dc70b4ed785c63b5a76ec55f1db717e42c14ed98a4a27da76bce171b820e5a76ac52517713b4e1878c450e0d3b46012823c9d433a840b34ecf9abe314c64d4ecd86da25d2765c3e90aed3b2602f846e9d7f0fac2374ebd87ee3aee11a85769d73075c06f4eb3858a0bc2623cc47061d06960f981a49d2b075c1094d678c1e359a716c5191c5935060728d4081cf01ec0734e9181d607da6fbc4891bed35662d58d588af712542bd463581de18d2613c083184d3a2e2d88e8a9d1f08242ab4d0781d2341a6f6c2c91bd9353e0218d4e89ef12e427b4d858a1e36126aec5a71ab91cae01d872a9cff11cc74a4e3f83c63a3a717c1e31d0938860218e7e9bf316c47174d97866638826c6c36f09f5350e0f4873497fb03fc6fc42a381fe0a8a52ac5ad1b1904a60f18128948b013471f4a4383c6350a51bc2cd17f9211628785150ffd1f3e0c185088e5f141c2f5835889e701f403f8d5e889f125c16880de81571cbc30687cf1d5a3aec3978a430c1e182c2d884f31d6610f430c8615010201ec03f8501148a295451b844f01563af407d80fd069e0eb23e7c5ad10411cbe75685ef0b4a1cbc227cebb010201ec2d28eb3089e126422883d11aba3ae42d8861500fa01fc2ad84d7099e077463884c31d222a842c88a9a89e7146c2f785a500fa020403d87cf1d7e16c442286130e661a0c3508c4d1b2e13cc3a8877b1d8f06a4761c12b18c93afe2d887cf0a363acc2f785a500fa020403d8ebf1b2e3b0c32d87330dd6313422884f307a236bc3bd4ec38b5a18343078a430ef6060c3dd4ebf8a3617bc2d2807d01021a5c350869d189a184c75f84f30c16290c4168a4583061efa521c07d010201fc522859114851f3e2d687ce9d83182c32d4ebb9d763ab275ec6eb1d793aee75986150b4a020403d8ec11d763b0a762c60b0c1a20b2761c44f0932154a760ceb90b4a3acc6ae8ebb8dd63aea75fc5ef0c1e196a75ec5ef0b4a196c30785ad0f753aee2f785a50cb6211630585ad10893ae62d688309d6f086c1234eb38b5a3aca75acbf9051d3ace2d788029d63185426785e30c093abe2f186029d5b16b43c84eab858e0932754c21b04953a9e21d8d109d4b15842d685749bb7376c2ce4ea38bd60c9a750cd1902d1334e24b8cd29d3f17cc5154e9d8bfa157c2c144ff82060bc2094c12909fd309e03480f9184d352607c8d488477087411d4e9b83c636e274cc5ed07863a5e2b580389d2b0edc21f84269d2704a42818c6a9d2306ac5f64e8f891e140429a4e8d8b5e15b4218859a90a7214c11888609d1709d41554e8980b202926bfc3d51afe1272743c1ad014d3a16280818c9bfb099434a8dfc9a2f067c0728d169d07074c27281449d0331942994e7f833e03940494e7d8cc619da73dc5e309a12f8e02180e517c539e62b98e778bce135273ac5290d7e19c2739c6db0dca1012738c6ab061d39be0ad85549cdb098c5f44e6383060c041aa4d4b8dbe1b746188653001e0512681c55f0ae91f463b481f30fa1130603e84c08b171a9418745878b1617842c34be3833e1cea5f0c4330b352ea62db80a308dd2e2e1dc84268e771cec04947e586c2398a189c313093201bc03484210fc92e2617b8d028fcb1fa43f24b8785c60e5a3f4c7e915f317e472e4a87876a352a541c3b507a90c4e7358e6d06662a1c0368b8b17c60c4c54180d504aa34f45d64a8786262a1c035806d15f209645414a8b8c7e1b441ea4a879cda0ccc037831309c22f84541806d00de2e2406a82551a7a2ea2541c06f00d601a45458a6909c22a1a189ce6d01aa034c5c3831306660cc41c58a830f3d0c4e736833300d6206473680d501a61f0c189833107161e7c1b78b0686271f0c7368b8706621e7c3c4825504a20c541898d02970f206406a80d300da0ccc19887c307161e7c1b78b869cdb39ac035806f179e2f2c5e18b0109c239b42fc88109cdb2f3c0378bc300d62c0427080d50c0a189c3e18d3d05c62e8a735c0d701a614da541c06b00d229a418a8a829cd30dbc27d8e6787263996365874c9b7b0d9c6de4e63830606ea730c25714dd397e12a825116b53976037806d1cb7157c2c44e59803a00a411e4e578bce17ac1164e55824e04740dd4e53804a00ac01880371ca32fac2694e4f8b7e159c2c14e4d88b6392e1df843a81cf0aec073865289ff))) (q (ReplayFast.packedGroup 6 0x23561b688d49fff17a42f083249ffb19d431f4ffb86ca08340e04ff983d20e227fbc5fd0b113fd626184c718d53fce6c081db03c206f27f8c565046615d27f7c1d718d526ae1828c6a92fb25f44d54fed96ee094453e4feb807205fc7b14fe9827608242ab81b9025213426cec51b1b3a0e527f3c2f91fb53f9630e8b669fc7098c6844fe1810a021c1ac4fdf8c2e07027e7c0891f9d14d629a8e3f1fbb07a41aa489186de0db44484fdb86da0cfa7ecc68f0a1138ee0c08e3a9faf0b14165859c9fab0b1413e4fbd8ac215d47de8fd380be15ca683c0471a0d3e062f4821f1f013f460f08c6a9aab00cc6aa4fcf877e00e27e6c10f02890f2e1e5843a82fb15840be49f993f227cc2908a0a8c6f18dc1854e9f9d3e28027e5c2d304913f260d681af02d10c662fa831892fb25f41b5894c9f8f0db41ca4bd1976e2f3c30e8bd09f8b178c7ab491b8bfa3eec2f64839923620e27e1c03d00e53f062d582929cbf08c4767425b84b629c472f8b569f7f08c464d4fbd8ac2168466185749f770c0c7dd473f80b21cfa53cc1e702cd096e12d8a7882fb05f42ce4fbb860a00e24acc4890959249616a8248907325641b8892490570db43538caf0681096e12d824f14e9206641c882b0a3a20627dccbeb007204dc2684f01838206fc0fe8c6a9dd7028c2354e6b8bd60c8a72ec5a71acf17bc6b3491386da0dbc4894e5584121552670c36d067929e65b98e5f14f1246e1b7836d12351d1e357874691a7234c5b9825914f1082e64d836d18a507fe17c82f7122905f62d885610aea08cc2b9805f0b420efc0be849101120d9c1058e6b0c3618ac0ff85610bf2170472e85ed0072047472a8127037e141c0ee8d5683ff05f42d885610b4215cc2ba805f0466082c1df8e6b092202242e180d501b200e40c081fe8bff0b8c734420b877e124404483670876393471382cb05e2031408380391b7a046c0de41ff8a6e141a0bec5610b6216842488089005633841198235041617fc2b983bf087607fc2fe85c11cba05f20ffc4910b860354780417d86ce07fc01c817d030202640de417d81be05f429680391c77132c283420b8146389c21982cb05e2031c1058e3a99c30d9c15882ab013233822ffc5b106ce186c77785610b4212440448233046a15cc1df843b1cd617fc2e083ed0fda3baa79cc36b17113bae01c81ff030204dc0dd4e6b892202242f184cb0072035472e85c291a7095c466c26114e91cbe466837111a517fe24880890b86035401c81810a0e153c2ff8e550bd900ae1b385610b6209d42ce802b1cd6060c397835705ae07a46934e6b8ac216c413a859d0b4212447358eeb087539ae01585610b6209d42d080890b3a0d9c0518ebd1c4e10c415882cb04660bc40628107007205fc0de439f8d221a12173c62b1ad900ae2b085b104ea16742d080891ea639ac01582750ac216c42d0859d09220b9c1cf85e501123af471384311ec23974608402b84ea15842d885a10b3a1244173839f0bd60d9c044843b00560efc1be835702f6037c1728f39055d0df61bd837c9cd70b9c1b381830e5e0d5c7358d229ea716c4619439f81120d9c61c835302f6060c1bd80df005610ec7a9839f1c4d0b9e1b3809905ce0aba7dbc49308413ed60c1850a9f67178c2674fb197422f242e78bd09f5f13147d6c3e1099d3eae06480c707153ea628d8d8c9f4f0b241c544f589ea1cca499c5f30bea24ca7d2ce650c413e8e2fc8c429bbb17cc29284b91bba187a7d0c62515c53e7e2f987409f3b14440958c509f37179c2628f569d2f15a474b4f9987a2135a7cbc6990d853e56654849c9bfb0adc6fe4f9389ea1a8a7c8c5f3097214946ee86a6941b24dc1b78a0c9f1f027c0e046fd85ee17dc37e4f8d82d606ea7c5c6c3196531566c68c551e313d6e28f8f5a9d6b0b8475a4f899b820c327c3c3e71e953bc624f8ef0855b01bc1564f8583060f227c1c2d51c913e062b9805f046d1b6e11f86da9c0f0b8470344f5989a13d2611c33318453dfe02c81be9efb0cc43034f7b82b618126d8c3591b620d52451c2df05c6228a7bcc2dd1cd13dde32e87450c3d3dd616a82469ee70bdc6284f71837606fc07d80a89edf08c44584f6d85be0a327b5c2dd0725380e0418089018603447014f69810a009c7b14f679ec20d4a62bcc571bfe06fa7b2c48f0a6d36d626786151b6923fe7b288ff0a3a23d27b2c5210a3e23ba7b1c35506ae021c7b04bd7810a021c1ab4b4b96962f642a28b4e9697150429f8b4a969b2d345eb854317b53d8618383090071081610281c101f20582628c5ef18a13d7e1a985950bd91cc624d85150e61320e0318c829ebb189c67b4f2782763c9a7adc5211319399e73386209eb308c41854f578b1216147aac49507fd3b9e2d98ee69ea716cc7234f5184623c627a7c65d0d860e5a7a6c05501493d2e09d84d6834b145c0d24efb8a3e3bea7a4c36f0c453d1e7a385110a1e279a7a3ca0b0a2a278a7a2c45b09ad3d0e2fe856b0bd93d06508850f14353cfe02a80fd01493cf625c8a0093f3149428f89f891133cf4505851311113cf6287851711093cee04f83f508dd3ce60d784d49e6f17a41a94f358986133c6328f33877e01741fd49e586020e041a94887910e21ec28a8888910f146428b89e690f3221c28a851710f1221e4f28519110d23b62fe8e9890bf) (q (ReplayFast.packedGroup 6 0xdbc1b6891891232244449889906e222aa448c891112e0dac44e49538b022bca41cc83912f9247e48f837112a52d561af8b54a0f7043c319472181c61c8283cc49508213e0663e8d4b14e3005c201425f84be09641298a7084bf2d5c12f8a7496ab30e40f0835294e73e0411c491586da0dbc48a4a6d824e062a4caca7316aa29b24b4c969126a0dac4ca4a7384ba097c1298a7292c7182c3078962a0ef0cc4190506580a601da81ac36d206938962d983f31ed1386e7128d8c804f386c01380d1006210448328cf6a0eb185c67b507386ba3f82838c5b11a3d41be62784f8a0db17942f48582a0d316a46ef47378a2e1cda7c4c2f91f112d5612c826104be2d52570c083003e021c01782a915c208f2317c47b0c5d386e82b88429a1f021c042830118712b8604180870b6a2b82013d05720da009a570c35f055d009e42180d1019e033401380c31c362b8406880cf0112021c6879068a0db210c730c5fb1ef929b67308a6ca0d70dc431d50698b3e18543015067833207da1d7c087010a0eba832c6151a3d418e17882a8a0c316cc2b9505f87e639dc6514d01806a13242858d010a093c2e31585370bf63c2a82ec207027636f282dc35f20b609c47b3505b807206247b150598ac200d413a83091ad6344461c8491031210ea82bc0870112344275dc5b507f23aea745c27506be3a2c82ac2b101fa029a829c5650466328a7d2c36d1f4a3f1a828c5170cb9413e2488cf8a09b140461248c38462230a825c6d90df541260c18f16999f333c3da5047841a155a822c2751b7d410e29d84b0a0831b64367503f88c2354a81ec0ef18f140ee07f80f9084140e60258a82a06f159c2ce4f5f86a2290c7af50358c1e3002819c50b1d361412818c271187140be2af902d8b660fcc2b9502b8b6a15d2814c22f1945409e1f984cea00f125c80347cf88661f3a7eec1e31fb907e62a181f88183018407682b70181400e01b802f0052008c1b08f6699df043c0e28cee96270134801433d80ba133a17dc37105f60cf2553c5b104ea0d5c1a985e9024e38bc2d049a993522c4c5534e6b8b6615e24d4c19f154d255e2f18e6a924726a44ab8371124532760e380f30cb12fa65f4836b193938967328e249a1f343c2e150259a0a009403b4aa7954e065c54e4b13833a2c4a811c2311215225646782311129386e70d80de807f00fc039502180760242089c113028935461108d50a03f044c0ba501d8b8209dc2ce501b845609f280cc48f0a02392a80bc1e1069e34fa80ac48f1c953ff6277818c95db071c5764ef79a72059a76bc4e109d11036209840c9c530ee423d84009be300ec0394dab8b5222ba6cbc62902d2155c0b084d1065a079c7204c1f8042307a6b1c2fb067d34060f1818a98ff01fc03e8a9a983f00d41fd464d8dae193211bc051047a08dc2da857297cf18942ad4b4d81e634025a5cb4b16990b3611182cd048d2f0e24683c508212d4e20b807696a30b2c6688c108ebb16b43ae4b018866142a579c2d504992126247843a8e2314a40ba86750e210806100837f074d20fe21c8504906b0cb410383a6905f017c7e7482588b236aa40ac4f11635202e2d78e468ff7075c042810918fd1fd60eb818a8fbb00f4088819701d605d47fe80728fab074c26f8fcc8fa311fc68d47c388ea138468d47b588f637c23d6c4131a191e7e08881c302e91e5e2a081c91d211d0e0908e2e874300f43a1439b87420e6c30d478981fe121422c80a7004a10ea3aec5610b39113642486c2862704ac6cd40d78ace35aa069c82f089a034c06b852106261fb43ae84d681af034c06b8814889b034c42580d78626319440540d38fea034c3cb844d01ad1dbe2d38e28889b04ac09d876f109620bc1898d9706621f543d681f31dad035e06987f500d601a44258d970276307c0b340d3889a202c1898815089a202c1898ef70f12209406b80d30a6e1e7c25c882f0a1e17cc189860b025604ec3da87a905ee385c62886a30b4a2fcc62685df0c3e2f9c2ae85b91ac51e7e037806b0f3e2c023dac31301ae034c29b882f02b60cb43e8883516a51e7e5e784e117851e261898792889b11346d783130fda1d761f6883e889b035c0698537105e04ac3fa85210f1211340ca8815105e148403580691b2e1d7460f879f0662059a226c4c30a4214142128daf07a21ed417c830d0fba1aa463386eb089a1fea3aec52109861f0c76f81f31ae21d7241ac815105e035c069806f00d620d429b8af309c22d42809ce651f8d1ed63ae8d870f6940461b083549ac710942cd4af982760582424c6b3102120660b68cba90230be419f480b905e2064290851f10151fd64178af9062617e4408852110911f763ee85210fe92be63f685e301ae0314037806918ce12c421048359096148440a47ad8f3e14843d6482f905e20d2419c35f1ac520be4198af9105d403e6b582751e6d35ae2d88d6a9a8b028c6a24ebd8b6e3af2651c5b31945309e0f48c269d170d7c7454e338b5e38ca747c6251d1d353e0728d4e9abb14546ae4ff18b6a3fc2806c5ef12152fc62fd8bf08c67018c3194da98c5236a20dbc0ff036d352e0318d4aa017014463150098a2218c2803c2cb1bd13e267c48fc6a00b147c27d4f69810602242364d2786c2021404380cd019e349c7b4500381f202a22b1c56307ca15ca800cfcf0a15) (ReplayFast.packedGroup 6 0x431e2db90c6a297076c1094e9d84363a7411e5149838a2d326ebc043033a375a8a3c05104360fb411e51458ab607742a951438ac244b48795105a16a12446b54b1580ae08f2578c0cb22092bb62d8856f04e61672574cae9039607140e88b1495d32ba40e181cd15e12ba65768ae8a2830d7c13a873c889f021c227513f89be044a483c1e1069a29b2259c0c701b612ca478c9070a4a23c2792cf25143944f628f851d138144ee2b6856f224544e61ae83529b3f182c6cf4247848e01da89bc15918c9168e2b684390b4544d627087b4a26701fc15b8652956701fc03d8ab29f3b09d43ae4b0389b6137c5814e8988d63a24233486993d616ac46246ada2660d9c356887b10c60d7c43482f90c1e169c6d784d71f3a2212899c36711160fb443951318922392a884c5a70e651ab61b386ad11151db6219909c8d5b0d9c3b4876d20a61ab411a8beb204d1ab61b383f30ed21db465185e70d5942ee81385e7194511360b5844c8d5b135485d813d22110e56356839489531acc382833f0bba12a2894c1e3031d313e6278d848d630dac3589128a25f0fa4699512b81d244aa226c44d07293ea6248843a9dbf3b7c70b81ed0d46155c5f98fa8a25b17046a64f9382da3e4c64f512b888211cc32348cb86de0db446545d986da182c399863b191e17647ed512986d6358a842c1f31f8d0b062cc85ec857b0b0415e8b7086370c6c1c24899832e3f1a44bc89711313a6e09190848feb3a6c3fa8554a24f049c0c8512586e2188a4a6c37109f517de49985f7129928664fc8a18a24704d409e8038a0cf070c83347dd83861f7278fc5f31e3d34062178d00954f0d7c55340c180fe03026cbc2111b2d349e2f38d26971711ec5c5507f887e41fa87ac10b21e93c6e3148f1aa08f18a4823512188ea346a84cc089213134be0858d2ea03b15ac80e482581c637c23e8c48510491e7e26d87d08403065c3cf4031865a080200fc031003d43560da90d4a1af06ac86b4d338b5a34ca63fc07b18fd064e0ef8192a07f03fc81f500b80d2402a29ac48f0a693fae1b08fea9c0f16a47034fc58bf21612693c4c91f891bf62f786fc803f007c6934d7d8a2a35f27a1c3031e8526de4db89c90a42270a73ace751f99447e1ae8f62a23b03ec6a9511b8bde23f288cc41319f93a1e07d8e8698c7016c631506781ca419a089c1cb0225408614190208caf018c0e88656894701ac04281df0945445e0f08dd09d47178c75151158c4a154a337c3bd0cdd444e3498342a2233abc6b8510f8a42440a886cd63221705ac6b94f058b6e0d447828f60a21304d46bc506b8a4241aa883c423199a1082882c0c70a6d440e0f98e1aa20304f41f784d2a1ff09141164e658be60db46588e650d4d362e7208d1909a10ec631483650762362a87ec3dd099d43ee289816d09e93e360958f8ca1f3157c65150f78b6e35b27b6c5a91ed940062f583010606062c80050f5891612ca5fcc08f0a322fe414950f38b42166c878c2d10b851a4e03f8692a1df0b8c3618cb086772dc419d8b76a1db146c6b946ad8d5a0c5a84bc5ad212d193602383d50c9a024a875c1e70a6d43a61b68622a1cf07040dc83611fe943960e281f6a1c7130c219903309a942b62b090af0b66425c7198057053242b26b2c18b0322078c28240bf8c52359205ac4e90df61b8c36c8689080602fc05a81f6a1c311fc2a084db0806412c27450df890a10ea63acb4d18ea374a1d0c1110741375623e8dd49beb036c6fa50dd837a01540dd462f810218ba86dc0c3019a084a784c35f04ea41640158f08a1b3046c0c64f1380aa3c4a86bc11b03ae063286ac0fb21a70154053491d92262472868c5a1056212447264a2393f2288a5f0c5af17c1433e2d8827506be0ac2866c5ef1801432e2fd8606a19314643094de786ce06ea30cc089091e379a1d4c6150c320ea2863c4a508dd43164f885211411430e1ae83aa93570c044d550c1924a16726c5c62906ca362a257c5b7095d2a360368a8ca17f0a2c85eccf1061542ee2da857698db178c6364c2d985a3d426c3c3611b0d42e61b78f6a9ecb08bc7524d879b0e3ed47ee8f64a16f07a429b50b58b6209d42d050b39c660f84858c0390ade09ec857c4331a6942b605280ff096942ae233846d215303fc05250a7813e0fd42364eeb8b6e3baa852c5e90bc20c8a851c47703aa193a6f5c2d71bd534ee0798d3aa143170c24885a0a13f03f414b8de2a13b16bc6a642478192091a546c21b1519426e2a6904c855b0b2c1564225844a092284cc49105963d6265fc475197d425e2b08576992f042c64b504d891e41326edc4ef1bb5425606583fea1230ee48488658a127002484750918dce10aa64bc2cb192d423e0758072a11b0afc1334d4b9a96100a845c6710e0213a2844c5670b2e1612843c6710dc20902842c1e50295420e0838ce6a1032fac2f6507f88e60edc202507d872207ea67fc00f002233fa7acc0690206037a766c1c70572193a6e5c07f057a194a1d2c3a518092d0e1e28c04951b0f0c6e547158e2a07ea4d4c0c90196170a4d2c41520c925f61b081c092f7365440849779ed637047ac495589a235c46dc4947967e15145af49238a862d0a490c9a91519246676689a2913b248c4bd836b129522664a389a506d625da44bc89712420dc44aa489786de0db448b48939246)))) (q (q (ReplayFast.packedGroup 6 0xde48614e97804e130c6328daf1e860f746e84e7b993637046584e638772321272cc2451fed39462b3891a9c9f0d7c8074e3986e2401428f816d09521d12707c9b70a3e14944dc4c1786ce028c0de4bc786e22fcc64784fb0a364432358ce1b0d62146c88543fb87f6028c55f43b1841a383c1d890468b7f16fc2e080de977b16fc727848d1a991c0e38184f89777032460b4ac38b4e26ba55fcc6509a2131c78047a98f522b0c220843f157d2b0e5dd844715811ea65618bc708862ef21fdcc6509a2135c26384c507f638e402c87a89c7b10cc7c24e399bf60fea71acdbd1e3a3e0270fc2730b410f3e1b383ce99d333a415541299fd235c409d820909ae156c2ab805908c204a4036401d803a3942227c01d089d15c600e85709bdb00748a94deb803a45426f4c01d2275318e00e8c629ba300748914dbb803a40026dac01d222d0ec600e83b09b5300747824619803a18626bcc01d1d2d320600e8c80905f00744174c97803a325a6acc01d1bd5355e00e905a9237007448d4d43803a35e269fc01d1ecd1fee00e87fa9a4700748034d15803a3faa671c01d1f9d0df600e837c99b300747dc4c91803a3eea63dc01d1de1300600e8f6097d7007474c43df803a0f7a571c01d1c692a9e00e8cd8947b00746f44a35803a3742519c01d1bd928c600e8da8945f00746ab49b5803a348a4c4c01d19c5037e00e80de8073007401c4963803a2faa459c1f3170d21d64028d6a8ff334fc28447f78726098c16c8e268fe715745f0457f8b6e3be2018c0d9018e0bb4018448186d630021e7c5b701460ac21adc35f1b690d2e1f083f515c502fe13a8f37216902b6305860d1392258c05f84c31c3e16b42b08d151a8602b40bbc3f3215902b600e860b12c618344e480bf0986387c2d685611a2a350c43a87f70ff21fcc30789b519222a9c45980ad011e28cc1a58437087214047b0911f145e0d6c4c481cd07fe09ec13c859705c228d401c8a3d1462043424082c305de05dc0708c7a8697007426185ad0ac234546a18d1114aa142c13d827906963d7c24b81890072170c2bf83e5079d350e00e836103063e1421c8f629923182c4da860d1392130c70f85ad0ac2345405f87f912c63c342828d75107e10e443a830704f6324489c88b3015a262404782e105d628c268ac3f91c7a1352648c01d1d76416a5fec01d21660fd471943c389860d840c18f85078616441ab45a3815a388c02b9096878700741b081831f6a391c21c854f21ba3d8a05fc01d0c1618344e487f912c6324405f85a303d2130c47683c30ac23194267805d07ca3d842f685f90a6e345421b8a5491db23b41a78b008787182c30689c9098602fc4e887f912c626d424d8f3518ca133c7c2850b025601741e8887502d606244028d59078523b62d78433215e167c2b38d148b47182c648860d1392258c1a284c31ae635dc0c38347069e3cd42d685610eba36ec7958734878742d445943459b121f3c2f38bfc817f3244305860d13921fe44b188ed09863194267805d017e2b8c1df8f850a16241c1a783c30b4617e468a40bf8b5a158405f8eef1e56350c1a2875c9c3f182c4eb48ed803a182c30689c90ff2258c78684c31aea35cc6bb8c65099e36240c38907069e10dc79a805d0eba3c6c67c88ed0e69369e24b85369923182c4ee4bff86c2060c1ab4bfd886642bc80b8508907f00748a8883f00712b8e00e83fb16020624858484b8bda201600e8c908fdb16c46b647a99fde07021d5c60d17fd0cce00e808300722fac7d640d3869e063a035c01d0b62450413a90b50b3e17a45aa8c9680d3041c759401d80d60074199806901a508463148211075501ae3f6806b01a51e4e2d8859c8ed30d943148da680d701ac3d48069065a0072035c01d0c52084471c8ae3025604ec4258793100a1da430582f70b4e14646284069803a01ac034821102cd1fa673d8c4281ab0d8473140c588ea100a037c4ef087501b60dd8bfd037100a61f69096803b01bc3f680d5018a01b40348fff003a00a43f4823c960f1834804406f80de396480d424984922c1a037c06f00d2387a80dc0d5018a01b40348fff85e226527c1d0e71ae13e061b380a30b6e0aca7bfc1c903ed3ae62708b809d3b2f842f38d88960b09245824e7984f60d626fdc05d1efd36d613a8d9306ae17a418081e90e6a35aa6a5c4c317d933ee2f68351203533b62f485e50bd616247c1906c97df16cc1f98e7897bf30ac52a4bdd87da36d430148ff8bf62fba47bc565043615d2478c04f00ed230e46189008afb33b46434571810a3ae2123c8ff11e223da11bc3bd082a4252028c051043608dc03b80c9019637ec1238cfb2299091e0348051043608dc1238077018603246fd85fd17ba15f48a6823d0ae242042b18fba97bb086c0288237048e01dc0648e9d1bf52b4e5698bdf08862f72009cf810026352a550c07b01022a82641c07d190513f627e848f079539de8438144995305b47c84bd586be0d4a04ac47308821274654809497a70ed464242498492139426f8bd284932f542708bda846f451c10d8e77229a086c02880691d5209240a3823d019e35e411b4e77a28e086c8a78ea91f9639dc0ae8ffe9cef086c8a38e77046d3ffe7ff8236990b019c2408c8487b3012c1ec51538bda454626584c90071453e8a3821b229b014411e855f046d) (q (ReplayFast.packedGroup 6 0x16c48a98f01053216842ce84910795306e01b8ed097fb327c7c6881087d70fac68a434b88663eb20c4c4c31c1a0d742d78c691b122c04603834b0312306c07f8bfc9b1f3cd476c4d8d9dda3a746c64d0184ea3bf21f5c27b1a7d0d2e261834b096906162b385af068a0fac2198d01225a42748578273007206142df8c7b1b1d3b8613d8ee087d702841f58e329b8f16e406b4345886642d405f85e706890df613a8833220a371c1be514384ea035c2e08efc9c57109471550ff87de135a835c3011f053876305863087870f0c6ba418580420612636c5ad22852f762b590fe840718a41014a178ada285a476cc6d17b91cc62d38730873b18341ce47038be641aa1fdc36707f50cce289870280ab01541994185819a061241fce1d107d0d1647683449907072c641514381ba450a3fac11b0fe90d2604283489f370b7c5fc4e8b84ea3a2c8918f9b004200946cd91530bd243f46c95153a16a441421d4e99865a3a628a8cfdd0a6d453e16f8292a29b30347fdc15d09ad0ec609d83b11b2e2c4c0ae8ffaa28f082484081c09fff338c7ff409581d202527c9c1391f2542c6858855aa27336fc78b8e01227144ee010813f1e0144e67718320a1ff0c0c87f4243848643023fcc43317c242d4879849701b61fe26d4c35f04ea36a2891ce8b00b2433a88fc1e301bd3fb62198be121e626a42458e8888a314642284b679fda2d9a73ac1d31ce9445e1398da8a21b44342f65063810e020c06180cf20c544361168962a2173d9c69e48a985c622a287ecb5503190eee1dd8c8491530b7c45450fb884a344243dd0fb110a144443d50fb8a32144c4f1491f9e02247c62b50f99116145c50d4fb79f6e441a836c88d0a3227b27d2c91914513e6e7458055219d3c0e24b90f2929f41b4233491f80b2253a48ac5a9114916562ca8915123d283650689969dc30d6477090d89cdb3f1c7d286c30b721acc736875c9d3b146c2dc8e9c9dfb0d4c1c58ee186a607841ac4a798b52231250cc4d10bc63e6a4cfc1d91b1516362b7858c92e729e475048059f763b82236cf0308d91636402858d010e383a4b4ce1d1bd6141a4a7cf010152031c63544c98306132421c850a923b037477e459592e6267c1b589408b1b20142ca858d019e2862489c969123a0dc4489894e9eef182c7bb50e7878a101c8795055a0aa0aaa168c5af1a6a0b442cd4cb9894a16bc2374c2f8b4e27aa511ccb9142528662b68e0f185e170a50bc4311a6922de2d485a7116d14b650c852d142e14745014a198a5a28824fcc9f91446286428e8a04a1bb10c46884e038b5e380c40250d195fa2ed418a8b7e9f83023c7e050c59366126c4e750c38b5e11b2860d0a10b390b46168827c9c1f16742cf808910090a165ab8aab050a2dc24dbce0f136e44f44e850b381d607ea858c4890aad42564fe8a110a4a28a2843c08908d1042608484b0a10337fc6d18fe78caa155271bc13b1c6d35e66e48d79123522667f38899193d0a4611782909c17021c0418e0aa08f417c1f99053046a0072522ca4514e93f8609d835f1fc2411c6e84e259c4a409e8298f35204d41b65e1841ca0b70d7c823c30704e20d645aa90d8a043185c1b081289c6f08241b381c1013a36f471b8d7085f7098c17d501b845e43e280bc22f0256417a44fc2df113d2e667c08069079d095612a8b989dd72ea46718eea9f7b03cc6774e9b878e133a6ebc0e91bad36ee071902099ff02ec67f4d1d81e634720fcc0f303f1034e0f080d2817f0d7c05f4aa180fa2a8218fc31f1d3536a6868859c860b0c146dd4349869236a2317c0670c5d1c460e7871099ff02e467f4ecd81e23b3269dc1c91a752ff67068bfc92ab3fd44aa4f0b83d23c2a745c5b11d15347623a8d1c83f307240fc4e138c1e384a6abc5ad1f7905f62d8817c875f0ebc6ab4d3f97ae34fa625cc4b1e95379e09d8de6a01f185430b82aa989704ec3148c4b181a365a804c4b90a4a43ea653c629194d3f3e2d98fce8e6b078439a4f2587ce11ba77dc9631db3134487e8dd0922f3bec792489d99363c6448b4187830e227428485eb1fb922760c3850a9127224c44e452da18a147c76c4203840614b25f7c3f317dd3fae7f582aaa00f03ec1574fad9f5a31920c2cdeb030a142a192c1250649400619683229e37015c02d81c09cb7157c72d83bd1ead0fe61f283f897df16cc5f78e6b026e3c6a7ffcdeb0a093c764b18f1c95032a045d043df806e00d40128c6f0b6a0f7a7b3c0c901ba12c2540c26115010fe62af83f91ecd15661f984aa8a5b14b42ac45798af23c6e2b180270ae6179c2f08f1a9fef380486043df804e0f7c6a185729fdf0fb47a5437f865a0dfc0a4832098bf078462f4feb9e2a0aba2bcc0270af215d41fc8d429fd314745104fcf804e158c1f98bef0ae615946e84fbb8196036c1094fb9877e3742793c3651e4d3c967928a069f5b130c8194f9380b207027c1c4c30bd93d9e4b1891a9ec70fbc211804f09ad3d8616c8b1499cb33941914f5f87020e0c06f432786460c9c1c08d389e6f0ef47aa43e19e6a134426783e11ba13cd626289631ba20fd426b45698ad6179c2b48f1d9ba2134258ac2ab162a0aba19ec33d09a13c6e63184d49e1b07a406f4f058236064277cc4970596037a772c30106f23b9478b4ef182763e0a5fcc5ab17f13ace2898f929d33) (ReplayFast.packedGroup 6 0x3d4411886a90d3a453a1d8c58d106a0ec42c6c8c9121e17bc2c689ed0b5644b401489491456182c616458d919216342d4890f0bde287c1b280291292211c515860b0bea2384399897917e6061c50a90050a3e0da47bb85b91d1a369c1f548e18e0628022c6ca1f0a1e28542618d7b0b1900a60148207065a0d94107813b03762fd46b8402991c227b42d3820f12f2243c8368e13045e289401489d891c328942d7888d041e25e448788e106c620fc50083f3111a425c856822f142a326c0b684b90d463b3c626826321f613e2470c20f119222344bc8847121e08c47df86a3191e23841318e011d9e34240b5816d142a42b45808c910bc60da480048e19192243c7df86a3189a158468890af084a2854289816d1e7a13e2436c2311ed920fe28b8c07143d20d63148ff68fbf182c79645779a3e16fa124c249160910de280884887531224786437980fe34aa190c4ef0a5d08462bb87de841f36fc13c830120e641141bc832d00620ea44708211106a0e9c89c820f086e037a108c35d06020de41968dbf10da09ec7e589571ae236fc13c904505da042c180907319ae00c47ac83a906f20d7413d886d1f960cb48528f170422238471f832f064204844ab91391fda20fc7988a7f220243121d4c32d06f20ea2470c37906ba36fc13d830110da3f2c19690a512ae41142cd90f30a0a335c41a913890db36fc1bc85fd10da0cb47728835213e3c9a456c13f12c521b62b385fd20d50ea630a83a905da083c74c47e1a04623123e7c7cf09a11f7e2d98d43199234523edcc53193d0df62b08ebd06be0d1413a8d6b216a437469f8c01209e364c1be8b5522862fb4728439d897214941ce47478a420bca27dc5b50ac200ac13a90971b5242bc89143178bea0c5c3a384fa8a7b157c2fc8f571d6e037416a83ff1db90fe680990e885e70bcc4de43759836454a179c9bb0abe0bcc45685b51fe215cc1ba87e107f10bce4e083750b5223842f785fd015a0b7c11889bf065e260473d895b060240bc4d68f9b10da0d8429e906905e62fea29ec515188626e21bacb750b721f7c3ed80ad124e2e9c45685a905be23842f782311ea21aa435186ab0d3a18e45f98293138217d4310861f0c26174c1ba81d508ee112429e80e918252e9e2da855f16ea15cc7f889bf0bf23dd472d4b75937e1ca44dd4abf85c63ca2394cbdf1db917067d58d2480d317047d18e1516ea130c6a68cf7107a185430b84d71cc22afc1f787291df62e9c034821d200d35362618fa31c2a07b47308e1a974f0e14175852f122e225c74e8ba68b83178c7be85c116ea1f3c26185e719ee185476d8c0f1a993a7617190da8f9f131c2f384d707ea3a722e0cb751c2a3e8c8b685eb19ee185c26b83ef12c617043e7516d83da130c70dc9b71256260c70d89d6a2d717bc47350db85be229270acb75098a178c2f388ed1eae131c2f5860309ae18545468d0296eb3e8c86d90751c29226636586ab0d76226246dc9dd130e0db44b048d591aa236a53dc235046600e253bc5211cc908862f68221024e20ba12cca7704c209645ba4a7794f6095c53b4a7f96d629fc1288b7e9fbb019c040847b0ca5288e30a846e93ff237c11888a4923f319426884d7098e247a48bca23122e27fa29ccfdd0a7145a66c985e92169459e1718e7a9bc31d348744c6d9a2231b46f04e718bde08c47384ecb8b663b2a7cec35f0ac23e7413a8ebd142e34fc60082d71a0133d63148cf4a2cb08bc70951638bde39c28b0c13b204208240e04ff786ca306260ac447182a32fa121ce0104863fda8afcd710bc6181a8aec473087e1cb21a6c34d1b992c0e3668e7e94e319a436c84e508fe29c47414a23922e288a124cb0304910a7e14f82ea913f0b8c44f4cd181ba33428adc3cd0875170e24585c2a2b32dec23f8b82995328a47d28ca912e941562b28ebb099d01a60349054a2af0ac4034c06905653f2e7008fcb06a50f9626783e51ba115de1fb90968acb16d42b282330aed3aee2f38ebb12c5401e8038fea9b1308846c44325864a17b28a2cf1d12c60f94267442d894a154c8a2842d0a7145562898519142231a44f551478ac24302816c56520592f862b08be0a277275c28f89c499230f8c1fb8c909e073e1c8108db31e052fd65fa8ff4a27344e42fe8ee4a0673e1c7a34887911231a44434fb98c4a1812706cf871c193a262b484c31b5e31946b88f431e563ee4819446d88da12aa6fdce9f0d4d135609b884a894304fc6fd84d4885b16bc065842d09423a222c6c5af0b1a12d2896ca1f0a2a27b22c6cb01030216326a2c4311a89439e7d78cd907ea04fc26b4da786ca081c6d350a9860220ca84ece57099d36261159054896b36245f090af16022bc40f1844e85a310cc25a8e3305a2008c8544fb58b7e16127c7c5bf1b9d356670785a10922356271dc2731c753e3613890029c1b16c409d83671e9636cc6b883ef07ba179c26389631c1a445a79ac09d22753c0e7a5813b07de451a77ec6a50d662ff2764c09f1d913afe04f8ebe9c6f09cc1e74b999f0e38da3e7c27b1df9166e781859a837b028c1b385af17320f3c7c08dbd037a09bc1398d3d02360bc42358e4508dd061e1b087cf0bce061a71dce3b107d3c0620490e69da3258c4254e9d9d1a373c13d80389b4f04e47c747cf88663ed20c3c43317c21f3c0c38da69c1b))) (q (ReplayFast.packedGroup 6 0x9fc1418cfb16e112a653a8825155603f4469423780c2071c76684a8817b140c06180cb017a032411b8b4101a728f4069444988e62df211bc44914ea00ec5c080bd0c422dfc2a2908f0c7e190c32286490d161bdc8338b1b0f2e2de441f843d088208da41fc62116fe03840638e21012612745738473108d1e5e2248a75170200ec84786450dee18fc324862116fe151405e80c7088e341c8ae8e2111191c4e41f8ae68c6b13840a78af68897436458d44498206034a11dcb1b046f40645be40bd8c422dfc5c180bd0a860ada05ecb83017a2dec11b8aab04760ade5a08107820e2dcc08088cc847701ec033862116fe11dc07081c90476194c38f8a750206232211dc23b0c422dfc23b844914ea040c5b982b9056e2ddc5b8844b0de61bc436e86e50b2e2df41dc84410f6a375421384e5163613bc57b834f0325112e3108b7f01c21274220859716f911260e4823b0b7218845bf847701c2032c5288a530e3e1bcc389849d087a1104224844b088e2df45bc8e4b0b2e13bc15e852b1f3e14a211dc62116fe11dc0708b8504762dcc0818a750c6a2df4220849d0e3e1bca31acb8504762dcc081810700ce18d411d8b73020e2d040e4810314ea18845bf847701c2032c2de8c1516f21c7c3798713093a14ac21e84ef1c951c7e32088248c6b2d0403d862116fe34ec31e84ca847718842e78b7e846f02f45bd8b83046e2df407c8a750c422dfc5c1855104762de22a8d15d0de21b9483f423b96fa03ec5a081c901fa2dcc07c8a750c422dfc11d8b71056e18d211dc05901fa03e412d82991aae08ea11bc0fb1682072407e8b7300ce18845bf847701c2154432091330b9e08da2a8c0fb1682072407e8b7300ce18845bf847701c2173c5c2859716e244cc38f86dd0aa11c7e07d8b4101f2424c53a45518c422dfc07c872514e902f605e8503955603f4069c92716e502f65c1895701a62df405e8a7502062dcc15d82b7046f1c7c5c240bd924e2dcc08380d316fa02f43108b7f08ee03845a088250c7a190c322870f0d161bdc24e843d181e13bc29585bd17862e142a88b810a061e5c0cc8b1a81a718845bf847712921bcc37886410dca19240698b7301fa040c2658aaa81a718845bf82b9056e2ddc5b8895b1556034c5bc8261046e29d2069ce7f1a0e13bc278819501a62c6a4adc0f9119925263108b7f01c21274220894892af18845bf800d12932aac07e88c8924f1884487c5d116fd00363108b7f170611dc070807b001a2bdc03181d30c9e196437786bf093a10f42208b7d181e13bc29488e189be2e02006c62116fe032c06480c3001a2d0484188c98ba22dca006c07b0c422dfc5c1847711921b3469d800d11c22df4220840491c3018453a8075185523263108b7f01c218f4377849d088e11045bc8b7d185610546f88a74911b2b9c423cb7d107f06540cc8b1b02363a123fbce2f16351c8639082830e3f165c5b84621820a29d4085826116e5132e4128a7489531a14076854505c607ea226cea5086631b21fbc36b050d06060c084cb16010f8e2d883670566322404e8e3a879f0b8479443b18b6617ec7188ee70abe0fdc64885ed1bda23dc69343ad86f604dc1d685611d7a415c53d8e3700710eb61f18d4486f7415c82342fb838e193a05fc02b06f900a651280bf0052211c81340bf8052238405f897906be09d42d88a2505f61584064835b9fae3faa014ca2b0052269c470888d11920b7448782310bde211c3058bf913da0f848168a248693334c29a859e85cb060c1ad8d74817f02fc5154287850e04ac64f86a30d4a323c36187f71a110a1e05183671b7a06fc0f6844c8417327c80b8c9a817f02fc487419b8a3e05b425440bf8052269c1b6828705b202fc64d820b0e3e1a8c622826302d62fcc1a489ed0336389c17240bf850e00a44d3819b017e0b9617088c8817f00a44d3836d05ca342414386b5188a327c0958c8f045e0b642f7860f1f0227b48848511017d0b96117828704c60a04464819b079e0b92143c029134e0db41c986cb050d0b9601489a706da066c1b3837b05ca1b2c35d8fc703da2ff2172c19b06ce0a1c16c8c88850f1d342f78029134e0db430783931cf61b0c35286b3193e3424408812b04c605ac1728613050e2324512817d03350b961178029134e0db4172905f14490b964f6851105c90dee4f68029134e0db448786a3188a2fcc647881102d60d2648785ef0b4e2c1c172ca1521da37ea0cdc029134e0db4307890f0bde223444c874d05ca327c7c486a30d4a323c36188111962066c3098e9f0b921882172c12b140237ec29280bf98ca2852014c3b1005225e41bd82e5075a0ec4014897906f60d8c41982751c9e02fc50b8357092230441a443ad86c616c413a8e4f017e12444d48c111fd50b96103837b076220fc172802912f209b41b19003075a18541558f1b005608f241fc37b005225e43a083b0906b16dc63d8ebf1dd51d062d8883304ea17a4860437b805225e41d8837b144a0bee2da8275228d00a61d88a25106a16d41b188e1111a20fc3078029129228ac2fa8371124e1d0430985b90d760bec3ae49279456238444683b1144a16d41b180291292169c4f685610ff2285471c8cf5143d23864ec8fef14490ec61d8888d119200a44a488e113da023c487858d8b521632470cfcf144920d62f7890e8b1b) (q (ReplayFast.packedGroup 6 0x774249857b01be2e1415a8328874f046457b811b1636072c0868b81007e14ec09181450cda30c4344864320ce2d040ac84ca86a304ec01f853b020e40f4665872c860b303453a42b9887a116c224849c8127038c41280930c862e0c3458f7e856f2dc46dd8b728507072c01d823b104a10f4220863d16fa19cc80f84ef226202f213ec4151a1908ee41280e31a6d088615a80de83f329d441288d304be323455541c58db219a420180170289024e079803b104a18fc32186490d16024c6ec9067087a08ea0d1ca750dba190403980090e49041e000843d088e03068698aaa808f329412f403f8256011c5bf8b81018207145bd81f915ee088453a80ef020e0ef413e813b02ce239443781ed024613a437d86ff0cd2190c0898825007e311c0d1412389be048a13ec1c516f6041c1de804716fe2e04060853f0247342c5c14107844229d40238b7f170203040e28b7b16f236bc091903d0c8a1bdc8ae81068443030400088f083f32e040238b7f018207145bd8221170614fc09d8c2b03f108866868daf186d07e65be8b831aee270c7718814838b2e040238b7f01820bcc26d84e117062bdc09e8135027605340f38d19168215143f1852f1b5e130c1828d791399040641286430c8a1a2c37b810109b613845c18af7029a2d042a290671a3a2c6c220843716f9040641286430dfe18f433480fb09d22df42a2853f16822e0c0a6843702022bda060cb81008e2dfc0608b7b083610841f68159029e2d0457b854509c227d2060c1c50c0e03047d941c59b6e04ec0138b81008e2dfc06084231b5e05645a08545144a10246e881c518ce178c0fc85af211211bc72b8c8d119107e62be8468838b352460787a913cd030609d804716fe00041f384cd07ba354c20a8aab018229d441286430dfe009c76c8b8108163d0c0e28b830a7e13b20e2cceb12e5048e2a2853f168230f45c1410798562df2061cb7d008240f421f83b71515011e00080c3008e33f44ac8b8316f62e0426d82f2808f041c5bc812316fa0edc0618001170204ec8698aab008e110c1ea86cf0dae1b64322882514ea105c0a78b7b226a2bda091c0c30002048a083c0c30002041c091c4850961041e083841914ea030c000911916f62e045be81231706122425841238772136c87080fb16824354555411da09613aa083c0c3095504060898b1a81fb138407dcccf1049030e21e8b811f5e030c5bc8daf01f603f420b8a750082041c0a68b41211e040431f410794ea01045c08af702ce302c86b8b831636137c089866b02031b441ed40fd97023ebc0618b791b5e03ec24f843d16f60ed407e8af70a5e2e0c53886cf07a503f60a68b4121c230d45c140fb9a0a2dec17984e109b62bdc5c181e71811030e7d78b81087a11841f3845516fa030c0a78d0515ee2e045bd80d389c20bca061caab14ea34145bd83b908f6209431e86d90d9a100c5c584db09de14bc5c140c1a0f202f62e58b84812b0b2c2488ce6808b09fc04a400d88f211dc5c28d231705001e223864c8003140c0008b83020e2d040e4862116fe150c23b80e1001a127437a868b03ee011457381071682001c06381950332112a006c62116fe111c0068b78808b18845bf80011706041c5a0854308ee0384021819f008a2de40068f9501250036003862116fe032c21e84411c962df2003c00109de35cc00381950c422dfc0008b8308ee02f40638127120e062c5bb835103aa2dc40068aab01f203f407d8a7516e62d04060854307221a2c859400d817a001c0ca890716ee049c063818b06a22dc40008b8303aa18845bf847701c200345b9810314ea018438f8dca801b02f40038195024e031c0c5835116e2241c5bb82bd00022e0c0ea862116fe038416c8283018629d40808b410a86003483e40c38c422dfc0008b8308ee02f42f485e50bd603840388061007644ac323825b16fa111c1108b78800f0adc3108b7f00022e0c23b80bd01c2150c0e4800716ee0c7c57b80c30a521afc34681f6818700044708b82808b111c7ca8d06800f00045c181c90c422dfc2a18007155603840fb800d80022e0c0e4862116fe150c03d847701c21a14346870f0dee14ac24e861d08822e145be8597057a0034327806716f5001e3108b7f00022e0c05e80e101f203f407d8a7516e62d040308543000e0c7c5bb83a707220ae40fc8685214615543e640078c422dfc0008b8301f62d042a180f901c22bdc87286890c8212a2000c6551b5e2e040918a7501f22aac0818b73017a034c5a080c30c422dfc07080c70a8a01140ca81990e262c6c5be879714da11cc04a833706a200040038dfd16e101160918a7501f22aac05e80d31682030c3108b7f169a1a3437b811d008a0ef41df8b7b16fa110468e411d8c422dfc0698b41017a030c5a686870c9215140918a7501f22aac0818b7301c23504049827d08820efc5be40c3838e07145bb831f15ed011607c8aab017a17942f580c3008a010c5ab8ae7023a402a091c0d300e2048c0b34713833e1c4a11bc7dd1635048e03880d302d202f4063812302960c0c180831f16ee034c5a0862116fe39145c08b7d010211cc11b81951f5a195211bc1c70c422dfc5a682370d122dcc38f80fd1555034e06180cb0192034a13ec0bd0192030c13f828905062d5c5b8821f00be300413e4797817a17a42f285eb0192) (ReplayFast.packedGroup 6 0x2dfc0048ae7007a01cc31e86690faa2bdc022800d084101160048ae703b2077c11b8b40802f2e0453a8001090a005c258848500122b9c01e8001087a116422b8aab00e608ec31e8195033e067435e866916822c6c3ea85711d2a2bdc15a838f07460e6c6a38b7316ee0cdc39081d506ee18745c2401794ea14ec5c0800915ce00f403986430dfe13b2003c04511a601140e6827f14ea001c00b805f00122b9c0a68111163602140878af7001604345bf80e90086000411d8825087a11043208b7d077e338c21b821d17062dc423b8093168202541748b8516ee07541bc404580122b9c0a6810f15ee044458d81df16fe010c000815316822e042a285cb0ba22e145b9909905962df402282ec802f022c0008b57002e09fc14282891bc62dca00bcb7f01d2002457380430122192c36e80070346014c0a68017000201dc20a8b7b08ea10020d1c1a3039b1cac53a414d80122b9c021814d14ea198441241a384fe022c000825b1bc60a120a6c007000226940a6417398ca303a0a6cb7f000e2e040a6800915ce010c5bd8173087a04c432f86670ce61c040d18b8309b614fc27441a3877e00245738437202a2c6c2778201226e2d020b9cb7f01d2002457380430e7505365bf80e900122b9c0218b7d08821cea003cb7f16f200245738d070c96198c0748dd3002e001a0a0c08900122b9c0218825047610f4607843709de050458d409380122b9c0cf85430125051603d800915ce000408781d318fa3f3415a866b0ae219247108b4082830024573819d022218f431f86730c9205d40048ae7033a00040e781cd17062ddc2478ae314660ada091c97d032503060048ae7032e04446e980c0823f0004640848500122b9c33b8173023e2dcc55382c90675047e0048ae70222070c33b817509de03c40fb8b810a7612142a085311705046616582d716e603ec5bb411389de14ca083c1ed0012058a080cb4316f503ee0788cde81833a045bc407180122b9c088847f09b61c44277853316f201063cf86db1ba500fe26d8b80801b009c00085d10b962dcc1568b84801300fc00480c116f6003457b8041009f36bc0a6855503ce0e1a020c0c116f6002409d8041099e178c2f583a503f101060608b7b090e01041ff80c116f6002474d40418c7e1b440608b7b00122de409d803f0002105c2528a7521a60104555804f07660f145be844307ad013e0608b7b004e105c0068af70232013c2f585e518c6097a027c0c116f6000409d803f094a434c55580270c861a2c3208487001a2bdc29d814d1682419c58d8d47009e370c68985fd064d013e0068af7007e128c15a813b1a8e00040608b7b029a2d0420b8a75094a434c55580e300f601845c185570392185c314865304f2120c4f283530e6a2e12006c0c116f62e0409d803f0a760004006803502362c6c027807116fe07e431e86430cd21a2c089913f02462e0c252854d21a62d048338aaa80e3013c53a800d01822dec0048b7906a211e42bd8b84809f00340608b7b009e2dfc2bd80bc809f003401a80c1180a2dea006c14101822dec004803f001a013c53a84cf1b5e178c2f583a516fe1554653838701b213fc464404f80e2059a006c00916f204ec01f8001009e2e0c2a781dd0a9a2dfc083815914ea00341a88aab08f23d348698b85054a113c84e8054809f013c58d8b81007e14ec26f908b227d013e004804f1b5e435a027c0fb17062e0426f80c116f600245bc803f0a7600045a08555009e29d406986430dfe13a2027c04f16a503ee004813b1486133a069c041211d03060048b81027600fc29d84cf023e030457b84e11dae1bec36c866914e21ed40898b830fee2df2060c03f001236bc5bc813b0a7600040a68ee316822c6c0a78a75008203ac039863f0c861b443458a8320ce10f40604009970204ec01f853b000200245bd806702022dfc81f8aab00f605145be847b01a629d441280e301f618f432184db09c21a2c5c18af7091215340f38b4112e6419c58d80851b72037c7af82b505f62dda069c00916f604045bf8b810832053c0698af6828b04045bf8c0d14ea04ec81f8aab00122dec41286430d161bfc5c0813b007e14ec76b84e915ee136c08c814d170638bc0a24101801204020a2cb1b20ce2d02080c13b0002040401a83bf1f5e2df46a98aab088200340a28a7482032dec0a28a7501de04040d186f2820303bc5c08475007e14ec194849d155610f4080414596f62e0423a803f0a7618d427486fb0db20902004cb81077a002453a8415029e2bdc09182f2801300242068b7e801300245558145007e003421e844116fa02242468c0f017a126400085d116e60b2c06f82031959003641286450dee190c34580e3027600fc29d849d08ee11e42398b83170a2df471780890e422c6c5b99067001a2d02004c13b0002434c81f845b087a2dfc5be8473050629d407783290de61bc432086e500e60024202428380ba000420a8076828b0ef45c0813b007e14ec000810d0232046c57b8b1b00c601f40e582831556434c81f8b7f008e048c0a286710dee0ca48328a74865304ec81f8b7f0002434c01f853b01de0ae2023c45b16fa11cc20a8a7501de0ae4377864f056a011c469428382322bdc08d8b1b039601f4031802d077a2e0400083a7082a104c53a8b7f01c62094141863d033219a45a0913f1706))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c5b9839103f614ec2a2807716fe300c20c8b7b20722de2058c1c700262df4040864f0d0a194c3698c7701f62d3429d8b7316fe43d420c80b116f1034e0e3800915ce067c02f8d4f01f607d413f8b73071e34ba021c07116ee071c0098b7d0102002457382c3016a2de40698aab0086039402f830501d3018407440d380e22ddc16181c700262df4040800915ce034c53a8061007a03ac074cc73211d034e05a8b7900e22ddc1618b811706000413e8b7b00ce034c5bf84890e7e40fc230841906ce12bc2a584ac81a7071c0098b7d010200040798545193a31dc37b80c1832a0ae46a940bd80262df41db800915ce012c1ea86cf0daa1b343328427026213bc0ca81971dc62c6a05ac0091f3102c60098b7d076e00241ec8ae6812301840758c7301a501c60f6800902d20024573809116f22e0c0098b7d000201c45c28c27136a2aac042844317c6044458d407180122b9c0488b7900962e0c0f4800100e2122451a8b7103da004c5be82bf016226240428083163606e44908aab0e9e110c26040b18b9a2dca048c071060a03ac0048ae7007a2e0c0f4800100e2122451a8b71211e18fc32480b11556067c0488dbb04fe2dcc1648cf2816318fc11f863d0d221904075800915ce00f403081e90002122451a8b7106d2020c39f903f136a0ea44c4827f032a2e1415a8b73211a0de41348dc5002a070c097407196fe00045c1805f1556020c4da80bc80bf0024573819f000d010637283211cfd006601380010ba2172c5b98ef91709005e74184e50ce21b8468d40138012004c5558041002e2de422d8172802f017c0ca8041078a123400b8019163602c45c181cf00122b9c088801315562e046e9865f0cd219cc3ea817515ee13bc21d845916fe31d405a405f80262aac06080168083004c5558017009a02c45c18b8100122b9c0008b7b09b60104053843d08b2116c5bf8b792242410481c404181622e0c5c08b7b09b645640048ae700322c6c0888013155606540208b7908b63a045bf853f0e2213bc89885871caa27da00bc0b11706006458d801315562e042128001002e2dfc242845900be2dec0748195208601c2074c4db207e2de408e879e816b054c5a040b18012004c5558f4509fa02a600484d0812b1534258409380420c246c980a48033004c55580890002024c5c1848f0a02078c06f8019032a38bc0c780330042049c05380a510661174136835f136a0b246fc8b14803302545bf8b8100262aac0498b83091e14047268b7900122b9c02581e30002022406f80a915ee043c6e9865f0cce1a4436c86d70f862dec607843d07aa00640589129035a2d042a28fbc81630ad419b827904d62dc2054c0931706004c55587431f92004c555809317061d0c0d68b41036614040c98121091e39345bc81e30002022406f809516fe2e0402680a9087a1174058827907d626d470740b180122b9c02583b3078a0f545bd86d30de63472054c013155601340498b830a02064c09081e301122c4c66a8874812702545bf801315562e04212800915ce14fc00b80b101d206b45a081c9015203cc0fb86890cda1b8c3ea8af703be04840808b7908b6024c0448001016a037a080c0f30a7e07240fb86890dc6198c3428089084a002457380011ba6002c0078093044234ea074c0131556109404a8b7f002e03060048f451a9102c60098aab084a02545bf8017170214fc23b800915ce06546a4843d08b62de402580b1093a1bcc36983da816302545bf8b8100262aac0ca8425002e352422d8b7900122b9c025843d190e14fc23b816b016202bc07980f516822dcc0a98297191a2bdc5b88b5709be085c73a84bf0665005e53a80ef002d025604a800918c902d615a804d162600e413f826f042a2bb45b88267073e0462054c54107660f145bd84db016902560008013155602545c18459090a2e043c48c0f087606b45bd83b321c22d0204ac4590a02078c21b8789006a00942b681b318d602a42d88d6b0a963252009c00915ce022c0218013168203940cf81011706025458d80c115ee33bc29d8e3e818314040918742812b004c5a0810117060024573819f000e041c0f380950cc6030204ac689023d004e0048ae701d229d40718013163606741d0401381d2109404a8b830a02302c21280e9012a2e0c2808a75170205045bd848f01c62dfc00381950e8630940098af6828310940748095170629d400481411636426c00381950e8605920a0c3c500122b9c0ce814081d305341e28c05029a07345bc848d01162e040048ae716fe001c223819d1636054c57b8c2b01d22e0c721850119723092074c0e908ee137c0a241cd800226920d1cc1d17050536004814d1d02135a0a6cb7b170200245738b7f000e03a40ca819d1636054c57b8013209a05345c1401389c211d40048ae7000205345c185010c32153c7179129056a00d4009884903a230641a38b76829b1384087847503a639da080c425012a00245738b8101ca07240cf8541000e07dc740868916f21b743cf8100812b29d4071801680bf002422c8172802f2e045be800915ce29d401e801716fe14fc23b80730c7a190c32286d90dfe1bdc24e843d0126017c5bc879f02e62dea049c53f16fa12345bd84db09d1017e5c0801716fe14fc53a847700122b9c01e80730c8a1bdc24e843d18ca392a029ca751702) (q (ReplayFast.packedGroup 6 0x127429f8b8303ba0062000c00b168200fc5bf81a3007e2dfc002801b07fe00940048ae7000e29d40058b410002005c7e1882501da2aac5b98045036e0a84790401780262df423e8041000a006c1ff8035002e2de41db800b168218f436684271baa13bc58d81d7031a08244db4041807e2dfc0028001016500fe0098b7d002e2de40038a75207a154431e863f0a761b340208e7f227a2e0a00dc01716f2001c53a800500262df4243849316fe2e0c81e855105e618f428e8b02802f001c53a800500162d041de840d07fe3d545bf80dd08e2124c5c28b83170214fc00d85cf040e32ac5b94007800a073400484d6800b00140098b7d16f62e0408e87b4800b002c5a08b7b00122e0426d8b83000a2dfc6328c0a800b00140058b41001207640038e4109a1001e5bd800500162d04003815314ea004c5be800915ce00f407780730c7a18fc32486cd08f6005c5bc83b9028e00fc555911d087a101201fc00b168200140ec8b7b00262df40048ae71bae110458d8ffd1715006e0058b4100262df40048ae7007a03bc2a8807316f2191437b849d087a110488e8aaa800f006c53a819500162d045bd8b8109b62e0c01f820900162d0400281d9000e1a3c5558b7f00b2005c5bc403f96f62e0426d8b83003629d40058b41041202a4002812500122b9c01e819500162d040ec801316fa2dec1dc80670102001c5558083035a1a3c58d8b7f022203bc00b807316f218f41e0862d042a00e2003c00b168200140ec868f000d006e0058b4102a600165bd8af71d72004c5be8b7b000a1ed40098b7d077211ec73940178026030a002c00915ce2bdc087801316fa2dec23d800b1682000421e800516fe006c5bc80171706122404a401b95ee00145bf843d16f6002c5a0800100362aac01f8a750832011c5c181d30085011e2a6895880872e04270800915ce004c5be8fcd0ce21b843da403f80262df407e8b8080372bdc0028b7f00262df45bd847b00162d040048ae7207e06b458d81cb00362dcc6068a75007a03b45c084e100e6071431e401ba07e016415181b6800b10f40048ae7021e004c5be8b7b0772019c0058b4101020004220843f15562de402c911d1bfe3a1c0ca8b1b039600fc07a8b73052e0a745c08b7116ae13840028217003500fe0e5800915ce043c5bd800b1682004c5be803f0cd619b433a8fdd02ea0ad42788b8303ba28bc24b8b8505760afc5b9829716e100fe0e5800915ce2dec75c8fcc8017010c02f8aab008e002c0308a448017002c0218b7f0a8603cc0098b7d08fa0724040800915ce01c4329865118ee19b46458195032e2c6c01f804b16f2002c0048ae7077a01dc57b87d5170101de000804300be2aac0258b7900b2029413f808302423b8c6a38039075e0cdc1a7821504ca2dc2038c04b16f2011c0388af700ee00fc79b8b85057602c45b9403f96f6004c5be83b90dba010c5bf803f018901de021805f1556012c5bc80590106002c5bf854301e6072428d801300122b9c000868903ee07ec0ca819705b6029458d8b73052e0a740908ee31ffe395c2824071856a010c0058b7f0a8603cc0e4800100e22dcc0588b8500ee19b4344871480ef0024573810f00962de40238077001502c615a804300be2aac0258b7900b2000416182bf16ee2dc46f7829708ca0e6417740779d063cdc5bd40718086243a025c0470086017c555800b16fe150c0098b7d0aa22912023c00b00862dfc2a180f300262df423e800915ce011c5bc804b076e10fc6bf404781622dec021805f1556002c5bf85430392004c5be808100122b9c000841514ea0184038804700ed02c6021805f1556002c5bf854301e607240098b7d00020ee40588b791702136c06286df0dba1a2c37980c1169902c60098b7d0772002c0218b7f0a8603cc23e843f093a1bcc01f86dd018901de0ca8d52808b118c2578da280872e040218b7900262df40048ae7001601dc58d8045020e02c4179404580262df4040804316f2002c23e81c9008a024453a83b7082e43845bd40b3890e3372058c1df0a36004c26d8dc316f6121c682840f078e372428289aa80ef04440cb84f11ba639f4100404580160004058804514ea01dc01f902516f500fe01f800a80ef105c01f8b7a808b02cc15a804316f2004c5be800b08fa01dc0228a8716f501160048ae70002121c5c087d5004e2bdc06f801316fa077c40a8044816302cc0588a7500122b9c0218b790096002c03986430dfe2e042a084e88163004c5be804316f20edc00582f3082e2dec8708b8080ef30c432180b300122b9c0218b79009601ca021cb810086002c0e4800915ce15041828071807a423c6498e90808700245738195033e40fc555400b80262df45c1800b08f611cc5bd8b7f016a1eb45bc400b80862e140388b77038e2e0c0098b7d010200245738001001629d401e80eb01d20af422781e31636065c1d0400b80862e140388b77170607b4004800101a6002c03b82bd0162113a005cb8300262df4031800b00ce2bdc5bd80e516fe09f45bc843f017903960338b7b00121eb420b8e531a09034e5c181ed001203cc07280f116fe2aac5b98083192e02c60f3816280ef2e0c0218b85092e01c45bb81c71702004c5be808100122b9c00086530ca2193c36986490d0a034c5558083009a02c40ca8197014e2c6c21e81e301be) (ReplayFast.packedGroup 6 0x16f42f985dd05fa139c5e9862f0edd024625e82ff022d019e0ca833700ce023c0cc8b3b1a8e2c3c00ac6570c661a5400a811504ce0d0a033c43d08a62b740488d491511018e21e8195066e37dc57880630a6e123c24980670332114c1e8809117a62b4c6a48a8480cf019c0738d471672398c59a40e7961a398c584406789c218cc59a810d0315018e21e81e303ce019c577806320f618cc0d48015022a023c8894067832a065c0cc8c8315be434c54a4061818610f42d3849b018a16f42dd853b00c214bc6fb84ef01ce07c40f78067216e14dc52c81e303ce0dc45238c831481019e247849314be296c04080672121039e29d80610a5e13bc061843d1bee169c24d80c50b762924675848f0926297c0738a5a80c3030c21e85a7093603142de85bb0a76148428b8a6300c2292c2a481090e36121c242870514ba298440c80e78772336c71440618a7607c40f78061090e121452e8a61077202046424061896237cc08280ff14ae28b451d8061104a190407340c58a2e14842f9853b1e3e3ddc3a4874b0c721c5c2e98549018a299c531848b096204141308a2c818b06546fb8af114ca125c29b81e3148e065c0cc8a3f21a628e2061c0c5029a1484093818f0186061463481750e8a25340c641858186063c0a690e90e8a31a40ba40c38186049c0c785f9029a16bc68f8567018a065419b8191086606143b690af146e0b442dc82630b12104c78f860308d61d14313808b0d3224544528e9d051d0646093814d0ace031428b860b032205b440c8ddd0e1a31342dc86bb1b9e098c1a185d70b8a1cca0c8cf5d1331063e0628046831b2684197894282eb03143828819141d049e0a680c50a7600a42b381270a4217cc29d852f02ea1d14353894d06d2065419b8a111f4a25140b685fd065a2cb40c89127064905d63828819142103160a6912f018905ce095837a818b05340b9836d06e2065419b85210be614ec0ba87450c3e16e40c680c50e5226120c6c5b90b6615845f0859d14aa098c615818d02da206438686bb1abe23ac76e88e8831b24a419789c682eb0534352820b0e0a20640a68173066e235419b88eb11c615fc22641738c461d140cd86a521760fcc1178daf1936238a0a6c14d018605ca0a6c14d02ea3d744f441758186262a0b9c14d02e625fc7ae89b082e723b40a6c9eb1b6e26ca0a3c5610f26451c4d4835a805b00cc01683e0828b352c26841418a2a4422022c625183231942618045069504c67528c451e1d037e06f8d02825f17bc8668e130c260b6411786bb1fc60aaa093c4c3096902d630586310d5e02d43ef41258c2a455c7ef405fa0ae017a091c3ed20a904861b38f34823f16ac228411d87be306a08cc56b1cb104462af902a821f07841a641078b621fe2080c5b1222d03f62fa8e6c81f7183480440f58b5235ba078c56d1e0103be0038db304123d2c8b0902117de3e4c84040ed85d62e8a075c43d0956126c5e540e58eba098c5f2400b8602002c78440df8a7a31bc2da856281af261c17088b081a716a42d388b1075a26ca062c9cf13ba25844398987018707cc1fc40bd86c20d4a023c047130627547ae89d2808f02f44e580471256275c3a385fe817b239c02389d50c4a275c495836f017a0bdc4bb87ed115d011e4ea8bf1008d02f64ea80bd17e2011c05ec95f017a272c17989d701830b8c53b40bd92be275405e8625025102f6495887113a617e405e8c43139502f64eb910303e61ac489d404791ce275c3f389cb008e18446d58ac3017a257c1b6828713aa21c484286c30336274c74489c4817b275c18083452152364c4e2836902d63e441794047939645ac1c780ad008e0c040608727017a1c2c06181f310e2035480889c502d632ec17940c3a2d602b432e86c3170d030618089cb0fce143c28b8515138a21c44d780d5030635d42618f8506c2202c7858d7b085e0d641158cd8808f272c473916b13ae02b44af836d0e6e21c40238515135e0a1c45782e114ee0bca023c9d722d6011a05ec369015a239c17190cc816b0bdc6cf824f188102ce2b09057216a20bc7ce9058816305b48378d98815324046db88e4814b1b0c62e409586be3402021c903120234cc1f689050bf21e3c2d68bbd0ace010c7528d331aae3554539884b151a349c1f983ca8107130c6cd8e3321c606bc58040778c1a184c35d85d91fb6366429382190d2501c62f785a90e4d017e00584fa80270f9c25284cf0026288c2618f4d18e23f9a029c97112ba23b44b7404b899e135c2f584c51dc23742023c2e3206901160d88b0080873f4c2ba40419fca2db201fcc6f19863a9a01ec25514f9006e46382311219006646181f313fd005e2df80d6802731a4216400d845e2fe2005c561216a08cc11a9059087200e2004c5ef1859001e46282eb115208e43f08a2513aa2d6c19a8a4f14f2002c00480068017242c806861317f6384c4d186cb0d421aac131897520d232cc149830f06020da40cf835306c2222a004d1551e06222a003c8871d2e40ca002c91b1c910006000800d1705000605a8b79000a00042098b7f00262df400484411556016421e800b16823a1c58d800714ea03bc2788052801b002c5a080b516f20014000841316fe07740064009800e29d4000800915ce00f400280b516f2104c5bf80ef00e6191437b801316fa11cc5c0800b1682))) (q (ReplayFast.packedGroup 6 0x174001805b00d601ec04080dd1542064c5498ad91de62b2c04e849502f22b4204ec08100f62b640858ada80b701746d9805b01ba036c248838901d202746e68e930b3202bc2f6405b80d601746d9800300b603a41b38c7f021e01ec03f8c5f156206bc7138cad024906be03f807b18fe064c5478ab7181e2acc0bcc4e5013104966358035023632ac6de843a821f0b2c39e40e9800631fc02e836701d232dc39e40e980f6000c03f8ab900d62adc02e8db302162ac202dc05b015f17e43f5405b80ba36cc2cb805b1b0202746e68e9305810276035805d1b66000c03e807b15462a940858a9e80b701ac02e859700060d9c03e807b013a3fcc02d8aa3154a06fc54f861d025606ba02dc3671d1a2bb4001807903ae05e40e0803900b606f204ec06b00ba36cc001807b181e392c21d915b006a043c0c98fd1024a02640db8a3b152e2b5456780e909c6027405787cc813b020442281b90e32151c04e8809105a11141d541b7813201ec0858ad709ca2a62092c07b159a2b2454884e5101e206c28f880c821f01ac02e8db3000601f403d8aa3154a042c54f831b1539042e30e809910761474416406b9b6614ba02ec00300ba01f403d807f02f609d454d405d8006043c1b3805d182e06fc03e807b02b62a7202ec10f000601741a78e27038a3e9a02ecf8d021e017413c8e270596393a02ec17f0006043c1b3880b0b5e01ac5d48eeb1d920174092406b80f205fc41a806b08aa042c8a0406b8b5e01e4035846a821f043c040807b000601fc13a8ab4821f09d46d9800318fe05ec0e281b7021e24740e141c580f601fc1988aae8387456c8a085fb1f4d06de867802b1c9e164c1ba41af8f7e02de0c68798815f20ec1b6805281331f1440d836d0f6d01de3758ec08007028c13f80af016e02e405d807d010201fc0e28099000602743e68801103a014c2d385111b3201dc35c85d51ad1027603e808100f601fc42281b90dd235f40e187c0813320ec0db880880070d9c0d781c51d8a026404e80a3038e20042d380028393149440740038146200440e8511013202741b38195015e000c03c807d00fe364c2d882750bd20c041848e0f06ae44143d38d5901520b5c69c8b111ee633bc57541c780f201f403f8d930b6245a413a85e906121f447078b2306ae35644da8b110a862c920e2c1af014607140e480a300fa01fc17281c7039607345918b2f05320a5c1678ff907c5073603e807f093620243d98d990d761d3487487fc8397028c0e5849b10120db43d941cb80fa020403f8b3916460a5c2cb8b270b9a2cf20e4c7d11bea3f620e3c07d00fe1f043d885150b4e359c3c341c5835e0274172883b07921f3403c807d00fe014c6cc836d0d761d343f584390ace07144b48deb0a36246c4a687a6838b16c403e807f04e6407458f8ff91ae5070e3d987ff189e36620dcc07d00fe323c0dc87c9105a36643dc41b9991e313403e808100fe361427c8d830f7d06de03e808100f620b440d8d7d1ac232ea0d7c1af014601e40d9c12109a103ae3ec89b701d506c67d187ea834701ec03f80f4833b1dcc2fa882a83371ec43cd8f790f7d066627981978d6e064634e80f483173e5c65940839846020a08fc18b09f1020e3ca81910ed6065c3bf807b00fe0664041835d0f7a13cc35b869d0dd6210408f90970b520a420ccc0ab0b5e14644034083980e020a0cbcf530105064604187691081063e2798794831712e440b408398462134041818b18461e54413807d0102361428f87070e1a1c2c62286bb0e9613cc3de820f0f5617d4802861f06d216e47278f510efd06366ca84f28317308c41b40839846020a0c2c5170a2a1d6a041c8410f2a020c3b5883700fa01fc0c283ad0056201c3de85151cb90616041876b0f2a1dfc03e807b00fe08c42c687ab20923b3c3de40838f2a20dc28b884d0c1601f403d85ef01061dfc0c286130e4e1a0c37681a9023e0c4a0c2c5a90efd020e04186e9191e13cc3de8175868a017c4204083906e020403d8d7d100e0d1404183f31081047e1e880811082047c1f988068243179c26384c3098a04548a98121007105361b084c30992060c6c384a11801019e03380a8819f021c04480cf01a23842093c5191ee5042e08584ab0b6e11b2080c56f0201045e66382b2822b00dc2d8856f04e60412086c039180240c2084cf2f047904162ce8fa90b4103fe49985f7140903a654b84e115a9039e10f821d21fa30fa062c493185100b60168c1e818716a4004409185be3f02046c9fd19522842033cc9f00a5018e17b8c5506de39a4127831680c3326c02940158a2e14842f9860b0a76030c21e85a7093603142dd85bd00c21cc407d863b1c0a1ccc393870318b20dcc1b686f9191e1a0437681f11aba018c00a816b0672066464180ff1afa12dc25d84250856143437386590f8e208c19787a2802b148428b80c30b4e126c2f9843d018a16ec2de860b00c218ec3818c5906e61c9c37681f11aba1a0470286f9002a114c0d483d117a604ac83d84e7096e134a00ac5210a2e030c2d3849b0a7617cc21e80c50b7616f430580610e6218ec3818c5906e61ccc64787270dda07c46ae868100c6019c70286f906da18c40ca8337011a023c68b80e9002a024407380ff09b204146a38a6b18062cda082cb0b180629a207fc4e70776177a073c60b0a42) (q (ReplayFast.packedGroup 6 0x16c402c8003010601f403d805d0eb21f343128d6d0f621e1c27986b90d023194022812b0f8214640d4405d8b62016402e835f068a017c777883080bb0164001806b0eae014c3c285ef0c1601f403d80450f66169c28c805d0e4d01ae03e807f1b321acc87740658006020c03e807f0eae36643ac405b9b4a1e1a02cc05900061dac02d8519100e31a43f7405b80b2020c3e980030ed601f403d807f00b61dfc07a869f00bb1a04763405b80b2020c3e981750f7a063c35990ef1099016604187d300061dac413851300b601643bf405b80f601fc07a805b189a1a5a02cc0030ed6020c3e9807d00f6209c2898059035204ac03c808100fe134440b84b70bce131442680b11bba1ef42dc87cf22a50166001876b0a2601f40408679189a047a007c55b09ae134481f85330aae290c55040038006020403e805d0d2e31340078059104d016e306807d010200442ea84f8801f017434e86c70d2e323c04180030fa6016c3bf800f00fa01fc4268d990f7a0b8478883c280bb000c02d877f0106068c3e9405b8006017400187bd0006063c35c870b00b636cc413405b800601f40408059902e13dc426400f800620dc3ca8059104e016c38686bb001e13cc3de400f8006003c3bf805d8056210202dc07d1976205a02cc0830006003c3bf805905ca1ef202cc08300061f4c3ca85ef001e1dfc41b807d00fe183c279818d1d9e1acc647812b045e1b0c71a8141100d003e0018795000620dc00788270a1e183404187d30bde004603d807f00b5003e001807d00fe1e540078e5f0f79003e00187950bde020c3e9800f0f5620dc0c380d5100e21341b485ab0a2a182c6ef400f80061e540018837001e1dfc00180110f7a020c3e982e5104e015c42640118006020c3e985ef00fa183c1fb836b1ac6201c6478140801f000c04187d300f601fc7a881910d51000e04181b1001e0174001801110761df43d380a906de01aa008c00300ba019400780111d8a0162008c77b0f4a1e2c008806b85ee25da02cc07b00fe143c02c80570f021e642f7805b8b523ad202cc50f00fa02043d7877300b61e0a02bc36f00fa02046c28ca1200900463d2836f1059003e007801104f60c042fd807900ae336401a8ed080af015c02c8f4a80af003c02b80650a5e004413c8361010201ec0e081bf069e0cc45608ac5157a16442cb87fb1e962b1c79d83ef0c3a03ac4e84057801e004413d83010bf601e4456813f09a90046007800300ca0cc4180836106b217ec040807b00fe2e3c55783cd0a6a06b45c980570022027c02c90df212e02bc418401180fe2d640408b8f00f62abc00880af0efa08c4054405780fe02045c7807b155e015c00880af1076072440e4065801e01e40a6405d8006003c3bb87cd00ba1f2471e87c10b5614543c385ef0fae01dc6ae405d8f9a000c3bb87870a1e183403e80810fae016e038870b1b09003e05c805b001e000c032833100fa020403f8b2b171e3bd45d9836d00b9019602d85fb001e000c040807b00fe1dd4032836900d60cc45608b8f035a28dc5a38323072208a47ea8b9c80d701f4040807f15422c84662878504622c5a032c07d010201941988b2a80cb020403f8065196e3bd416e8b8c80cb02041988bb280b7003c001808100f601fc1c2805b00ca1dd43df879b06de2e5456582e1174a0b1466040658006016c03e807b00fe01943c087af06d6065c6b140658006016c03e807f1b321aec3a680650f4e43a43d0406580fa01fc6cc86bb0e9a1adc34e81a30efa3d243bc405b80fa1ec43eb87cd0f3a1c7435d874d224a1f12007c07d001e146c035805b00ca1ec43ce871d195e2532032c003001e146c035805b00ca02640cd406580fa01fc0ce877480b7003c28d80030172016c03240b980061ddc3d8807d00fe03a202dc00300b628dc007848f01721b0c06e8f6a817301ec03f869901e901ae001805b146e003c24787d70f021efc03580b901bb0da4875907680d71efc3c087d700fa1ebc1b58d630d661b0c7b5405b800601ac001807d00fe016c3bb80e90f61016e0078e3f00fa01fc02d80dd070a1e6c1b78b1e81bb01f403f83311639016e28d807d00fe20ac1b685f50be62c7c1c281e907120b4c58e8b19063a33fc575400f8006017403f805b001e03743d8810b070a1e6c1b78b9682170cc45c940dd8006003c03f806500fa03742f9882b01d3397c3c340dd8f8a000c007806501330db405c406580fa01fc3bb87750f0220ac2f98778801f000c04c8065001e1df42908778801f000c04c8065001e014c29087b6801f000c00780030132019428f807d00fe0d0435b86eb01721f2421980bb9aba1f0205cc07d00fe0d0435b869d00f603d2032c07d00f601fc3eb878100ca1efa04cc003013201ac290800e815f248c5c8409d8f3a0db43cd406b8f021efc03e807f1cbe1e62032c1970681017603d807f0fae1e043df81990f31016e00185990b2e28dc7e287ea802311646d1400f80fa01ec03f87cd1076014c3be81971b31000e04e800300b62a8403d808100fe2ad402e800f15960a9c6da400f8102016c03d8003001e2b6c6d9805d00d6042c56c400f800601ec040805b00ba2a8462f8acb013a36cc0c98a9300d62b6404c84e515a2003c03d808100fe43c455a400f80f60204008800f017202ec2c08aad062a050c032409d9b66) (ReplayFast.packedGroup 6 0x17bc3f880ad0122258405586130d961a8402383ad1162035c8348cb306d207b4058812b1ce102c61b081c10376022c0bf80f50526098c1179003042102ae03d88730122258403c80b105ca02c4055807b10e6271c2878b99139d02c60558079000d02ae03c807b10e602444b085b3075a02c203dc079130e17bc056807b13ba226405780ab136502be2d390c8815701ec048c9dd00f2261c01480470abe40a48b3407b92c2011c048807b09f622c2048c07b11621fc411a80ae80f717bc03c8987015a09fc170804701562fe44d983f30b6639ac6aa857880f3011c2b0810101de258403c88b10b5223ac03d9165194501ee077896100f222c4048887311d626cc7df8cf100f5040604888730a2614644e389b302ee2752077c09110e60d7407785170a32273c4d98629183103be03c88b10b5223ac0568da50d3a03bc004892e81df01e445888eb1b7e098c436407980f23d4c4e7407980f2277206ac5a722ca3a9203cc09110e6145c47585ef05e603542f9801512c203bc03c8f768123011c08389611896273c06988eb0bde02b4107892f05ee02444d98e3d138e143c05d8c51188a0402083c8eb0216041c64d410b845e3a9402341079896273c06988eb0bde02b43558c450c2602ec28a89c700b626ca080d0171e31034e069804681df1fc42d38047017e26ca075c2eb16b5021e04380891a6903a61838e78801f02fc00740918b4e0242073c60d09e9018603080a881cb24d400488f481bb092403b400383a6000a06ac2f30a42277203bc9fb00ee035411982350b6a204c2b18f1c81ab3a944fd407781aa264445c807700522fc449888f304620f3c5014077805227dc45c80dd10fe398449880d513220b742d488f30bde3d4411882f7188a2e2479c807701760da44b3826317fe27c206ec0dd1cc224c206ec0d5132227dc0f980bd11e503566118028817b3d446e08cb28177183469840b986c20faa05bc5a90462384a058ce4701de18aa057c2332289000e0018c7c815708c4475409f85be0b8c455409d8726261a04cc515093616a4703865b1d4a16e434e822f01c9024628a81310c61020e75d83e509a1020681b802880ff247485b407d87d241842f0860680f708c404840799b8e00a203bd0bd17c901c65078fa3140d01ae16f82e3114101965098db71391015e2d481f300ad017e167808715c63bda02ec489223d016e2d7843318d2060426190a71c0612d202cc2f50179015e8288f8a808704dc6008e790071004627d822f061e0c2c09582f506f6003e02f8f08801709d405f814680070044041878700061e74005877700f61632001c059001e020c005801100fa01ec5f887cd0a2e010c0d4812b034e07b4198800318ca058c0b487d70a5e3d6c7718c871545010e04180110fae003c041801100b22fc43e685170c161e1c34080830016004403887768023003c005801100ba01ac3be4011801e01f403d807f05ba00440c5828f0c22069c34086c9196500460088231001e07cc05480590c4a004411782311d5a36843c84011801e004416e807b00fe0a2c34e86c700861e0c85c87988087003c005805900f601fc07a869f0d02356c02b80110085015e00580590462010a008c5ef05c201ec03f80f50d3a1b1c1cb869b188a42fc18785db03420042021cbf1008501166308cb0801f000c3a980030ee2000c007876100f6020c3ac800b0ea201fc07a8697189a016a007c00300f6020c3ac800b0ea201fc07a8697191e13cc3ab869b188a01642618c650256385c3aa8f2b0ac21d9a005c0590016015c41d862500061dc4022882d0a2601f4040807b103612e427c83330e1a07b434181a90256003a02bc00b008a01f4040805d103a015c33c8c4d00c9015e005805d008a01f440e808100ae019627b880e80af002c02e805700fa01ec022881d0a2606a409580a90bde3b14626883106f64424400405d8362016202bc00300161d9402280030ec2016c385805680b701f404084f70ebd015e02c85b10c4a1ae46b680648017011402c8003010601f4040807f0a76002c3ac87710ec201742878d850a3e015c38687550d76019418080ab04ea20cc1a4810a8017020c022807d010201ec005882d0fae07cc19984b91035002e022807d0102020c02d8d5b0cf231346c2878b0a2e06e433e8c45008a000c03c800b06fa2082005c0791d1608bc4108f1900161e9202dc05d0a2e0114001808300f201f4040807b0f0e1f246c287090e1a1bac34186bb035213cc09587b101760f8426b803301ce0402022c077008a016404187d700b6189441d806b9ab607cc34086c9170d016e022805b0f7e0d7c001809900d620ea04cc05b008a1efc1af807700b23bbc87b80ab0a32202203bc04500061dc2035c61b17ee0614055405b808a319409580b6808b000c041804500d61d6402d83450f6200543e2405b80d6020c02280030eb2145c30587c11aba169c375805a80d701f403f804500d6356c33c8c8f1b322fcc33f86eb00b2000c03c808100f635f403b83451b1a1eec3cd85610762041a03bc7b300be200a035c00300d60d1402f876680d7000c03b804480bb000c30b835f00d6017403bc75700ca1d7c35d8de080bb0164041807d00fe356c33c8bf3191e36643db86231e920172035c05901061e1c3d887c509e61aec3a68623224a017647f809c808b)))) (q (q (ReplayFast.packedGroup 6 0x86c0088a7b1fc200341bf81491d460cc444480ac801b20f409a802107ce133c2f380870b5e04f42f185eb1da20874707821b2186129c640857705ae3394006401187ce133c2f38011047100861f3883d026a133c2f38087027a178c2f58ed10b5e3b2c010827704e6088c63d80310292001c1988ea280433b448868bdd0485003e7d781351ba20154843400d9f5e0f9c64c4003808e00344768003001a308c4cc4003808e000c00788f8802316b42b94003801a000c035801080070194001800d004200966b885eb0c4a408410481291d1e42c429c40218042245c031402180d60032008c939001a000c198915e801f23b4006ca11001e000c01588fd12da0be40078003001a00447a38f53133a05f403282e304c60114670401191fa25b400680d513c5003e02385ad001a003c0148e311a060fc4661400f8ac216b46888105077e10d4012803f212d00365088d3307e62842005c5b90101000e001800b127a00d40108a11001a42ec1178abf00c900360018a11001620a444280d313c6024446085a3011e0272005c003004201944428035001e182c2f7800b10f6184c44c896d1c3a31144f18a1100222304170800d1d49002e00180651052034c1f0830300ae25b47e7800b000d015e00180350042459c014901b1421000e0018bf100ae189467b893a80af0084032836f006a000c02b83930d861a9470b812b0fd1015e1718020806b000c47e862519ee23ea010c0d3000626743128020801f000c00780350c4a33dc2d488be806b16a4460400f8006034c007862500ca267447e88290b4e28444f180bf02e625b464f836d0d4a0292010ccf71335003e0078029105228442af85a713c63af48299144801f000c29d80710b4e33dc71289e080170f8401980231f5e3f84138810d16aa0512001c0650016003c069800312a221ac00a898c801f002c001800f10ba235c477801500c9003e001800b001e219c03280c110f9003e03285ef0c16015c0f9800f0b4a169c01083f905f20db431b822f13de340c85d89e08043226c4b58e2512c9003e2f7860b0155002e50380a901a6000c02989971102002c49b8e611415002e17c860f0bde0dac03288990e9a02bc5048eed13be157c2dc8dcf01fa098c6708be90fb6323c2e481a10e65000e00780350006281c054800b1e323d4411784fb1175002e06989970d4a1b0c5068c5c8007019430580210a2e00d400780d30132000c0618999114216d400585b501a604447188ff10165000e17b85ef0bea182c28b80d303e60dbc7918057221e217c03c9103072a18dc09686c50d8e1b042d28523045e1abc5f983191dda16f42e485c70006038412880f7011602d41af82b1056609b417840b5917a340c45f409981a6237412385fe806b00d4007893900d723b40234035801e24f40698021133a23f450581f3116602f436188c10d4a0044508402181a621ac007886510ba2204032860b157e00d4117885109f6220a007c0650c160084440800f2152214401ac85d0bde034c435888301323f3c43b400f86d2008444080d310d60194007885105c20e4c3608bf30c4621f2007c7630602003c441402181a60c0406b80210f96228400789988043008450380d7004222ec40f8301001d008606f85ef01ae01941808021006a343c007403583e6145c3058035072e1b0c32e8fcf016900d6069806a804322f4687835f0602034c8548d9304ea0e041c18d2917da008401a8e51141d037e06b83010f1a223c00788f881af019406b8e6111f9035e069860b0bde39844ce80571415034e61180df01ae0d8c41480d3065a28c206fca0b01be25b44428065002a27ca06fc0d7208a034a06bc06501be035c43d8013008d035e46085a92236387462288fd01ae034a06fc8c10b5223f488d80d31112387462280d79f7e083c4b640d39846284461188fd127a221406988c10b1a00a4047902f13c5034e0328c2301a6278c2d3887b11fa24f417b911b1c3a31147b2830a81a7308c49e817300ca17d461188fd127a0bdc41480bf12da0dc406982630eba16e4774830c81a70dc43ed88fc816b16a42d388b48027004c41e40b18ade00cc13d830701d242bc78340ad811a222a04ec2eb11520cd455d407b84de3f5c39e405990be19ec0d2404780b2308c023898500f602d402c809d0c4a02b42f185f10bf61344496812b06de385c35186a517e61b0c6ce86a6815b02c402c407b93b6011e056807b00b2037c02340b580b223a42fc80b19886027604e80ad9cc2016204ec04700f6016406f809c8157414436188b2813b016461188e913b60bcc49689cd130a1484031400b819e0d7c0054091822a020a03dc5ad008d01060208b6e80b323ac02c804680f317bc05a405980f621cc0698079130e02b402c83670b6a024404e896111b604ba04ec07b10e600ac02c4091812226cc03d88730a2236cc4e34059812226cc03d887301a601e44c385ef015a22c404e812b00b207b465986c30cba144463289c680b30274095807901ae22c4118807b10e6034c03c89870bde02b405586131c2641a45fd86ab12c20da41318059061502ae04889b300f621cc03c89870a22271c3f289611cf6277204ec07901ae22c404889b300f621cc06980ad1ede458c18785110d521a944e3869d0d860a3404e88db04c60da45ff409180f621cc0698079130e) (q (ReplayFast.packedGroup 6 0x33b46a88005045608b2016c40d00d600a42fc8c43005a308c402402d810201ac01485f9181a310c0138e61005a33b4259814b17d613340b0408180d600a42fc8c4307de0fd4255406b800e0fb4023402980d600a2038c3ed0ab101ae035804707da39844a1406b808e01ac20c83ed00e101ee0958079807e1342038cc23062200346fa8f67071626841888d3d049a289c1b7825880d7011c1f6806b121228943f4812b184618944d08edf144d01ae02383ed144a310c2fd894280cb00fc005405d80ae0172031c4ef18d5000e283800280bb1424001405b8a16000a02bc4330005015621c8002804b36cc012404f8b6201ea00bd071002d012e042805c800b00141124045815225ec02940439e2a3a2a00ec35f01620224050845b0072007408d8092807f130c00140358b6215bc576827300f64282018c2df05c6229a00ecf69003900ae70490628017141400140099ae6000a003c00b0056001c4d1820d001225d45148055128a0dc448583651dfa1d144a680070056268c0189094805700ac445800912ea242c2f78a29006a000c07d89fc806b222c01a88c50016001c4d18ca70932242c2f780091452182c6d78fad07a2115471689ea806b002c00389a3194e00244ba890b05f228a4421836314620cb48a689451b2e0dc4095897b061a05b43518bc7000500ae00389a3001616946198a788017286c005800912ea013c00ac00d008d002e50d89fd001225d400389a314520054445905d006a27aa004c9fd000e268c00580090972000c0c480428017002c53c40098056403400389a3041e251451489fd0be6182c004800300ae286c87c85210c623ddc2dc890b00861fcc37e40098056222c2898a290016231400389a3041e25143058009121500ae00389a3041e251400588c50062242c53c8c4b1452182c7a080088017242c80689fd000e268c107894505ee002c7a980030b6209d451485f314363d0401585b90b3e10946b5855d073900ae25c8f1f1bba1d140b587051c5645a2005c3450085001e485838f000e00ac5148045111600fc001800b185d00ae02d8a29009600fc00180451116144c2f7802a808b01141c78006808b0654022405b807e0e3c51489751f4a0be44fe90950be6399435382d90e8a1d3435286b31132326c670888b045e098c14088c506ce3222021c043111627ac02b8a1b1452182c6328daf07a240344218de909361dbc7168425216a231202bc03f13460d74514860b0086222c4218c0700ae242c7618ca714620cb46d7894508be049c4f5403f807e28a2021ca29006200fc4d140319896010c82e89eb185e081c01889750306379a018cf530062286a021c3651086130c02d8975030e060c2508f710992010a02dca1b00b6013a022c6ad1116210c03184d1008a16dc00680a321ce36f41fd811704e234b480140638276222a02bca79068a30ba02ac9a31ea636cc4d1862906ca3064462890b000627ac288820f016e25d2027c86913d6145448587e11c2500d6445813b006901164218120806b210c21e81b28063145426184d1025632f4485400b871e13bc0ca803112ea0d7c2db82750162002c0258f61006a399a01fc03f201a0e3c003804500970da41b790a912890116022888b0c16317436580af068a27aa022c38f05c900fe1c78975123200fc1c7891918b900fe36186c10d662fcc014856709862f1c4a285fd1f060bd44fe833f0be605ac6c886a6806b17cc4fe403180060cdc4458513011900ae77f89fc80431074023400f931e01ac4c9400d801a003c63385e3107a18947bd8fa0801b0f9c7a5800c80270e1444980dc801b003c6118c670bc631a4476800d07ce004c758860518423da430b804b0a5a14bc1c288971771004e0078c6918ce178c1f386030c2a185c7b4804b07ce003c63385e30c0618547b48d8f107a057421184c5193205440ad8c2318d214bc00683851e0a07ac80e8c7a8023458c7b98894801f16bc0088f87001e31a4001800d002602a443188d911a238e44884013804231a47c3800f11120f9c41e813d002642ac21284cf096e04ac00187e100563b4c214402b801e31a44fc40219dce00a2009c3e71ed2363c007800d18d20f9c2b284cf0bce12dc7c3827315da34d42dc842513f2000c07f888908521c2c3a5861f1451003e7c383e7107a129400780210aca004a010c3e7099e12dc41e812b002212947c387f50a7631a4001800d194e0e1419a883916522ed45d78bb709da1bec37186ff0db219a43448643197e40f45d88a7d009e056457d8ae9168a242c4ba913f01e63acc0fb40119f0e31a41f38011107a004c26790c720b6131c02a40118b5e31a41f38f6900220d741f3804a802331a44fc852f05ce003419a88a901d900361f38f4b107a04d4267813d0bc6179c2f585af010e3b440068f2508ce0044662859704e6088c7658c871e7e253c7e28007065a096a008c5af001a3c941f38f4b0022321c21140118b5e20f409a813d07ce003479284cf0bce021c2f185eb1da23ebc6d78fe10022253c0ae814f04863a8a008c09b0bce021c2d785eb0bc640747c78bdd048a0dfc0a482a51d460cac198815b1ff21554315400d907a04d41f384cf0bce021c09e85e30bd63b442d78f4b094e00347a684591c3d0036252883d026a0f9c26785e7010e04f42f185eb1da23ebc6d78f4b0042) (ReplayFast.packedGroup 6 0xe0068034800300ec026807d018e00f400080fb16cd00060638001009e044c0268ea101aa390401e803b1b86046414d805d0005013e026807d11a500f601d80011b86011c1af8bd706aa0c1c043403b8002370c026810901d60c7c059805f187100060268001021203ac059835f00e62b8402d8167013228d40b2803b012e06ac0da813302720abc154810d0b6a306a01dc35f018243dc05190d50bc2013a000c0c7011e033c08085b100fe03c42dc804d00fa0004028816502ce04ac04880dd04b600f4117803b020a162c3a28f1e81231d048a081b501fd023e063809100e2024402680cb01b60254088808e812b124c24380fc8123031c7278074811f02c4750407581f62bec5d88091176d000e028807701f63b54001404d8116013406380f1022604540818aa70bc21e4a02ec0d700b9013603a8047018a185430b82b301f201340068111014d01d6023800d018a185c70c804700ea023c10e8086811f031430b861502223faa03ec0c70096092c5798aec80b7076c0f2816680a3031c0238db7144d012e05e808a806b2e6c01a801b018e3d9c2e185cd178900d62e88b9a803b136c08e400b818e002c5e78af100ba040404f8fb115e201741908df70096016a005c035022a011c005801d00360034085401d8932441a005c035008e04540058077003a146c07a809505922f045e884e514422bfc0a98a27169201f42a18f67003500d654080351c022e840128051201e031201ac08f1741002e0788ba1001600d4047c257000100d65798035124901fe0478de48017146c30a85ad0b62163c03f80ab023a178c292800a820301746d640b982760402017c037005e008c05c40b580b202d206ec0b3020e0372052c0a51f6e39ba091c49300e310446668070812f025c8a54121812e228a018c09719d100ae04b802a804b025c0184007804a001a009c0970025047e888800680fb01f4003411d812e227a00cc097003101a6003809700d1046e04b8e9c8233025c14f4115812e3342089c097195904468af8006821f025c705410b812e442a084c0971239041e04b8594820b025c4894101812e3eea07fc097177503f688a800681f7025c44940f7812e224207ac09709fd03ce04b89fe81e3025c5a840ef9886001a076cbe7000d007e04b801e81d7025c7d540e19d5e001a06fc0971b61035e777800681ab025c65540d399ee001a067cc3b000d031e6108006818b182400340c38c06001a060c625000d02fe3008006817b17ec00340b78bf2001a05ac09710b102ce04b83848163025c109409f812e0bc204cc0970715024e04b82ea8117181c003407f8c0a001a039c0970b8101be198800680af025c175823916bd015604b807e801f025c007403b812e232c3974035844e090a00dc0070036001c61080072196001c04b80471876047401a8dc31d522bf401d8b9f195a33447d3853721a2024c5e5403b8b9a2f3483c8bc901222efa01ac0071842398401a8ea9000200ec12b8b9e8077001c04b8c211cc200d430385e505d60a546568c39196a224c5da4035800e006e7308c2116d609741298099173d005e19080970116006c01d80350142005a01ac03f0116006c01d8079006a133c09a805500ae3cca01ac03f067a01bc0068087006a027c2d88aed04e601cc00386171fd636242fc89a880e700fc267807300521082057cc0104e22f5204fc09700f204d401f833d19a2001c01f806f010e00342d88aed013e17946c490751821027e04b800715da212c2fc8b50806b001c01f806f010e003403c8d4902ba30843048617006901ce003803f099e0f7467b80c51786019201dc03f00de023200dc0810116011c01f84cf001a388c03c801b047202bc058815102b6025c11c801b001a027c17580ab15522bd453780e3007601cc32186ff09d613b426f853b128e37dc5b140b182ba02be04b809f01d502b604b82390036027c1758a4e8157025c11c801b013e0bac5b0405980b2011c00388ed1219021e0438ed8814b3e8c00340a39f72001a02cc047000e398402c40a19cc2001a02cc007012e23b446f8059000e23b44674059800e016405486250bfe146c2ab809d8136001c0ad8c3a81371fa40034059a206146c28f800900f205ac095805881333aac00040979846001a04ac411078e2f0c005409380ee24fc290894a8123138403b408f81e241e2046c123008d01be042806e811700fc6b840898be61a9c28d85250011001e0238db7000d021e26289631ba243fa040cdb7008d01c626284ce80bb036462d405b80ae16bc02e805b0bce166a02acd6500b5010e58a821b201d007603b85251fd1005e13a85b1019e0d7c03885e90612168400b83570086007406380971ffa01546004043860e17ac08490ce802f09d403885e90f2644142d885a11f5633e400b801d195a450200ec5b1003a010a038c2750b620d7c04a883316aa03247d382d71fd645042cf801d88620072037c08900b501ae01c827b1c1e1684016c49100dd00a6014806b0bf2310c0388005010235c4014806b0bf2009c2f38eaf007e258c30a840d022604642c18589059a122c16a8d20800b020403580290bf2310c013802d001a104c67b8f670c2a00142f3803f12c6160c2c4811302320b342458d20800b00b4014806b0102104c2fc8c43001a3d9c1ee84d10bf2009c7308efb0ad2))) (q (q (ReplayFast.packedGroup 5 0x6c0118047001a028430b800f0c2a045c0898d8b1de205842668d888037011c0068617018218547a584d70846042c789811680330fb41ee83ef001613442638005005600e457683ef0016134426383dd07da001401580390bce01e4006802d0b62387a000c15d000100560af8000801f02fc000400b82b60002003c0b70186001430b8615021e023405080b7018600140018001000e056c26b84d1143201a4006911c800f02dc0618617000a185408780a1000e000c47b8082800f00040ad8005016e030c30b8615021e05540fe8205016e159c7da40058002011c6db800b000e026c077815d014a178c00284ce8017011c6db8239001a002c049812111862d8427680270dfe021c3218023001e004453780151b4619bc5548b5d01c631e200ac001008e36dc11c800b1186024c090800f002201bc02b85cb16ca254c4ca4011800210547fd400f8002011c00581211b6e230c049823916c213b43718689001a003c21080571626057c0ae815715522cfc5728af5033e4522007c001229a00a420f400b802a0204007800b012622dc00d80010a7601bc00e85ef002204ac03c850f0176197462286c3113a214c00c8b8701e50076000823900de02d402c8855109e0b7c42d885710a62934240400f801600540238db7116e003c095801d00220164430401d808e36dc00dc60b01590046000853b00de21e4008400f802a002c023800f019a134426385e70bc6135c1f783dd00f2030c30a806a801f000426884c70bd6178c03c806f1ffa030c30b80de80173d2c09d800b001e0d8400f8c5701d20f82007c0150276247c30b811e8017000429d800b1ae200fc190813b1e9601bc6e1800f01ee02cc7fa81fd02c230345a5400f800202146b8803f098a179c037817b001e00bc0438046801f042404c838d05ae376a005c0010b5235c401f850f0c1a17ac25b813b1e9614ec03780930642002c170800f0036147c072401b8c1a295c0738ddf02d60da48088104801f143c306851d175a295c07380471e9e05ac00683ef03da15140368baa801714ec6b8803f0642024c007851d05be011c6db823901e62d8a001c6170c2a0b3402182c70e4600c2000c0cf0016031c00d80c50116185c2f280bd006a000c1fe84db0002122402a868f22a2079c03a4001803a031c00080251745000e023801d0006031c00d848700e100d60638076803b0004049401b818e011c067801b009636dc01a801d000208e4049805102362d6c44a85ff01e500d60388495092604245e180011aae002c00080510472010444a80f311860dbc29f8bb8803b000411c800b012614fc4618b69003a2d6a000c04b0001) (ReplayFast.packedGroup 4 0x24076400d800e02740834007800e000c0698076800f001c004c0030186178c01484ce800f000c0048007001a154c0918015008e0064010400d801202cc4cf800d001f0064023400d800e133c26b803f01720c840388248801303b405480ed00a602cc0ff800f00120034008816d02de05c4009852501122f6c5a78bd90e8a1a94030806700921ce45a64013808e36dc50e401196622ccc408852509ba137c35a8c4912810036076800302d6003409580e109a10026076800900f205ac095800c801f0c8428d80170be61a9c3a286a500f6019a006cb4b0089000e00280470006006400584d68007011c30a8617021e021c01b80231b6e0284001800f001a0304008801b00e6044c6f980af1b1614dc21080f50596161c009401b808e185430b810f010e008c007800d022e40ec70680a68023011c30a8617021e021c01b8023001a028406580db02120454057811712aa379c053400f808e003405086170c2a003c0918bc300e2019406880cb01b6042408a8487080e3d8c0028087002200cc08b80af0036354c03180191bcd003e30b8615001e043c002400f800a011c2058409000e00346db80a1001e021c00885690006008c2c2801d003e032406c80a71b162be200fc047010e008c0068617001e185470682731b123484016803e803b)) (q (ReplayFast.packedGroup 1 0x1fb2000c0a10002002c00784d6800300240038047001a14ec19080790006034c09180010841003600180d3000e02cc07d80091695001e0038107001a) (ReplayFast.packedGroup 0 0x280010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23039 : (runProg 6 (evenMask 217) (s23039,get4 s23039 0) p23039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h56 h64 h76 h84 h90 h106 h107 h108 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4527,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z790 76),(R (R (R Z5809 u51 51) u60 60) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,(R (R Z1788 u36 36) u51 51),Z3104⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5029,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z6844 u28 28) u108 108),Z1077,Z1077⟩,(R u7 Z1996 7),Z3456⟩,⟨⟨(R u71 Z365 71),(R (R Z5397 u50 50) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),(R Z7254 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2336,Z3732⟩,⟨⟨Z632,(R (R Z5589 u36 36) u107 107),Z632,Z632⟩,⟨Z1590,(R (R Z7593 u28 28) u108 108),Z1590,Z1590⟩,Z2658,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4627 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z5846 u51 51) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1869 u108 108) u116 116),(R Z3233 u64 64)⟩,⟨⟨Z292,Z5239,Z292,Z292⟩,⟨Z1116,Z6926,Z1116,Z1116⟩,Z2058,Z3534⟩,⟨⟨(R u65 Z424 65),(R Z5437 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z7337,Z1388,Z1388⟩,Z2407,Z3823⟩,⟨⟨Z665,(R (R Z5638 u50 50) u51 51),Z665,Z665⟩,⟨Z1642,(R (R Z7693 u28 28) u108 108),Z1642,Z1642⟩,(R (R u117 Z2770 117) u125 125),(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4687 u50 50) u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z943 u51 51),Z6213,(R Z943 u51 51),(R Z943 u51 51)⟩,Z1928,Z3353⟩,⟨⟨(R u7 Z317 7),(R Z5290 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z6995 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2102 57),Z3614⟩,⟨⟨Z493,(R Z5493 u127 127),Z493,Z493⟩,⟨(R Z1471 u30 30),(R Z7413 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2461,Z3880⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5679 u36 36) u107 107) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1694 65),(R (R Z7750 u28 28) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2864 117),Z4427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4946 u50 50) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 (R u20 Z989 20) 52),Z6661,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,Z1963,Z3413⟩,⟨⟨Z334,(R (R (R Z5354 u36 36) u90 90) u107 107),Z334,Z334⟩,⟨(R u56 Z1197 56),(R Z7058 u28 28),(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2198,Z3651⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5530 u36 36) u60 60),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u126 Z1536 126),(R Z7518 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 (R u117 Z2538 117) 121),Z4091⟩,⟨⟨(R u71 Z745 71),(R Z5727 u51 51),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1743 106),Z7824,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u121 Z2955 121),(R (R Z4480 u36 36) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4551 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z797 76),(R Z5818 u51 51),(R u76 Z797 76),(R u76 Z797 76)⟩,Z1794,(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5040 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z6875,Z1088,Z1088⟩,(R u71 Z2012 71),Z3471⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5403 u50 50) u51 51) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),Z7273,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2345 u110 110) u125 125),Z3738⟩,⟨⟨Z644,(R (R Z5597 u36 36) u127 127),Z644,Z644⟩,⟨(R Z1603 u127 127),Z7615,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2663 u116 116),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4644 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5862 u50 50) u60 60) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1894 u53 53),(R u126 Z3306 126)⟩,⟨⟨Z296,(R Z5245 u60 60),Z296,Z296⟩,⟨Z1123,Z6948,Z1123,Z1123⟩,Z2074,Z3568⟩,⟨⟨(R u65 Z431 65),(R Z5446 u36 36),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z7353 u28 28),Z1392,Z1392⟩,Z2423,Z3837⟩,⟨⟨(R Z677 u30 30),(R (R Z5646 u51 51) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1654,Z7715,Z1654,Z1654⟩,(R u62 (R u56 Z2787 56) 62),(R Z4362 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4706 u51 51) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z6329,(R Z966 u84 84),(R Z966 u84 84)⟩,Z1939,Z3373⟩,⟨⟨(R u71 Z321 71),(R (R Z5305 u51 51) u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z7002,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2126 121),Z3618⟩,⟨⟨(R u76 Z525 76),(R (R Z5501 u51 51) u60 60),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1479,(R (R Z7449 u28 28) u108 108),Z1479,Z1479⟩,(R Z2478 u64 64),Z3884⟩,⟨⟨(R u7 Z714 7),(R (R Z5686 u36 36) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R (R Z7759 u28 28) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u56 Z2882 56),Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4977 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1047 u53 53),Z6761,(R Z1047 u53 53),(R Z1047 u53 53)⟩,(R Z1972 u110 110),Z3422⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5358 u36 36) u51 51) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),Z7173,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R (R Z2264 u12 12) u36 36) u42 42),Z3671⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z5558 u107 107) u127 127),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1553,(R Z7524 u28 28),Z1553,Z1553⟩,(R u121 Z2547 121),(R Z4114 u60 60)⟩,⟨⟨(R u71 Z751 71),(R (R Z5738 u50 50) u51 51),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1750,(R u121 Z2962 121),(R (R Z4494 u36 36) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4602 u51 51) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z803 76),(R (R Z5826 u50 50) u60 60),(R u76 Z803 76),(R u76 Z803 76)⟩,(R Z1817 u107 107),(R u62 Z3191 62)⟩,⟨⟨Z268,Z5208,Z268,Z268⟩,⟨(R Z1101 u30 30),Z6908,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u71 Z2019 71),Z3517⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5417 u60 60) u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z7295,Z1341,Z1341⟩,(R u62 Z2356 62),Z3752⟩,⟨⟨Z650,(R (R Z5620 u51 51) u107 107),Z650,Z650⟩,⟨Z1614,(R Z7647 u28 28),Z1614,Z1614⟩,(R u117 Z2755 117),(R (R Z4291 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4651 u50 50),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z875 20),Z6059,(R u20 Z875 20),(R u20 Z875 20)⟩,(R u117 Z1903 117),Z3323⟩,⟨⟨(R u7 Z303 7),(R (R Z5256 u36 36) u60 60),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1127,Z6973,Z1127,Z1127⟩,(R Z2080 u120 120),Z3589⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z5476 u51 51) u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u76 Z1430 76),(R Z7366 u108 108),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2449 u107 107),Z3868⟩,⟨⟨Z684,(R (R Z5658 u36 36) u51 51),Z684,Z684⟩,⟨Z1658,(R Z7734 u28 28),Z1658,Z1658⟩,(R u126 (R u117 Z2807 117) 126),Z4371⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4929,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z973 20),(R Z6409 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,Z1949,Z3384⟩,⟨⟨(R u71 Z326 71),(R (R Z5325 u60 60) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z7016,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z3633⟩,⟨⟨(R u76 Z575 76),Z5513,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1490,Z7471,Z1490,Z1490⟩,Z2500,Z4055⟩,⟨⟨(R u7 Z722 7),(R (R Z5692 u36 36) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z7765 u28 28) u108 108),Z1712,Z1712⟩,(R u56 (R u52 Z2897 52) 56),(R Z4462 u60 60)⟩⟩,⟨⟨⟨Z141,(R (R Z4996 u36 36) u50 50),Z141,Z141⟩,⟨Z1054,(R Z6796 u28 28),Z1054,Z1054⟩,Z1977,Z3430⟩,⟨⟨(R u7 Z342 7),(R (R Z5383 u90 90) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7193,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2310,Z3690⟩,⟨⟨Z618,(R Z5570 u60 60),Z618,Z618⟩,⟨Z1566,(R Z7568 u28 28),Z1566,Z1566⟩,Z2605,(R Z4119 u127 127)⟩,⟨⟨Z773,(R (R Z5791 u51 51) u107 107),Z773,Z773⟩,Z1754,Z3018,(R (R Z4508 u36 36) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4618 u107 107) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),(R (R Z5837 u60 60) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,Z1857,(R u126 Z3208 126)⟩,⟨⟨Z287,Z5222,Z287,Z287⟩,⟨Z1108,Z6916,Z1108,Z1108⟩,Z2030,Z3528⟩,⟨⟨(R u65 Z415 65),(R Z5426 u51 51),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),Z7320,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 Z2368 62),Z3758⟩,⟨⟨Z654,(R Z5626 u50 50),Z654,Z654⟩,⟨Z1634,(R Z7688 u28 28),Z1634,Z1634⟩,(R u117 Z2764 117),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4670 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z6081,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u117 Z1914 117),Z3335⟩,⟨⟨(R u7 Z308 7),(R (R Z5280 u51 51) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),Z6981,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2095 57),Z3595⟩,⟨⟨(R u76 Z477 76),(R Z5482 u50 50),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1459,Z7383,Z1459,Z1459⟩,(R (R Z2453 u107 107) u127 127),Z3876⟩,⟨⟨(R Z700 u110 110),(R (R Z5673 u36 36) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1672 1),(R Z7738 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2825,Z4391⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4939 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z6581,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,Z1954,Z3390⟩,⟨⟨(R u71 Z330 71),(R (R Z5338 u60 60) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z7024,Z1182,Z1182⟩,Z2191,Z3642⟩,⟨⟨(R u76 Z583 76),(R Z5519 u60 60),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1498 u125 125),(R Z7502 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2504 u110 110),Z4071⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5700 u36 36) u51 51) u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1736 u36 36) u42 42) u50 50),Z7788,(R (R (R Z1736 u36 36) u42 42) u50 50),(R (R (R Z1736 u36 36) u42 42) u50 50)⟩,(R u57 Z2941 57),(R Z4471 u36 36)⟩⟩,⟨⟨⟨Z194,(R Z5006 u50 50),Z194,Z194⟩,⟨(R u117 Z1064 117),(R Z6829 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u7 Z1987 7),Z3451⟩,⟨⟨(R u71 Z361 71),(R (R Z5391 u50 50) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z7224,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2320,Z3718⟩,⟨⟨Z626,(R (R Z5579 u51 51) u60 60),Z626,Z626⟩,⟨Z1580,(R Z7589 u28 28),Z1580,Z1580⟩,(R (R Z2612 u116 116) u122 122),(R Z4219 u107 107)⟩,⟨⟨Z782,(R (R Z5800 u60 60) u107 107),Z782,Z782⟩,(R u106 Z1758 106),(R u121 Z3046 121),(R (R Z4512 u36 36) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4531 u50 50),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z794,(R (R (R Z5810 u51 51) u107 107) u127 127),Z794,Z794⟩,(R (R Z1790 u36 36) u51 51),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5030 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z6853,Z1079,Z1079⟩,(R u7 Z1997 7),Z3458⟩,⟨⟨(R u71 Z366 71),(R (R Z5398 u51 51) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),Z7258,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2339,Z3733⟩,⟨⟨Z635,(R (R Z5592 u36 36) u50 50),Z635,Z635⟩,⟨Z1591,(R Z7594 u28 28),Z1591,Z1591⟩,(R Z2660 u116 116),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4641 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z5852 u60 60) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1870 u108 108) u116 116),(R Z3234 u64 64)⟩,⟨⟨Z293,Z5240,Z293,Z293⟩,⟨Z1118,Z6929,Z1118,Z1118⟩,Z2061,Z3563⟩,⟨⟨(R u65 Z427 65),(R Z5438 u51 51),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z7338,Z1389,Z1389⟩,Z2409,Z3829⟩,⟨⟨(R Z673 u30 30),(R (R Z5641 u50 50) u60 60),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1646,(R Z7694 u28 28),Z1646,Z1646⟩,(R (R u117 Z2771 117) u125 125),Z4337⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4688 u50 50) u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,Z6247,Z954,Z954⟩,Z1931,Z3355⟩,⟨⟨(R u71 Z318 71),(R Z5292 u50 50),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z6996 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 (R u106 Z2115 106) 121),Z3615⟩,⟨⟨(R Z514 u12 12),(R (R Z5494 u50 50) u51 51),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1472 u30 30),(R Z7424 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2463,Z3881⟩,⟨⟨(R u7 Z707 7),(R Z5680 u36 36),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z7751 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2876 u120 120) u127 127),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4950 u60 60) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z6677,Z1023,Z1023⟩,Z1966,Z3415⟩,⟨⟨(R u7 Z335 7),(R (R Z5355 u36 36) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z7072 u28 28),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,Z2204,Z3661⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5531 u36 36) u127 127),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u126 Z1541 126),Z7519,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2541 121),Z4092⟩,⟨⟨(R u71 Z746 71),(R Z5730 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,(R Z7843 u108 108),Z1744,Z1744⟩,(R u121 Z2956 121),(R Z4488 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4590 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z799,(R Z5821 u60 60),Z799,Z799⟩,Z1797,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z247,(R (R Z5045 u50 50) u60 60),Z247,Z247⟩,⟨(R Z1097 u30 30),(R Z6878 u108 108),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u71 Z2013 71),Z3472⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5406 u50 50) u60 60) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7275,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2346 u110 110) u125 125),Z3739⟩,⟨⟨Z646,(R Z5602 u50 50),Z646,Z646⟩,⟨(R Z1604 u127 127),(R Z7627 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2664 u116 116),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4646 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5868 u51 51) u60 60) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1897 u53 53),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z297,(R Z5246 u127 127),Z297,Z297⟩,⟨Z1124,(R Z6961 u28 28),Z1124,Z1124⟩,(R Z2077 u120 120),Z3570⟩,⟨⟨Z440,(R (R Z5448 u36 36) u50 50),Z440,Z440⟩,⟨Z1393,(R Z7356 u28 28),Z1393,Z1393⟩,Z2425,Z3854⟩,⟨⟨Z679,(R (R Z5652 u60 60) u127 127),Z679,Z679⟩,⟨Z1655,Z7724,Z1655,Z1655⟩,(R u62 Z2792 62),(R Z4363 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4730 u60 60) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),Z6337,(R Z967 u84 84),(R Z967 u84 84)⟩,Z1940,Z3375⟩,⟨⟨(R u71 Z322 71),(R Z5313 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z7003,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2128 121),Z3619⟩,⟨⟨(R Z545 u107 107),(R (R Z5502 u51 51) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1481,Z7456,Z1481,Z1481⟩,Z2488,Z3885⟩,⟨⟨(R u7 Z716 7),(R (R Z5687 u36 36) u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z7760 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u56 (R u52 Z2884 52) 56),Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4983,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u53 53),Z6776,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R Z1974 u110 110),Z3424⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5361 u36 36) u60 60) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7176,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R (R (R Z2266 u12 12) u36 36) u42 42) u60 60),Z3675⟩,⟨⟨Z599,(R Z5560 u50 50),Z599,Z599⟩,⟨Z1554,(R Z7526 u28 28),Z1554,Z1554⟩,(R u121 Z2548 121),(R Z4115 u60 60)⟩,⟨⟨Z754,(R (R Z5741 u50 50) u60 60),Z754,Z754⟩,Z1751,(R u121 Z2963 121),(R (R Z4495 u36 36) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4604 u51 51) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,(R (R Z5827 u50 50) u127 127),Z808,Z808⟩,Z1845,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z269,Z5209,Z269,Z269⟩,⟨(R Z1102 u30 30),Z6911,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u71 Z2021 71),Z3519⟩,⟨⟨(R u1 Z398 1),(R Z5422 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z7297 u28 28),Z1355,Z1355⟩,(R u62 Z2358 62),Z3753⟩,⟨⟨Z651,(R (R Z5623 u60 60) u107 107),Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7649 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u117 Z2757 117),(R (R Z4306 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4654 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z6067,Z897,Z897⟩,(R u117 Z1905 117),Z3324⟩,⟨⟨(R u7 Z305 7),(R (R Z5257 u36 36) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1128,Z6975,Z1128,Z1128⟩,(R Z2081 u120 120),Z3591⟩,⟨⟨(R u76 Z467 76),(R (R Z5479 u60 60) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1439 76),Z7367,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2450 u107 107) u127 127),Z3873⟩,⟨⟨Z686,(R (R Z5661 u36 36) u60 60),Z686,Z686⟩,⟨Z1659,(R Z7735 u28 28),Z1659,Z1659⟩,(R u126 Z2815 126),Z4379⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4931 u50 50),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z6411 u28 28),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,Z1950,Z3385⟩,⟨⟨(R u71 Z327 71),(R Z5327 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z7017,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R u106 Z2186 106) u108 108) u122 122),Z3635⟩,⟨⟨(R u76 Z577 76),Z5514,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1495 u125 125),(R Z7483 u108 108),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2501 u108 108) u110 110),(R Z4059 u90 90)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5693 u36 36) u50 50) u51 51),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1733 u36 36) u42 42) u50 50),(R Z7778 u108 108),(R (R (R Z1733 u36 36) u42 42) u50 50),(R (R (R Z1733 u36 36) u42 42) u50 50)⟩,(R (R u56 Z2902 56) u64 64),(R Z4463 u60 60)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5000 u36 36) u60 60),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u117 Z1056 117),Z6807,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u7 Z1981 7),Z3441⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5385 u51 51) u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7199,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2316,Z3691⟩,⟨⟨Z620,(R Z5571 u127 127),Z620,Z620⟩,⟨Z1569,(R Z7578 u28 28),Z1569,Z1569⟩,(R (R Z2607 u116 116) u122 122),Z4195⟩,⟨⟨Z774,(R (R Z5794 u60 60) u107 107),Z774,Z774⟩,(R u106 Z1755 106),(R u57 Z3030 57),(R (R Z4509 u36 36) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4619 u107 107) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z5841 u50 50) u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1865 u108 108) u116 116),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z289,Z5227,Z289,Z289⟩,⟨Z1113,Z6920,Z1113,Z1113⟩,(R u56 Z2044 56),Z3530⟩,⟨⟨(R u65 Z418 65),(R Z5429 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,(R Z7322 u28 28),Z1368,Z1368⟩,Z2401,Z3759⟩,⟨⟨Z656,(R Z5627 u51 51),Z656,Z656⟩,⟨Z1635,(R Z7690 u28 28),Z1635,Z1635⟩,(R (R u117 Z2766 117) u125 125),Z4315⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4671 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z913 u84 84),Z6089,(R Z913 u84 84),(R Z913 u84 84)⟩,Z1919,Z3341⟩,⟨⟨(R u7 Z309 7),Z5285,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z6982 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2097 57),Z3596⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5483 u51 51),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1461,Z7389,Z1461,Z1461⟩,Z2454,Z3877⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5674 u36 36) u50 50) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1675 1),(R Z7742 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u56 Z2833 56),(R Z4399 u50 50)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4941 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z982 20),Z6633,(R u20 Z982 20),(R u20 Z982 20)⟩,Z1957,Z3395⟩,⟨⟨(R u71 Z331 71),(R (R Z5340 u36 36) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1191 56),Z7026,(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2194,Z3644⟩,⟨⟨(R u76 Z584 76),(R (R Z5523 u36 36) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1499 u125 125),(R Z7512 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2506 u108 108) u110 110),Z4079⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5701 u36 36) u51 51) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1738 u36 36) u42 42) u50 50),(R Z7791 u108 108),(R (R (R Z1738 u36 36) u42 42) u50 50),(R (R (R Z1738 u36 36) u42 42) u50 50)⟩,(R u57 Z2944 57),(R (R Z4477 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5010 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),Z6830,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u7 Z1990 7),Z3452⟩,⟨⟨(R u71 Z362 71),(R (R Z5392 u51 51) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z7248 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2321,Z3725⟩,⟨⟨Z628,(R (R Z5580 u51 51) u127 127),Z628,Z628⟩,⟨Z1581,(R Z7590 u28 28),Z1581,Z1581⟩,Z2651,Z4223⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5802 u50 50) u51 51) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1761,(R u121 Z3048 121),(R Z4518 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4546 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),(R (R (R Z5816 u60 60) u107 107) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,(R Z1791 u51 51),(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5034 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z6864,Z1082,Z1082⟩,(R u71 Z2007 71),Z3469⟩,⟨⟨(R u71 Z367 71),(R (R Z5401 u60 60) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z7261 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2342 u110 110) u125 125),Z3735⟩,⟨⟨Z638,(R (R Z5593 u36 36) u51 51),Z638,Z638⟩,⟨(R Z1601 u127 127),(R Z7596 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R Z2661 u116 116),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4642 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5855 u50 50) u51 51) u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1871,(R u126 Z3302 126)⟩,⟨⟨Z294,(R Z5241 u50 50),Z294,Z294⟩,⟨Z1119,Z6931,Z1119,Z1119⟩,Z2067,Z3564⟩,⟨⟨(R u65 Z428 65),(R Z5441 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,Z7340,Z1390,Z1390⟩,Z2413,Z3830⟩,⟨⟨(R Z675 u30 30),(R (R Z5642 u50 50) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1652,Z7699,Z1652,Z1652⟩,Z2772,Z4339⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4691 u50 50) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z6271,Z958,Z958⟩,Z1936,Z3359⟩,⟨⟨(R u71 Z319 71),(R (R Z5301 u50 50) u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z6998 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 (R u106 Z2117 106) 121),Z3616⟩,⟨⟨(R Z515 u12 12),(R (R Z5497 u50 50) u60 60),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1475,(R Z7444 u28 28),Z1475,Z1475⟩,Z2472,Z3882⟩,⟨⟨(R u7 Z710 7),(R (R Z5681 u36 36) u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z7753 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 (R u52 Z2879 52) 56),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4958,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z6685,Z1044,Z1044⟩,Z1969,Z3417⟩,⟨⟨(R u7 Z336 7),(R (R Z5356 u36 36) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,Z7084,Z1210,Z1210⟩,Z2207,Z3663⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5534,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u126 Z1542 126),Z7521,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2542 121),Z4095⟩,⟨⟨(R u71 Z748 71),(R Z5732 u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u106 Z1746 106),(R u121 Z2957 121),(R (R Z4490 u36 36) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4591 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z800,(R Z5822 u127 127),Z800,Z800⟩,(R Z1813 u107 107),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z265,(R (R Z5049 u51 51) u60 60),Z265,Z265⟩,⟨(R Z1098 u30 30),(R Z6891 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u71 Z2016 71),Z3475⟩,⟨⟨Z387,(R (R (R Z5407 u50 50) u90 90) u127 127),Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),Z7278,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R Z2347 u125 125),Z3741⟩,⟨⟨Z647,(R Z5617 u107 107),Z647,Z647⟩,⟨(R Z1605 u127 127),Z7637,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u117 Z2746 117),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4647 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,Z6017,Z859,Z859⟩,(R u117 Z1900 117),Z3317⟩,⟨⟨Z298,(R (R Z5249 u36 36) u107 107),Z298,Z298⟩,⟨Z1125,Z6965,Z1125,Z1125⟩,Z2078,Z3572⟩,⟨⟨Z446,(R (R Z5449 u36 36) u51 51),Z446,Z446⟩,⟨(R u76 Z1426 76),(R Z7359 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2431,Z3861⟩,⟨⟨Z680,(R (R Z5654 u36 36) u107 107),Z680,Z680⟩,⟨Z1656,(R Z7727 u108 108),Z1656,Z1656⟩,(R u126 (R u117 Z2803 117) 126),(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4731 u60 60) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),Z6357,(R Z968 u84 84),(R Z968 u84 84)⟩,Z1945,Z3380⟩,⟨⟨(R u71 Z324 71),(R Z5314 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z7006,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u106 Z2171 106),Z3620⟩,⟨⟨(R u76 Z573 76),(R (R Z5508 u60 60) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1485,(R Z7457 u108 108),Z1485,Z1485⟩,Z2489,Z3886⟩,⟨⟨(R u7 Z719 7),(R (R Z5688 u36 36) u51 51),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z7762 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u56 (R u52 Z2885 52) 56),Z4443⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4993 u36 36) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z6793,Z1051,Z1051⟩,(R Z1975 u110 110),Z3425⟩,⟨⟨(R u7 Z340 7),(R Z5366 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7179,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R (R (R Z2268 u12 12) u36 36) u42 42) u60 60),Z3677⟩,⟨⟨Z609,(R Z5564 u60 60),Z609,Z609⟩,⟨Z1557,(R Z7528 u28 28),Z1557,Z1557⟩,(R u121 (R u117 Z2550 117) 121),(R Z4116 u60 60)⟩,⟨⟨Z758,(R (R Z5745 u51 51) u60 60),Z758,Z758⟩,(R u106 Z1752 106),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4506 u36 36) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4614 u60 60) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R (R Z5830 u51 51) u60 60),Z811,Z811⟩,Z1848,(R u126 Z3201 126)⟩,⟨⟨Z270,(R Z5216 u50 50),Z270,Z270⟩,⟨Z1103,Z6912,Z1103,Z1103⟩,(R u71 Z2022 71),Z3524⟩,⟨⟨(R u1 Z401 1),Z5424,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,Z7298,Z1358,Z1358⟩,(R u62 Z2362 62),Z3756⟩,⟨⟨Z652,(R (R Z5624 u107 107) u127 127),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7654,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u117 Z2758 117),(R (R Z4307 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4666 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z6075,Z909,Z909⟩,(R u117 Z1909 117),Z3328⟩,⟨⟨(R u7 Z306 7),Z5260,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,Z6976,Z1129,Z1129⟩,(R Z2082 u120 120),Z3593⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z5480 u107 107) u127 127),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7378,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2451 u127 127),Z3874⟩,⟨⟨Z689,(R (R Z5662 u36 36) u127 127),Z689,Z689⟩,⟨(R u1 Z1663 1),(R Z7736 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2816 126),(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4937 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z976 20),Z6471,(R u20 Z976 20),(R u20 Z976 20)⟩,Z1951,Z3386⟩,⟨⟨(R u71 Z328 71),(R (R Z5328 u36 36) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z7019,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3637⟩,⟨⟨(R u76 Z578 76),(R Z5515 u50 50),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1496 u125 125),Z7490,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R Z2502 u108 108) u110 110),Z4063⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5696 u36 36) u50 50) u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1734 u36 36) u42 42),Z7779,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u57 Z2936 57),(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5001 u36 36) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u117 Z1058 117),(R Z6808 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u7 Z1984 7),Z3443⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,Z7204,Z1235,Z1235⟩,Z2318,Z3692⟩,⟨⟨Z621,(R (R Z5575 u50 50) u60 60),Z621,Z621⟩,⟨Z1571,Z7579,Z1571,Z1571⟩,(R (R Z2608 u116 116) u122 122),Z4199⟩,⟨⟨(R Z779 u12 12),(R (R Z5796 u50 50) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u106 Z1756 106),(R u57 Z3031 57),(R (R Z4510 u36 36) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4623,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R Z5842 u50 50) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1866 u108 108),Z3231⟩,⟨⟨Z290,(R Z5234 u127 127),Z290,Z290⟩,⟨Z1114,(R Z6922 u28 28),Z1114,Z1114⟩,(R Z2052 u36 36),Z3531⟩,⟨⟨(R u65 Z421 65),(R Z5434 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,(R Z7333 u28 28),Z1373,Z1373⟩,Z2402,Z3762⟩,⟨⟨Z657,(R Z5630 u60 60),Z657,Z657⟩,⟨Z1640,(R Z7691 u28 28),Z1640,Z1640⟩,(R (R u117 Z2767 117) u125 125),Z4319⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4675 u50 50) u51 51),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z6099,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z1924,Z3351⟩,⟨⟨(R u7 Z314 7),(R Z5286 u50 50),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R Z6992 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2099 57),Z3606⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z5486 u60 60),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1469 u30 30),Z7391,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2456,Z3878⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5675 u36 36) u51 51) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1689 65),(R Z7743 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 Z2834 56),(R Z4415 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4944 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z6641,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,Z1960,Z3405⟩,⟨⟨(R u71 Z332 71),(R Z5344 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1193 20),Z7028,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2195,Z3645⟩,⟨⟨(R u76 Z586 76),(R Z5525 u36 36),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1530 126),Z7514,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2507,(R Z4086 u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5707 u36 36) u60 60) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 Z1740 106),Z7798,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u57 Z2947 57),(R (R Z4478 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5021 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z6839 u28 28),Z1070,Z1070⟩,(R u7 Z1992 7),Z3454⟩,⟨⟨(R u71 Z363 71),(R (R Z5395 u60 60) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1253 57),(R Z7252 u28 28),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2332,Z3727⟩,⟨⟨Z629,(R (R Z5586 u60 60) u127 127),Z629,Z629⟩,⟨Z1582,(R Z7591 u28 28),Z1582,Z1582⟩,Z2652,Z4227⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1765,(R u121 Z3059 121),(R Z4519 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4547 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z796 76),(R Z5817 u50 50),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1792,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5036 u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1083,Z6866,Z1083,Z1083⟩,(R u71 Z2010 71),Z3470⟩,⟨⟨(R u71 Z368 71),(R (R Z5402 u90 90) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),Z7262,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2344 u110 110) u125 125),Z3737⟩,⟨⟨Z641,(R (R Z5596 u36 36) u60 60),Z641,Z641⟩,⟨(R Z1602 u127 127),Z7602,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R Z2662 u116 116),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4643 u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5856 u50 50) u51 51) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1893,(R u126 Z3303 126)⟩,⟨⟨Z295,(R Z5242 u51 51),Z295,Z295⟩,⟨Z1121,(R Z6936 u28 28),Z1121,Z1121⟩,Z2069,Z3566⟩,⟨⟨(R u65 Z430 65),(R (R Z5445 u36 36) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,Z7348,Z1391,Z1391⟩,Z2415,Z3833⟩,⟨⟨(R Z676 u30 30),(R (R Z5645 u51 51) u60 60),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1653,Z7702,Z1653,Z1653⟩,(R u62 (R u56 Z2786 56) 62),Z4343⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4704 u51 51) u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z6273,(R Z964 u84 84),(R Z964 u84 84)⟩,Z1937,Z3372⟩,⟨⟨(R u71 Z320 71),(R (R Z5302 u50 50) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z7000 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 (R u106 Z2119 106) 121),Z3617⟩,⟨⟨(R u76 Z522 76),(R (R Z5498 u50 50) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1476,(R Z7447 u28 28),Z1476,Z1476⟩,(R Z2475 u64 64),Z3883⟩,⟨⟨(R u7 Z713 7),(R (R Z5685 u36 36) u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z7754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u56 Z2881 56),Z4437⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4971,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u53 53),Z6705,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R Z1971 u110 110),Z3420⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5357 u36 36) u50 50) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R Z7097 u28 28),Z1222,Z1222⟩,Z2215,Z3670⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5554 u51 51) u107 107),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u126 Z1546 126),(R Z7522 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4099 u50 50)⟩,⟨⟨(R u71 Z749 71),(R Z5736 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u106 Z1749 106),(R u121 Z2961 121),(R (R Z4492 u36 36) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4595 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z801 76),(R (R Z5823 u50 50) u51 51),(R u76 Z801 76),(R u76 Z801 76)⟩,(R Z1816 u107 107),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z267,(R Z5200 u90 90),Z267,Z267⟩,⟨(R Z1100 u30 30),Z6905,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u71 Z2018 71),Z3503⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5410 u51 51) u60 60) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z7284,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u62 Z2351 62),Z3750⟩,⟨⟨Z649,(R (R Z5619 u50 50) u107 107),Z649,Z649⟩,⟨Z1606,(R Z7646 u28 28),Z1606,Z1606⟩,(R u117 Z2748 117),(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4650 u50 50),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,Z6039,Z864,Z864⟩,Z1902,Z3319⟩,⟨⟨(R u7 Z302 7),(R (R Z5252 u36 36) u50 50),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1126,(R Z6972 u28 28),Z1126,Z1126⟩,(R Z2079 u120 120),Z3575⟩,⟨⟨(R Z461 u12 12),(R (R Z5452 u36 36) u60 60),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1427,Z7365,Z1427,Z1427⟩,(R (R Z2448 u107 107) u127 127),Z3866⟩,⟨⟨Z683,(R (R Z5657 u36 36) u50 50),Z683,Z683⟩,⟨Z1657,(R Z7733 u28 28),Z1657,Z1657⟩,(R u126 (R u117 Z2806 117) 126),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4921 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z971 20),Z6359,(R u20 Z971 20),(R u20 Z971 20)⟩,Z1948,Z3382⟩,⟨⟨(R u71 Z325 71),(R (R Z5321 u50 50) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z7013,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z3632⟩,⟨⟨(R u76 Z574 76),(R Z5512 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1487,Z7458,Z1487,Z1487⟩,Z2490,Z3898⟩,⟨⟨(R u7 Z720 7),(R (R Z5691 u36 36) u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R (R Z7763 u28 28) u108 108),Z1706,Z1706⟩,(R u56 Z2888 56),(R Z4447 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4995 u36 36),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1053 117),Z6795,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z1976 u110 110),Z3427⟩,⟨⟨(R u7 Z341 7),(R (R Z5382 u90 90) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1232 u120 120),Z7183,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2295,Z3689⟩,⟨⟨Z615,(R Z5566 u50 50),Z615,Z615⟩,⟨Z1560,(R Z7530 u28 28),Z1560,Z1560⟩,(R u121 (R u117 Z2551 117) 121),(R Z4118 u127 127)⟩,⟨⟨Z762,(R (R Z5790 u50 50) u107 107),Z762,Z762⟩,(R u106 Z1753 106),(R u62 (R u57 Z2972 57) 62),(R (R Z4507 u36 36) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4615 u60 60) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z5831 u51 51) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1851,(R u126 Z3203 126)⟩,⟨⟨Z285,(R Z5221 u127 127),Z285,Z285⟩,⟨Z1105,Z6914,Z1105,Z1105⟩,(R u71 Z2023 71),Z3527⟩,⟨⟨Z410,(R Z5425 u50 50),Z410,Z410⟩,⟨(R Z1363 u28 28),Z7314,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 Z2364 62),Z3757⟩,⟨⟨Z653,Z5625,Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7657,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u117 Z2761 117),(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4667 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z6079,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u117 Z1911 117),Z3333⟩,⟨⟨(R u7 Z307 7),(R Z5262 u50 50),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1132 7),Z6979,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2083,Z3594⟩,⟨⟨(R u106 Z473 106),Z5481,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1447,Z7380,Z1447,Z1447⟩,(R (R Z2452 u107 107) u127 127),Z3875⟩,⟨⟨Z692,(R (R Z5672 u36 36) u107 107),Z692,Z692⟩,⟨(R u1 Z1666 1),(R (R Z7737 u28 28) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2818 126),(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4938 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z6521,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,Z1953,Z3388⟩,⟨⟨(R u71 Z329 71),(R Z5332 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z7021,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z3641⟩,⟨⟨(R u76 Z580 76),(R Z5516 u51 51),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1497 u125 125),(R Z7491 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2503 u108 108) u110 110),Z4067⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5697 u36 36) u50 50) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z7787 u108 108),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R u57 Z2937 57),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5004,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u117 Z1062 117),Z6809,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u7 Z1986 7),Z3445⟩,⟨⟨Z360,(R Z5390 u90 90),Z360,Z360⟩,⟨(R u57 Z1239 57),(R Z7217 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2319,Z3696⟩,⟨⟨Z625,(R (R Z5576 u50 50) u127 127),Z625,Z625⟩,⟨Z1577,(R Z7588 u28 28),Z1577,Z1577⟩,(R Z2611 u122 122),Z4203⟩,⟨⟨(R Z780 u12 12),(R (R Z5797 u51 51) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1757,(R u57 Z3034 57),(R (R Z4511 u36 36) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4624,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z5845 u51 51) u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1868 u108 108) u116 116),(R Z3232 u64 64)⟩,⟨⟨Z291,(R Z5238 u107 107),Z291,Z291⟩,⟨Z1115,Z6923,Z1115,Z1115⟩,Z2057,Z3533⟩,⟨⟨(R u65 Z422 65),Z5436,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,Z7334,Z1379,Z1379⟩,Z2404,Z3763⟩,⟨⟨Z663,(R Z5637 u127 127),Z663,Z663⟩,⟨Z1641,(R Z7692 u28 28),Z1641,Z1641⟩,(R (R u117 Z2769 117) u125 125),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4686 u50 50) u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z6149,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1925,Z3352⟩,⟨⟨(R u7 Z315 7),(R Z5287 u51 51),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z6993 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2100 57),Z3613⟩,⟨⟨(R u106 Z484 106),(R Z5489 u51 51),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1470 u30 30),Z7400,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2459,Z3879⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5678 u36 36) u60 60) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1692 65),(R Z7749 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2863 117),(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4945 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z6653,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,Z1962,Z3412⟩,⟨⟨(R u71 Z333 71),(R (R Z5346 u50 50) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z7048,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,Z2196,Z3647⟩,⟨⟨(R u76 Z589 76),(R (R Z5526 u36 36) u50 50),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1535 126),Z7517,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2535 121),(R Z4087 u107 107)⟩,⟨⟨(R u71 Z742 71),Z5725,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,Z7818,Z1741,Z1741⟩,(R u57 Z2948 57),(R (R Z4479 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5024 u51 51) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z6843 u28 28),Z1076,Z1076⟩,(R u7 Z1995 7),Z3455⟩,⟨⟨(R u71 Z364 71),(R (R Z5396 u90 90) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1254 57),(R (R Z7253 u28 28) u108 108),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2334,Z3729⟩,⟨⟨Z631,(R Z5587 u36 36),Z631,Z631⟩,⟨Z1585,(R Z7592 u28 28),Z1585,Z1585⟩,Z2656,(R Z4247 u60 60)⟩,⟨⟨Z788,(R (R (R Z5806 u50 50) u107 107) u127 127),Z788,Z788⟩,(R Z1787 u36 36),(R (R Z3069 u107 107) u127 127),Z4523⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23039 ok23039)
