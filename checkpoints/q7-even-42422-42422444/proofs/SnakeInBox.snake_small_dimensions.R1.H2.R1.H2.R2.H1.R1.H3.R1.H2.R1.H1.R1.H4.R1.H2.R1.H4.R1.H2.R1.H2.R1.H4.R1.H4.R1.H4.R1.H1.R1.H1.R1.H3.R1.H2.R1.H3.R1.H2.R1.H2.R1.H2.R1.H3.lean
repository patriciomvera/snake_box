import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s19501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864790092555223092) (lf 155653) (lf 155653)) (node (lf 101716973625493) (lf 981896877006602316) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730801) (lf 107764488110142) (lf 16040730801) (lf 16040730801)) (lf 7895981166252251250712)) (node (node (lf 1140957193) (lf 8043645207327418089526) (lf 1140957193) (lf 1140957193)) (node (lf 13356277955) (lf 1053965466160939104) (lf 13356277955) (lf 13356277955)) (lf 3260681) (lf 8634085116382599184408)) (node (node (lf 1279039888305635340) (lf 954875276826345530) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 114912724082885) (lf 16845832218) (lf 114912724082885) (lf 114912724082885)) (lf 3408193) (lf 8456306716)) (node (node (lf 90068884478223274941366282) (lf 8634040102376557953088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8120967241) (lf 1130534361910591562) (lf 8120967241) (lf 8120967241)) (lf 94561892663307) (lf 8633941012189639344172))) (node (node (node (lf 106663500726404) (lf 918833286875807796) (lf 106663500726404) (lf 106663500726404)) (node (lf 1107986675685277862) (lf 963886875335639124) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2056371) (lf 7084369463003828371480)) (node (node (lf 115460667506835) (lf 918834386253217846) (lf 115460667506835) (lf 115460667506835)) (node (lf 117111747289283) (lf 137997836353544) (lf 117111747289283) (lf 117111747289283)) (lf 3162391) (lf 94566456066076)) (node (node (lf 3422871587) (lf 117654455763002) (lf 3422871587) (lf 3422871587)) (node (lf 12396576851988690042896) (lf 138004682096672) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227993) (lf 1008926169741606940)) (node (node (lf 97318390292645) (lf 1053947874377547840) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101305037) (lf 828743704692031500) (lf 15101305037) (lf 15101305037)) (lf 112155286781959) (lf 8633995055385167888428))) (node (node (node (lf 11074117765) (lf 981883681524891700) (lf 11074117765) (lf 11074117765)) (node (lf 1414164371814629402) (lf 1053958869091172436) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16577650871) (lf 864774696171208728)) (node (node (lf 954846693886673028) (lf 981884782781349942) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 44535120453701) (lf 137998104707084) (lf 44535120453701) (lf 44535120453701)) (lf 3195173) (lf 864791188308672540)) (node (node (lf 12148121765) (lf 8053899322) (lf 12148121765) (lf 12148121765)) (node (lf 14430134419) (lf 1130514568285077542) (lf 14430134419) (lf 14430134419)) (lf 3285391) (lf 6715425585324827770924)) (node (node (lf 3154468903) (lf 116556688949320) (lf 3154468903) (lf 3154468903)) (node (lf 128658095751330) (lf 114361557975062) (lf 128658095751330) (lf 128658095751330)) (lf 112158239719435) (lf 94566053871660))) (node (node (node (lf 106507) (lf 864791188308705334) (lf 106507) (lf 106507)) (node (lf 11732696719620923932718) (lf 1053959968602800214) (lf 11732696719620923932718) (lf 11732696719620923932718)) (lf 1720444884563640382) (lf 7896125281440327368728)) (node (node (lf 2214797321) (lf 963875879145439290) (lf 2214797321) (lf 2214797321)) (node (lf 99740291179273090748661770) (lf 137999849668630) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3424565) (lf 8456192028)) (node (node (lf 12416508041) (lf 8043699256020504772672) (lf 12416508041) (lf 12416508041)) (node (lf 6510272597) (lf 134703329247300) (lf 6510272597) (lf 6510272597)) (lf 3416479) (lf 819749698234925100)) (node (node (lf 3959857203) (lf 128649974808648) (lf 3959857203) (lf 3959857203)) (node (lf 1126030764498567338) (lf 891813892295540772) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 83566776254488) (lf 98960878813236)))) (node (node (node (node (lf 155659) (lf 963869282075738164) (lf 155659) (lf 155659)) (node (lf 9002839869819446395028) (lf 1008918474770874444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 974947) (lf 936856486981271620) (lf 974947) (lf 974947)) (lf 774702707247513624)) (node (node (lf 2214731785) (lf 864791192066850870) (lf 2214731785) (lf 2214731785)) (node (lf 13624729795) (lf 128650914381924) (lf 13624729795) (lf 13624729795)) (lf 3244301) (lf 83571340247064)) (node (node (lf 53328528777241) (lf 1053954470104891450) (lf 53328528777241) (lf 53328528777241)) (node (lf 990906280989769924) (lf 138004682096666) (lf 990906280989769924) (lf 990906280989769924)) (lf 3547567) (lf 112158642372636)) (node (node (lf 11544125602) (lf 981890278594658368) (lf 11544125602) (lf 11544125602)) (node (lf 12691792315561036808216) (lf 101164196823048) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 954862082686615563) (lf 954857684640268332))) (node (node (node (lf 2483101701) (lf 7896161325630509187124) (lf 2483101701) (lf 2483101701)) (node (lf 12416639157) (lf 981901273710936148) (lf 12416639157) (lf 12416639157)) (lf 9224480056518695862450) (lf 8633895965198249279512)) (node (node (lf 46731190542357) (lf 8265096208204882935862) (lf 46731190542357) (lf 46731190542357)) (node (lf 112163408068740) (lf 1103478674856214536) (lf 112163408068740) (lf 112163408068740)) (lf 3293463) (lf 98960878764060)) (node (node (lf 15235080355) (lf 119853479051322) (lf 15235080355) (lf 15235080355)) (node (lf 1728595) (lf 134702523777060) (lf 1728595) (lf 1728595)) (lf 3490139) (lf 123152013983772)) (node (node (lf 103915460059277) (lf 981896874993221704) (lf 103915460059277) (lf 103915460059277)) (node (lf 1843415) (lf 101164465258508) (lf 1843415) (lf 1843415)) (lf 119852807700491) (lf 954857685714108460))) (node (node (node (lf 13221798021) (lf 1008905279423381556) (lf 13221798021) (lf 13221798021)) (node (lf 12953559213) (lf 981902374967394390) (lf 12953559213) (lf 12953559213)) (lf 2056411) (lf 8633941001194523066392)) (node (node (lf 10256632912558071889926) (lf 1008906380545622070) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 44535120453641) (lf 1130494775330652172) (lf 44535120453641) (lf 44535120453641)) (lf 3260711) (lf 100062403674140)) (node (node (lf 810742502000967812) (lf 918839882200711232) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5704933397) (lf 1130514568553513002) (lf 5704933397) (lf 5704933397)) (lf 3424627) (lf 8264952087519248678956)) (node (node (lf 7449468967) (lf 1053959967663112264) (lf 7449468967) (lf 7449468967)) (node (lf 1603336999258325028) (lf 101166478606362) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 117654589980683) (lf 1053936878858616876))) (node (node (node (lf 1155085) (lf 963870381587251254) (lf 1155085) (lf 1155085)) (node (lf 175926223028256) (lf 1008926171754922074) (lf 175926223028256) (lf 175926223028256)) (lf 2105537) (lf 8265096191712208519192)) (node (node (lf 12349284500) (lf 105559961894970) (lf 12349284500) (lf 12349284500)) (node (lf 129207314768067) (lf 16845832214) (lf 129207314768067) (lf 129207314768067)) (lf 3359031) (lf 981890277923356700)) (node (node (lf 12416491657) (lf 918839885153534016) (lf 12416491657) (lf 12416491657)) (node (lf 6510272585) (lf 134706147819630) (lf 6510272585) (lf 6510272585)) (lf 3441023) (lf 918828887084318764)) (node (node (lf 12148170915) (lf 8456552520) (lf 12148170915) (lf 12148170915)) (node (lf 876589) (lf 828759099599880230) (lf 876589) (lf 876589)) (lf 954846689523630104) (lf 981883680853540916)))) (node (node (node (node (lf 548899) (lf 1053941275965325364) (lf 548899) (lf 548899)) (node (lf 34638307680279) (lf 112158642569292) (lf 34638307680279) (lf 34638307680279)) (node (lf 679987) (lf 1071964470836232254) (lf 679987) (lf 679987)) (lf 7822230218754297856024)) (node (node (lf 5436088337) (lf 963870381587365942) (lf 5436088337) (lf 5436088337)) (node (lf 15235375299) (lf 8456700006) (lf 15235375299) (lf 15235375299)) (lf 3162383) (lf 83571340410904)) (node (node (lf 53330676293649) (lf 981901273039798330) (lf 53330676293649) (lf 53330676293649)) (node (lf 5436465227) (lf 138000520839200) (lf 5436465227) (lf 5436465227)) (lf 3227975) (lf 1053958868151468060)) (node (node (lf 1417261) (lf 8634085138372831739968) (lf 1417261) (lf 1417261)) (node (lf 190221619118106) (lf 891813890416492552) (lf 190221619118106) (lf 190221619118106)) (lf 98962892029963) (lf 94564711465004))) (node (node (node (lf 4630618117) (lf 954862085102796852) (lf 4630618117) (lf 4630618117)) (node (lf 12416639129) (lf 8634085149367948017748) (lf 12416639129) (lf 12416639129)) (lf 8121147495) (lf 83567716024344)) (node (node (lf 99516071190675) (lf 954863185017077814) (lf 99516071190675) (lf 99516071190675)) (node (lf 1630279) (lf 1103489669972656136) (lf 1630279) (lf 1630279)) (lf 3391773) (lf 981883680853491740)) (node (node (lf 1351717) (lf 123152013983802) (lf 1351717) (lf 1351717)) (node (lf 6107586627) (lf 1130496976098770982) (lf 6107586627) (lf 6107586627)) (lf 3490145) (lf 123153758814236)) (node (node (lf 792728653582860428) (lf 112158239719496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223393) (lf 101165002047508) (lf 6510223393) (lf 6510223393)) (lf 128649974464523) (lf 963864884968865836))) (node (node (node (lf 319495) (lf 1053941275965554740) (lf 319495) (lf 319495)) (node (lf 35738356244527) (lf 1008923972329013334) (lf 35738356244527) (lf 35738356244527)) (lf 2105589) (lf 954846689523990552)) (node (node (lf 18143619768341) (lf 100063612026934) (lf 18143619768341) (lf 18143619768341)) (node (lf 4899512329) (lf 1130493676355878932) (lf 4899512329) (lf 4899512329)) (lf 3309867) (lf 105557411708956)) (node (node (lf 12282290339) (lf 1008911876090298432) (lf 12282290339) (lf 12282290339)) (node (lf 1098999269653364932) (lf 134701986070576) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3408249) (lf 810742499382820908)) (node (node (lf 1369121227842879504) (lf 119853479051336) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1925227) (lf 12348538912) (lf 1925227) (lf 1925227)) (lf 123153356161035) (lf 7084369478396991160372))) (node (node (node (lf 81000834017446539126980612) (lf 100062403706934) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1153027620096901296) (lf 119854821326938) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 3195139) (lf 954846692342661144)) (node (node (lf 10404224881745549475850) (lf 112155286896698) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1053962173263995074) (lf 138002265882646) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3391803) (lf 105561169854492)) (node (node (lf 1515697) (lf 954868680830386240) (lf 1515697) (lf 1515697)) (node (lf 5839069209) (lf 134704133701694) (lf 5839069209) (lf 5839069209)) (lf 810731499300257803) (lf 94566053527596)) (node (node (lf 1482805) (lf 954875277900152908) (lf 1482805) (lf 1482805)) (node (lf 1957999) (lf 909828290939273254) (lf 1957999) (lf 1957999)) (lf 83571339657240) (lf 98964502691892)))) (node (node (node (node (lf 1597573) (lf 7896125296833490157620) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578646) (lf 1053954471447314508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2056439) (lf 8633886957998994522136)) (node (node (lf 1812111379) (lf 1053942375476953142) (lf 1812111379) (lf 1812111379)) (node (lf 55530505183301) (lf 134699301388296) (lf 55530505183301) (lf 55530505183301)) (lf 3293455) (lf 1008900880973791260)) (node (node (lf 1335331) (lf 116556286296122) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 138001863180320) (lf 7449731147) (lf 7449731147)) (lf 3244369) (lf 117654589980700)) (node (node (lf 24741897609229) (lf 105561170149440) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101305051) (lf 936823494652968968) (lf 15101305051) (lf 15101305051)) (lf 100062269456395) (lf 7822338316140471222316))) (node (node (node (lf 10000343173) (lf 963869283149594676) (lf 10000343173) (lf 10000343173)) (node (lf 12953526425) (lf 116556286427220) (lf 12953526425) (lf 12953526425)) (lf 8523800663) (lf 1008889885857628184)) (node (node (lf 117108257235077) (lf 981884781036519478) (lf 117108257235077) (lf 117108257235077)) (node (lf 14362927298) (lf 1103496267042521096) (lf 14362927298) (lf 14362927298)) (lf 3178785) (lf 1053941275965161500)) (node (node (lf 10773348923200854310916) (lf 123153758814266) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295916739) (lf 137999849865254) (lf 14295916739) (lf 14295916739)) (lf 3391845) (lf 8053899292)) (node (node (lf 3288719403) (lf 1008922871206674504) (lf 3288719403) (lf 3288719403)) (node (lf 1859683) (lf 828753600833699860) (lf 1859683) (lf 1859683)) (lf 105561169854471) (lf 8634085127377715462188))) (node (node (node (lf 79791760533807327459983364) (lf 98964503052340) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 69823216705591) (lf 117655798054998) (lf 69823216705591) (lf 69823216705591)) (lf 2007229) (lf 83569595187224)) (node (node (lf 1677910025) (lf 100064014827574) (lf 1677910025) (lf 1677910025)) (node (lf 50032947060803) (lf 1103489670777962516) (lf 50032947060803) (lf 50032947060803)) (lf 3260721) (lf 119852807700508)) (node (node (lf 11208532105) (lf 105561169920064) (lf 11208532105) (lf 11208532105)) (node (lf 1098999269653250196) (lf 1130514568956166192) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3506553) (lf 7527091331768779194412)) (node (node (lf 12953460909) (lf 123152148201544) (lf 12953460909) (lf 12953460909)) (node (lf 131407411962059) (lf 114361557975072) (lf 131407411962059) (lf 131407411962059)) (lf 8456552459) (lf 8264961099116549947444))) (node (node (node (lf 112161729912964) (lf 864791188845625398) (lf 112161729912964) (lf 112161729912964)) (node (lf 1153027620096901296) (lf 1053965465221365856) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 3383707) (lf 963853891194765336)) (node (node (lf 18143888236557) (lf 6711476282) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436448843) (lf 137999715434522) (lf 5436448843) (lf 5436448843)) (lf 3244351) (lf 123151745351708)) (node (node (lf 1400875) (lf 954868682575216704) (lf 1400875) (lf 1400875)) (node (lf 6510256153) (lf 1103492972534120516) (lf 6510256153) (lf 6510256153)) (lf 6711115787) (lf 7822284272944942678060)) (node (node (lf 169328347742228) (lf 963882477154910284) (lf 169328347742228) (lf 169328347742228)) (node (lf 1958122) (lf 828759099868315690) (lf 1958122) (lf 1958122)) (lf 7084324427007554584600) (lf 7896071253637961613364))))) (node (node (node (node (node (lf 286725) (lf 864790092957876276) (lf 286725) (lf 286725)) (node (lf 103915996881045) (lf 981896877409255500) (lf 103915996881045) (lf 103915996881045)) (node (lf 2105553) (lf 108863999754302) (lf 2105553) (lf 2105553)) (lf 8043555118842196099096)) (node (node (lf 2214731789) (lf 8265006136212335362102) (lf 2214731789) (lf 2214731789)) (node (lf 13624713411) (lf 123153759010912) (lf 13624713411) (lf 13624713411)) (lf 3293449) (lf 1008889887468552216)) (node (node (lf 1279038238836817932) (lf 963882476215304250) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 114912724082829) (lf 16844832794) (lf 114912724082829) (lf 114912724082829)) (lf 3440961) (lf 112156897542172)) (node (node (lf 90068884532267570048622602) (lf 963875881427320896) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510157849) (lf 828743704423596040) (lf 6510157849) (lf 6510157849)) (lf 94566053412875) (lf 864785694508711980))) (node (node (node (lf 1089541) (lf 8633995059783214399540) (lf 1089541) (lf 1089541)) (node (lf 135252279746726) (lf 8634040113371674230868) (lf 135252279746726) (lf 135252279746726)) (lf 1859795) (lf 819738699897421848)) (node (node (lf 1220629) (lf 918834386387435574) (lf 1220629) (lf 1220629)) (node (lf 117111747289221) (lf 1130493675550572552) (lf 117111747289221) (lf 117111747289221)) (lf 3211543) (lf 819754091852234780)) (node (node (lf 11476967587) (lf 1053959967663112250) (lf 11476967587) (lf 11476967587)) (node (lf 12396644407632502259728) (lf 1130494776941264932) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3359067) (lf 119853479051292)) (node (node (lf 97318390292621) (lf 105561572966464) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832804045) (lf 765688905285713932) (lf 14832804045) (lf 14832804045)) (lf 112155286781963) (lf 918828890037256236))) (node (node (node (lf 13221601413) (lf 981883682867068980) (lf 13221601413) (lf 13221601413)) (node (lf 1414164371814563866) (lf 1053958869493825620) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 16577642678) (lf 7527136356769936703512)) (node (node (lf 954862087250813074) (lf 1008906378800791606) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4899528773) (lf 137998104739852) (lf 4899528773) (lf 4899528773)) (lf 3162407) (lf 100060390408220)) (node (node (lf 11611185285) (lf 128650914381882) (lf 11611185285) (lf 11611185285)) (node (lf 14698569923) (lf 1130534359494672422) (lf 14698569923) (lf 14698569923)) (lf 3482023) (lf 7084360466799689891884)) (node (node (lf 4228243499) (lf 1008923970718318664) (lf 4228243499) (lf 4228243499)) (node (lf 6778806341) (lf 108856349278230) (lf 6778806341) (lf 6778806341)) (lf 116554944118795) (lf 94566456524844))) (node (node (node (lf 221195) (lf 100060390441014) (lf 221195) (lf 221195)) (node (lf 1581121) (lf 1053959969005453398) (lf 1581121) (lf 1581121)) (lf 210015244697662) (lf 918817893578801176)) (node (node (lf 101715094446217) (lf 981890277923356730) (lf 101715094446217) (lf 101715094446217)) (node (lf 120410282221763) (lf 138000118136854) (lf 120410282221763) (lf 120410282221763)) (lf 3473717) (lf 105557948629020)) (node (node (lf 1515687) (lf 8265060184905422045248) (lf 1515687) (lf 1515687)) (node (lf 5839167561) (lf 134703463465030) (lf 5839167561) (lf 5839167561)) (lf 3359103) (lf 819749698637578284)) (node (node (lf 3557187603) (lf 8053882952) (lf 3557187603) (lf 3557187603)) (node (lf 1126029114627145898) (lf 936849888569327652) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 864774695634042904) (lf 918833285130829876)))) (node (node (node (node (lf 548875) (lf 981883680853655604) (lf 548875) (lf 548875)) (node (lf 9002857884217955877012) (lf 1008918475173527628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974931) (lf 936857586492899398) (lf 974931) (lf 974931)) (lf 810731499703140376)) (node (node (lf 3288473609) (lf 864791192469504054) (lf 3288473609) (lf 3288473609)) (node (lf 14161600707) (lf 128651317035108) (lf 14161600707) (lf 14161600707)) (lf 3260685) (lf 83570937610264)) (node (node (lf 35736342732817) (lf 112158239719482) (lf 35736342732817) (lf 35736342732817)) (node (lf 990906280989769868) (lf 137999715434528) (lf 990906280989769868) (lf 990906280989769868)) (lf 3195205) (lf 963886874261880860)) (node (node (lf 15704883371) (lf 981890279936835648) (lf 15704883371) (lf 15704883371)) (node (lf 1794139) (lf 74770951700488) (lf 1794139) (lf 1794139)) (lf 963869282075574283) (lf 963864884029227052))) (node (node (node (lf 4630585349) (lf 8265096207105371308084) (lf 4630585349) (lf 4630585349)) (node (lf 101717107974297) (lf 981901275053113428) (lf 101717107974297) (lf 101717107974297)) (lf 2007253) (lf 819738703118647320)) (node (node (lf 46732801155093) (lf 954863183272247350) (lf 46732801155093) (lf 46732801155093)) (node (lf 116561454579844) (lf 1130500272620437512) (lf 116561454579844) (lf 116561454579844)) (lf 3195163) (lf 918833285130780700)) (node (node (lf 12013887651) (lf 1053962166686400570) (lf 12013887651) (lf 12013887651)) (node (lf 5839167571) (lf 137999715647524) (lf 5839167571) (lf 5839167571)) (lf 3539291) (lf 123152148201500)) (node (node (lf 97318390243469) (lf 1008918473160097864) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794263) (lf 828753600296828940) (lf 1794263) (lf 1794263)) (lf 6711361547) (lf 8634031084182186917932))) (node (node (node (lf 7231862348606289805445) (lf 8634085131775761973300) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12685058221) (lf 1008923970986836054) (lf 12685058221) (lf 12685058221)) (lf 2105595) (lf 864774699392434200)) (node (node (lf 10256777027746147745798) (lf 1053942375477182518) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4899528713) (lf 1130500272888872972) (lf 4899528713) (lf 4899528713)) (lf 3309863) (lf 1053942375476805660)) (node (node (lf 56628540203047) (lf 954868679756546112) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704818709) (lf 1130534359763107882) (lf 5704818709) (lf 5704818709)) (lf 3473779) (lf 810742497637990444)) (node (node (lf 7449600047) (lf 117655797940296) (lf 7449600047) (lf 7449600047)) (node (lf 61029808136231) (lf 107756703432730) (lf 61029808136231) (lf 61029808136231)) (lf 119853613269003) (lf 1053936879261270060))) (node (node (node (lf 42334217805837) (lf 981884780365168694) (lf 42334217805837) (lf 42334217805837)) (node (lf 1441187619047604256) (lf 1053962166686482522) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 17248821441) (lf 954846690597830680)) (node (node (lf 12349284488) (lf 1053947873035026490) (lf 12349284488) (lf 12349284488)) (node (lf 119860459299010) (lf 16844832790) (lf 119860459299010) (lf 119860459299010)) (lf 3408183) (lf 1008911876090232860)) (node (node (lf 1515685) (lf 918839885556187200) (lf 1515685) (lf 1515685)) (node (lf 8120967255) (lf 138001863180350) (lf 8120967255) (lf 8120967255)) (lf 3506559) (lf 981879282807029804)) (node (node (lf 12148170899) (lf 128650914381896) (lf 12148170899) (lf 12148170899)) (node (lf 827469) (lf 101166210334758) (lf 827469) (lf 827469)) (lf 83569594826776) (lf 1008905279020417076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964100153396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638307581975) (lf 112158239932492) (lf 34638307581975) (lf 34638307581975)) (node (lf 1666396739890462770) (lf 936857579513495614) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 8043591147639215128600)) (node (node (lf 5436219409) (lf 981884780365283382) (lf 5436219409) (lf 5436219409)) (node (lf 1613893) (lf 128651317149802) (lf 1613893) (lf 1613893)) (lf 3211535) (lf 810742494416699420)) (node (node (lf 10625612834976674545680) (lf 1008922871206674490) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 5436465223) (lf 16845832224) (lf 5436465223) (lf 5436465223)) (lf 3260743) (lf 116556286296092)) (node (node (lf 26941055131685) (lf 1008911877701107776) (lf 26941055131685) (lf 26941055131685)) (node (lf 1558295504352788506) (lf 936849886690279432) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 98964099989515) (lf 1053936877918814252))) (node (node (node (lf 2483200005) (lf 954862085505450036) (lf 2483200005) (lf 2483200005)) (node (lf 12953526453) (lf 1008922872817385556) (lf 12953526453) (lf 12953526453)) (lf 8121147479) (lf 918817891968040984)) (node (node (lf 117108257235091) (lf 8265105215404137693238) (lf 117108257235091) (lf 117108257235091)) (node (lf 56629748359235) (lf 1103490769484300296) (lf 56629748359235) (lf 56629748359235)) (lf 3440925) (lf 1008905279020367900)) (node (node (lf 55528894275619) (lf 123152148201530) (lf 55528894275619) (lf 55528894275619)) (node (lf 6107586579) (lf 1130500274633703462) (lf 6107586579) (lf 6107586579)) (lf 3514795) (lf 128649974808604)) (node (node (lf 846773498580123788) (lf 112158642372680) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 193520556703776) (lf 101165002080276) (lf 193520556703776) (lf 193520556703776)) (lf 8053538827) (lf 981879283478380588))) (node (node (node (lf 581639) (lf 98964100382772) (lf 581639) (lf 581639)) (node (lf 69823350956091) (lf 1008923972731666518) (lf 69823350956091) (lf 69823350956091)) (lf 2105565) (lf 963853888912949272)) (node (node (lf 1677910037) (lf 100064014680118) (lf 1677910037) (lf 1677910037)) (node (lf 5436416009) (lf 1130494775867523092) (lf 5436416009) (lf 5436416009)) (lf 3178801) (lf 4832313372)) (node (node (lf 12215181474) (lf 105559827742784) (lf 12215181474) (lf 12215181474)) (node (lf 1098999269653364884) (lf 138000520953904) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3424633) (lf 819749694074175532)) (node (node (lf 1369129474381430800) (lf 119854821228616) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449960523) (lf 107764488110112) (lf 7449960523) (lf 7449960523)) (lf 6845923339) (lf 819754093060210740))) (node (node (node (lf 112711552835717) (lf 1053942375476838454) (lf 112711552835717) (lf 112711552835717)) (node (lf 140750441906360) (lf 119855223980122) (lf 140750441906360) (lf 140750441906360)) (lf 3293443) (lf 8265105198911463276568)) (node (node (lf 10404368996933625331722) (lf 116553870278714) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 128657491845314) (lf 138002668584982) (lf 128657491845314) (lf 128657491845314)) (lf 3440955) (lf 105561572507676)) (node (node (lf 1450121) (lf 954868680964603968) (lf 1450121) (lf 1450121)) (node (lf 8120885273) (lf 138002668585022) (lf 8120885273) (lf 8120885273)) (lf 83570936971275) (lf 94566456180780)) (node (node (lf 29140480991253) (lf 8634031101774372962380) (lf 29140480991253) (lf 29140480991253)) (node (lf 69826438324327) (lf 936849888703545382) (lf 69826438324327) (lf 69826438324327)) (lf 6641602569237720039448) (lf 864790089333997620)))) (node (node (node (node (lf 1335443) (lf 8043699249423435006004) (lf 1335443) (lf 1335443)) (node (lf 101167352135846) (lf 112158642733132) (lf 101167352135846) (lf 101167352135846)) (lf 2023651) (lf 810731503863889944)) (node (node (lf 1812127763) (lf 100063611781174) (lf 1812127763) (lf 1812127763)) (node (lf 55531042054213) (lf 137997836271624) (lf 55531042054213) (lf 55531042054213)) (lf 3178773) (lf 94564711235612)) (node (node (lf 2617548835) (lf 116556688949306) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 138001997414432) (lf 7449731143) (lf 7449731143)) (lf 3260753) (lf 1053959967663112220)) (node (node (lf 3020251173) (lf 105561572802624) (lf 3020251173) (lf 3020251173)) (node (lf 14832853205) (lf 7305793433487435923464) (lf 14832853205) (lf 14832853205)) (lf 100063611633675) (lf 8043699245025388494892))) (node (node (node (lf 11074084997) (lf 963869284357554228) (lf 11074084997) (lf 11074084997)) (node (lf 864792845495992472) (lf 116556689080404) (lf 864792845495992472) (lf 864792845495992472)) (lf 8523800631) (lf 83569595072536)) (node (node (lf 117110136316053) (lf 981884781170737206) (lf 117110136316053) (lf 117110136316053)) (node (lf 1630402) (lf 1130517864806744072) (lf 1630402) (lf 1630402)) (lf 3211553) (lf 98964099989532)) (node (node (lf 11611185315) (lf 128649974808634) (lf 11611185315) (lf 11611185315)) (node (lf 14295916691) (lf 1103489671985922086) (lf 14295916691) (lf 14295916691)) (lf 3457381) (lf 128650914381852)) (node (node (lf 3288719399) (lf 116554944118856) (lf 3288719399) (lf 3288719399)) (node (lf 6913040483) (lf 828755799856988180) (lf 6913040483) (lf 6913040483)) (lf 105561169854475) (lf 1008900882584829996))) (node (node (node (lf 9740205143287027277830) (lf 1053941276905127988) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 69823216705583) (lf 117656200708182) (lf 69823216705583) (lf 69823216705583)) (lf 1810621) (lf 83570937364504)) (node (node (lf 18143619751945) (lf 105557948629050) (lf 18143619751945) (lf 18143619751945)) (node (lf 58829979623499) (lf 16844537878) (lf 58829979623499) (lf 58829979623499)) (lf 3309873) (lf 6711361564)) (node (node (lf 1368229) (lf 105561572573248) (lf 1368229) (lf 1368229)) (node (lf 1761367) (lf 1130534360165761072) (lf 1761367) (lf 1761367)) (lf 3539321) (lf 8264961094718503436332)) (node (node (lf 1581233) (lf 1053965465221333064) (lf 1581233) (lf 1581233)) (node (lf 131407411765419) (lf 107756703432736) (lf 131407411765419) (lf 131407411765419)) (lf 128650914381835) (lf 819754096281436212))) (node (node (node (lf 112161729912964) (lf 7527136373262611120182) (lf 112161729912964) (lf 112161729912964)) (node (lf 1597507) (lf 123153356193888) (lf 1597507) (lf 1597507)) (lf 3178761) (lf 981868289704280088)) (node (node (lf 15944730714125) (lf 128649974579258) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388921869) (lf 137999849668634) (lf 44535388921869) (lf 44535388921869)) (lf 3277119) (lf 6711476252)) (node (node (lf 32438747504683) (lf 8043744292016778559552) (lf 32438747504683) (lf 32438747504683)) (node (lf 8120868937) (lf 1103496271069052996) (lf 8120868937) (lf 8120868937)) (lf 6845333515) (lf 8043645201829859950636)) (node (node (lf 103915996995749) (lf 963882477289128012) (lf 103915996995749) (lf 103915996995749)) (node (lf 2105583) (lf 882806693443436586) (lf 2105583) (lf 2105583)) (lf 774702703623634968) (lf 8043645206227906461748))))) (node (node (node (node (node (lf 548869) (lf 918833285130944564) (lf 548869) (lf 548869)) (node (lf 9002857885867424759972) (lf 1008918473428697164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712305) (lf 114361557975102) (lf 1712305) (lf 1712305)) (lf 774702705502683160)) (node (node (lf 3288473613) (lf 864791190724673590) (lf 3288473613) (lf 3288473613)) (node (lf 14161584323) (lf 8053899364) (lf 14161584323) (lf 14161584323)) (lf 3178765) (lf 1008889887871205400)) (node (node (lf 1279039888305586188) (lf 1008918473160097850) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 112713566560397) (lf 138002265882650) (lf 112713566560397) (lf 112713566560397)) (lf 3506497) (lf 1053954470104891420)) (node (node (lf 90068884532267569981440010) (lf 963875881829974080) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8120967193) (lf 101164196741128) (lf 8120967193) (lf 8120967193)) (lf 98959939239947) (lf 864785694911365164))) (node (node (node (lf 872488965) (lf 918833288083767348) (lf 872488965) (lf 872488965)) (node (lf 135252212596902) (lf 963886876543598676) (lf 135252212596902) (lf 135252212596902)) (lf 1859763) (lf 8264961083723387158552)) (node (node (lf 29139004465171) (lf 8633995060882726027318) (lf 29139004465171) (lf 29139004465171)) (node (lf 116561924366530) (lf 1130494775062216712) (lf 116561924366530) (lf 116561924366530)) (lf 3227927) (lf 98959939239964)) (node (node (lf 11476983971) (lf 117655797940282) (lf 11476983971) (lf 11476983971)) (node (lf 15101206733) (lf 1130496975964553252) (lf 15101206733) (lf 15101206733)) (lf 3391835) (lf 1053962166686400540)) (node (node (lf 103915460059301) (lf 954875276826345544) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008927827197329612) (lf 101164465209356) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 116553870163979) (lf 918828890439909420))) (node (node (node (lf 11074183301) (lf 981883683269722164) (lf 11074183301) (lf 11074183301)) (node (lf 1414162721943142426) (lf 116556689244244) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 25233924214) (lf 7822284261949826400280)) (node (node (lf 954862087049461892) (lf 8634085132875273601078) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 40136939708425) (lf 137998104789004) (lf 40136939708425) (lf 40136939708425)) (lf 3211559) (lf 981884780365135900)) (node (node (lf 12148056197) (lf 128651317035066) (lf 12148056197) (lf 12148056197)) (node (lf 14698569875) (lf 1130500274902138922) (lf 14698569875) (lf 14698569875)) (lf 3359091) (lf 810742495758942252)) (node (node (lf 7449468971) (lf 117654455763016) (lf 7449468971) (lf 7449468971)) (node (lf 6778806309) (lf 12348293146) (lf 6778806309) (lf 6778806309)) (lf 116555078336523) (lf 94566053888044))) (node (node (node (lf 352267) (lf 918834384642457654) (lf 352267) (lf 352267)) (node (lf 35738356162593) (lf 117656200872022) (lf 35738356162593) (lf 35738356162593)) (lf 210015244632126) (lf 918817894920978456)) (node (node (lf 101165338624136) (lf 1008911876090232890) (lf 101165338624136) (lf 101165338624136)) (node (lf 129206375243971) (lf 138000520839190) (lf 129206375243971) (lf 129206375243971)) (lf 3506485) (lf 918839882200645660)) (node (node (lf 1368201) (lf 918839883811356736) (lf 1368201) (lf 1368201)) (node (lf 8120885333) (lf 138002266783818) (lf 8120885333) (lf 8120885333)) (lf 3383707) (lf 864785690750566444)) (node (node (lf 3959873587) (lf 8456536136) (lf 3959873587) (lf 3959873587)) (node (lf 876645) (lf 882795691482005540) (lf 876645) (lf 876645)) (lf 83567715778584) (lf 954862082686664756)))) (node (node (node (node (lf 286739) (lf 1008905279020531764) (lf 286739) (lf 286739)) (node (lf 9002857885867424645268) (lf 1053954470105088076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 974899) (lf 891820483057057854) (lf 974899) (lf 974899)) (lf 7084360455804573614104)) (node (node (lf 5435957257) (lf 918834384642572342) (lf 5435957257) (lf 5435957257)) (node (lf 15235342531) (lf 8456700004) (lf 15235342531) (lf 15235342531)) (lf 3293453) (lf 1053925883742339096)) (node (node (lf 53330676293661) (lf 112158642372666) (lf 53330676293661) (lf 53330676293661)) (node (lf 990904631520952460) (lf 137999849668640) (lf 990904631520952460) (lf 990904631520952460)) (lf 3342661) (lf 1008922871206674460)) (node (node (lf 128654404575394) (lf 981890280339488832) (lf 128654404575394) (lf 128654404575394)) (node (lf 190221619183690) (lf 828753600028393480) (lf 190221619183690) (lf 190221619183690)) (lf 981883680853491723) (lf 981879282807144492))) (node (node (node (lf 1409392645) (lf 954862083760619572) (lf 1409392645) (lf 1409392645)) (node (lf 12953526455) (lf 981901275455766612) (lf 12953526455) (lf 12953526455)) (lf 2007221) (lf 819738703521300504)) (node (node (lf 46732801187861) (lf 8634031089679745056822) (lf 46732801187861) (lf 46732801187861)) (node (lf 954875284410613892) (lf 134702523547656) (lf 954875284410613892) (lf 954875284410613892)) (lf 3244315) (lf 954862082686615580)) (node (node (lf 15235113123) (lf 119854821228602) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 1103489671851704356) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 1053965465221333020)) (node (node (lf 103915460010125) (lf 112156897542216) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034171606) (lf 7453232280287582666764) (lf 15034171606) (lf 15034171606)) (lf 6845579275) (lf 954857687056285740))) (node (node (node (lf 73735) (lf 1008905280631341108) (lf 73735) (lf 73735)) (node (lf 105565801316524) (lf 1008923971121053782) (lf 105565801316524) (lf 105565801316524)) (lf 2056413) (lf 864774699795087384)) (node (node (lf 10256777044238889312262) (lf 100063612010550) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 5436416069) (lf 134702523580428) (lf 5436416069) (lf 5436416069)) (lf 3195179) (lf 100063611633692)) (node (node (lf 10846928735012479320070) (lf 963875879145504832) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1531270608053633044) (lf 134702523875376) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3252619) (lf 8633886968994110799916)) (node (node (lf 1450033) (lf 117656200593480) (lf 1450033) (lf 1450033)) (node (lf 13208400242012121219142) (lf 891802890870751264) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 119854821228555) (lf 94566456688684))) (node (node (node (lf 80999653353768227677749252) (lf 1008906378532044854) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 175926222913568) (lf 119854821310554) (lf 175926222913568) (lf 175926222913568)) (lf 3162371) (lf 8634031073187070640152)) (node (node (lf 32437539397651) (lf 105561169854522) (lf 32437539397651) (lf 32437539397651)) (node (lf 128656552321218) (lf 134703328296982) (lf 128656552321218) (lf 128656552321218)) (lf 3424567) (lf 105559827677212)) (node (node (lf 1351817) (lf 7896161332227578953792) (lf 1351817) (lf 1351817)) (node (lf 6510272537) (lf 138001997414462) (lf 6510272537) (lf 6510272537)) (lf 3539327) (lf 94564711350316)) (node (node (lf 12282388643) (lf 128651317035080) (lf 12282388643) (lf 12282388643)) (node (lf 827437) (lf 882806693175001126) (lf 827437) (lf 827437)) (lf 1053925882802176024) (lf 98962757861428)))) (node (node (node (node (lf 1204357) (lf 98964502806580) (lf 1204357) (lf 1204357)) (node (lf 65425170161687) (lf 112158642585676) (lf 65425170161687) (lf 65425170161687)) (node (lf 2023669) (lf 7674737355146901635140) (lf 2023669) (lf 2023669)) (lf 8264952076524132401176)) (node (node (lf 1204243) (lf 1008906378532159542) (lf 1204243) (lf 1204243)) (node (lf 55530236715075) (lf 1130480481410842632) (lf 55530236715075) (lf 55530236715075)) (lf 3244303) (lf 94562832187420)) (node (node (lf 10625756950164750401552) (lf 116554944118842) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7449747535) (lf 16844832800) (lf 7449747535) (lf 7449747535)) (lf 3195211) (lf 116556688949276)) (node (node (lf 26941055131661) (lf 1008911878103760960) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569931) (lf 882780298319216648) (lf 14698569931) (lf 14698569931)) (lf 98964502642699) (lf 94566053642284))) (node (node (node (lf 4630683653) (lf 8265105214304626065460) (lf 4630683653) (lf 4630683653)) (node (lf 106115288703129) (lf 1008922873220038740) (lf 106115288703129) (lf 106115288703129)) (lf 8121147447) (lf 954846689523875864)) (node (node (lf 117110136283283) (lf 963870382527004726) (lf 117110136283283) (lf 117110136283283)) (node (lf 56630687899719) (lf 1103492968507588616) (lf 56630687899719) (lf 56630687899719)) (lf 3490077) (lf 98962757812252)) (node (node (lf 55528894341157) (lf 1053965465221333050) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430150867) (lf 134702523793446) (lf 14430150867) (lf 14430150867)) (lf 3539297) (lf 8053882908)) (node (node (lf 846771849111306380) (lf 963886874261880904) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101305041) (lf 101165002129428) (lf 15101305041) (lf 15101305041)) (lf 954868679756480519) (lf 981879284820557868))) (node (node (node (lf 1122313) (lf 98964503035956) (lf 1122313) (lf 1122313)) (node (lf 69823350956087) (lf 117654590095446) (lf 69823350956087) (lf 69823350956087)) (lf 2105533) (lf 981868287690866712)) (node (node (lf 18143619768329) (lf 1053942376416755766) (lf 18143619768329) (lf 18143619768329)) (node (lf 1663051) (lf 134702523645972) (lf 1663051) (lf 1663051)) (lf 3211569) (lf 112155286781980)) (node (node (lf 11879637157) (lf 105559961960512) (lf 11879637157) (lf 11879637157)) (node (lf 1098995421161226388) (lf 1103489672657010736) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3449251) (lf 7084369473998944649260)) (node (node (lf 12953460909) (lf 119855223881800) (lf 12953460909) (lf 12953460909)) (node (lf 7449960491) (lf 108863999754272) (lf 7449960491) (lf 7449960491)) (lf 8053882891) (lf 7527091336166825705524))) (node (node (node (lf 11543879812) (lf 100063611666486) (lf 11543879812) (lf 11543879812)) (node (lf 140750441906352) (lf 1053962167626055770) (lf 140750441906352) (lf 140750441906352)) (lf 3318163) (lf 963853889852588056)) (node (node (lf 10404369013426299748362) (lf 117653516124218) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1679437) (lf 138004682096662) (lf 1679437) (lf 1679437)) (lf 3506491) (lf 112155286896668)) (node (node (lf 1515657) (lf 8634031095177303195712) (lf 1515657) (lf 1515657)) (node (lf 6510256201) (lf 138004682096702) (lf 6510256201) (lf 6510256201)) (lf 98959536390155) (lf 864785691287486508)) (node (node (lf 169328347856932) (lf 954875279242330188) (lf 169328347856932) (lf 169328347856932)) (node (lf 61030076833871) (lf 1071957877524906022) (lf 61030076833871) (lf 61030076833871)) (lf 6715389545532692463640) (lf 7527136372163099492404)))) (node (node (node (node (lf 1597587) (lf 8265060178308352278580) (lf 1597587) (lf 1597587)) (node (lf 1107986675685277862) (lf 8265105231896812109908) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2023635) (lf 810731504266543128)) (node (node (lf 12013707411) (lf 100064014434358) (lf 12013707411) (lf 12013707411)) (node (lf 55530236715013) (lf 137997836304392) (lf 55530236715013) (lf 55530236715013)) (lf 3195157) (lf 1053936877918584860)) (node (node (lf 2885984291) (lf 981902372551442490) (lf 2885984291) (lf 2885984291)) (node (lf 1712209) (lf 138002265882656) (lf 1712209) (lf 1712209)) (lf 3391829) (lf 117655797940252)) (node (node (lf 26941055082509) (lf 105561170165824) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832853197) (lf 7674728314962298044424) (lf 14832853197) (lf 14832853197)) (lf 105557411708939) (lf 8265060173910305767468))) (node (node (node (lf 13221568645) (lf 963869284760207412) (lf 13221568645) (lf 13221568645)) (node (lf 34638576050203) (lf 116556286443604) (lf 34638576050203) (lf 34638576050203)) (lf 7986798679) (lf 83570937249816)) (node (node (lf 117110136283269) (lf 8634058111277509328950) (lf 117110136283269) (lf 117110136283269)) (node (lf 14362927298) (lf 1103512759717183496) (lf 14362927298) (lf 14362927298)) (lf 3244321) (lf 98964502642716)) (node (node (lf 12148056227) (lf 8053882938) (lf 12148056227) (lf 12148056227)) (node (lf 14698602707) (lf 1130511269750145062) (lf 14698602707) (lf 14698602707)) (lf 3424615) (lf 128651317035036)) (node (node (lf 4228259887) (lf 1053958868151468104) (lf 4228259887) (lf 4228259887)) (node (lf 15772442819) (lf 12348293142) (lf 15772442819) (lf 15772442819)) (lf 6845693963) (lf 1008900882987483180))) (node (node (node (lf 10268778629) (lf 1053941277307781172) (lf 10268778629) (lf 10268778629)) (node (lf 69823216672815) (lf 117655798071382) (lf 69823216672815) (lf 69823216672815)) (lf 1153058959936684220) (lf 83571340017688)) (node (node (lf 2214797333) (lf 918839882200645690) (lf 2214797333) (lf 2214797333)) (node (lf 58829979639883) (lf 16844587030) (lf 58829979639883) (lf 58829979639883)) (lf 3375413) (lf 128649974464540)) (node (node (lf 11879637129) (lf 7822338327135587500096) (lf 11879637129) (lf 11879637129)) (node (lf 5839052823) (lf 16443179070) (lf 5839052823) (lf 5839052823)) (lf 3187075) (lf 819749696892747820)) (node (node (lf 1466419) (lf 123153356161096) (lf 1466419) (lf 1466419)) (node (lf 1126030764498763978) (lf 108856349278240) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 774702701744455704) (lf 819754096684089396))) (node (node (node (lf 385041) (lf 7822284278442500816950) (lf 385041) (lf 385041)) (node (lf 5033730115) (lf 123153758847072) (lf 5033730115) (lf 5033730115)) (lf 3211529) (lf 981868290106933272)) (node (node (lf 18143888187405) (lf 8053653562) (lf 18143888187405) (lf 18143888187405)) (node (lf 42336231399437) (lf 138000118136858) (lf 42336231399437) (lf 42336231399437)) (lf 3350935) (lf 128649974579228)) (node (node (lf 58827831877675) (lf 8265105220901695832128) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704851481) (lf 1103512763743715396) (lf 5704851481) (lf 5704851481)) (lf 8053293067) (lf 8265006130714777223212)) (node (node (lf 103915996995733) (lf 963882478497087564) (lf 103915996995733) (lf 103915996995733)) (node (lf 1958097) (lf 882798990016888874) (lf 1958097) (lf 1958097)) (lf 7527046284777389129752) (lf 8265006135112823734324))))) (node (node (node (node (node (lf 155655) (lf 954862082686779444) (lf 155655) (lf 155655)) (node (lf 9002857885867424759956) (lf 8634085144969901506636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140753461969072) (lf 891820490707484740) (lf 140753461969072) (lf 140753461969072)) (lf 774702706844860440)) (node (node (lf 5435957261) (lf 8633941017687197483062) (lf 5435957261) (lf 5435957261)) (node (lf 15235326147) (lf 8456552548) (lf 15235326147) (lf 15235326147)) (lf 3195149) (lf 83570937593880)) (node (node (lf 35736342732825) (lf 112156897542202) (lf 35736342732825) (lf 35736342732825)) (node (lf 114912724033677) (lf 138002668584986) (lf 114912724033677) (lf 114912724033677)) (lf 3522881) (lf 112158239719452)) (node (node (lf 129204227498147) (lf 8265123235300205346880) (lf 129204227498147) (lf 129204227498147)) (node (lf 8120770585) (lf 738665108095631368) (lf 8120770585) (lf 8120770585)) (lf 864790088797028363) (lf 918828887084433452))) (node (node (node (lf 1409359877) (lf 918833288486420532) (lf 1409359877) (lf 1409359877)) (node (lf 106115288719541) (lf 963886876946251860) (lf 106115288719541) (lf 106115288719541)) (lf 1728691) (lf 819738701776470040)) (node (node (lf 29139004497941) (lf 918834387998048310) (lf 29139004497941) (lf 29139004497941)) (node (lf 954875284410613892) (lf 1130496974085505032) (lf 954875284410613892) (lf 954875284410613892)) (lf 3277079) (lf 864790088797028380)) (node (node (lf 12013854883) (lf 117656200593466) (lf 12013854883) (lf 12013854883)) (node (lf 15034097868) (lf 1130500274499485732) (lf 15034097868) (lf 15034097868)) (lf 3440987) (lf 119854821228572)) (node (node (lf 95119232770189) (lf 963882476215304264) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101288663) (lf 909804095509053452) (lf 15101288663) (lf 15101288663)) (lf 117653516009483) (lf 8265096202707324796972))) (node (node (node (lf 13221666949) (lf 1008905279289163828) (lf 13221666949) (lf 13221666949)) (node (lf 12953559221) (lf 981902374564741206) (lf 12953559221) (lf 12953559221)) (lf 2056427) (lf 864774698050256920)) (node (node (lf 954862087250813060) (lf 1008906380142968886) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 5436416071) (lf 1130493675819008012) (lf 5436416071) (lf 5436416071)) (lf 3227943) (lf 100062269456412)) (node (node (lf 99517413499013) (lf 8456699962) (lf 99517413499013) (lf 99517413499013)) (node (lf 1744981) (lf 138000118300714) (lf 1744981) (lf 1744981)) (lf 3391859) (lf 7527082324569524437036)) (node (node (lf 4228243495) (lf 117654589980744) (lf 4228243495) (lf 4228243495)) (node (lf 6778560549) (lf 101166210138138) (lf 6778560549) (lf 6778560549)) (lf 116556286296075) (lf 94566456541228))) (node (node (node (lf 614411) (lf 954863182198292534) (lf 614411) (lf 614411)) (node (lf 175926223028272) (lf 1008926171352268890) (lf 175926223028272) (lf 175926223028272)) (lf 2105569) (lf 7896161310237346398232)) (node (node (lf 10268868744) (lf 105559827677242) (lf 10268868744) (lf 10268868744)) (node (lf 129207314784459) (lf 16443179030) (lf 129207314784459) (lf 129207314784459)) (lf 3522869) (lf 954868679756480540)) (node (node (lf 12416589989) (lf 8633995066380284166208) (lf 12416589989) (lf 12416589989)) (node (lf 5839167513) (lf 134704134553680) (lf 5839167513) (lf 5839167513)) (lf 3408255) (lf 94562832302124)) (node (node (lf 12282405043) (lf 8053899336) (lf 12282405043) (lf 12282405043)) (node (lf 876621) (lf 828755801064947750) (lf 876621) (lf 876621)) (lf 918817891967795224) (lf 963869282075623476)))) (node (node (node (node (lf 548883) (lf 98962757976116) (lf 548883) (lf 548883)) (node (lf 1499191) (lf 112158239916108) (lf 1499191) (lf 1499191)) (node (lf 811059) (lf 936856480001851454) (lf 811059) (lf 811059)) (lf 810731500642664472)) (node (node (lf 3288604689) (lf 954863182198407222) (lf 3288604689) (lf 3288604689)) (node (lf 14161633475) (lf 128650914381926) (lf 14161633475) (lf 14161633475)) (lf 3326221) (lf 1053925884144992280)) (node (node (lf 53330676293657) (lf 963886874261880890) (lf 53330676293657) (lf 53330676293657)) (node (lf 990906280989720716) (lf 138000118136864) (lf 990906280989720716) (lf 990906280989720716)) (lf 3162439) (lf 116554944118812)) (node (node (lf 15704875170) (lf 1008911876358930496) (lf 15704875170) (lf 15704875170)) (node (lf 190221619183642) (lf 882806691161735176) (lf 190221619183642) (lf 190221619183642)) (lf 98962757812235) (lf 1008900880974020652))) (node (node (node (lf 2483134469) (lf 8634031088580233429044) (lf 2483134469) (lf 2483134469)) (node (lf 106115288719513) (lf 1008922871475208276) (lf 106115288719513) (lf 106115288719513)) (lf 8523817079) (lf 864774695634288664)) (node (node (lf 83418980732527781374738436) (lf 954863184614424630) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 116561924366468) (lf 137997836599304) (lf 116561924366468) (lf 116561924366468)) (lf 3375389) (lf 963869282075574300)) (node (node (lf 8338730055520019054755) (lf 119855223881786) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107619411) (lf 1130534359360454692) (lf 6107619411) (lf 6107619411)) (lf 3408225) (lf 123153356161052)) (node (node (lf 846773498580123812) (lf 1053954470104891464) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1843297) (lf 882782497342472204) (lf 1843297) (lf 1843297)) (lf 128649974464519) (lf 954857687458938924))) (node (node (node (lf 188423) (lf 1008905281033994292) (lf 188423) (lf 188423)) (node (lf 35738356244535) (lf 8634085150467459645526) (lf 35738356244535) (lf 35738356244535)) (lf 2056381) (lf 918817891968155672)) (node (node (lf 1253401) (lf 100064014663734) (lf 1253401) (lf 1253401)) (node (lf 44535120437257) (lf 137998105034764) (lf 44535120437257) (lf 44535120437257)) (lf 3244331) (lf 100064014286876)) (node (node (lf 10847144907794593103878) (lf 981890277923422272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510330671253) (lf 138001058758704) (lf 121510330671253) (lf 121510330671253)) (lf 3375481) (lf 810742498980167724)) (node (node (lf 11215908654132681342992) (lf 1008926169741606984) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13208400242012121219110) (lf 101166210138144) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 123152148201483) (lf 819754092120686644))) (node (node (node (lf 81000833945388945089052676) (lf 100062269489206) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106115490054320) (lf 119855223963738) (lf 106115490054320) (lf 106115490054320)) (lf 3187075) (lf 954846691940007960)) (node (node (lf 50031738724379) (lf 105561572507706) (lf 50031738724379) (lf 50031738724379)) (node (lf 128657491853515) (lf 138001997414422) (lf 128657491853515) (lf 128657491853515)) (lf 3359035) (lf 1053947873035026460)) (node (node (lf 12416589961) (lf 8265096213702441074752) (lf 12416589961) (lf 12416589961)) (node (lf 8120885321) (lf 138002265882686) (lf 8120885321) (lf 8120885321)) (lf 810731499300257799) (lf 1053936877918699564)) (node (node (lf 12282388627) (lf 8456699976) (lf 12282388627) (lf 12282388627)) (node (lf 630829) (lf 891813892429758502) (lf 630829) (lf 630829)) (lf 83570937004056) (lf 98964100038708)))) (node (node (node (node (lf 1335429) (lf 7822338320538517733428) (lf 1335429) (lf 1335429)) (node (lf 11437512784544503578662) (lf 1053954471044661324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 2007251) (lf 810731502521712664)) (node (node (lf 1543675923) (lf 100062269603894) (lf 1543675923) (lf 1543675923)) (node (lf 46734412161093) (lf 1103463281693196296) (lf 46734412161093) (lf 46734412161093)) (lf 3260687) (lf 918828887084204060)) (node (node (lf 10625756967207516176400) (lf 1053958868151468090) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 5302214727) (lf 134703328296992) (lf 5302214727) (lf 5302214727)) (lf 3178833) (lf 117654455762972)) (node (node (lf 3288703019) (lf 1053947873035321408) (lf 3288703019) (lf 3288703019)) (node (lf 1126020867820241098) (lf 891787497708175368) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 100059450884103) (lf 94566456295468))) (node (node (node (lf 9463472261) (lf 963869283015376948) (lf 9463472261) (lf 9463472261)) (node (lf 12416622745) (lf 1053958868151599188) (lf 12416622745) (lf 12416622745)) (lf 8523800679) (lf 963853888912834584)) (node (node (lf 99516071190661) (lf 963870384271835190) (lf 99516071190661) (lf 99516071190661)) (node (lf 98530627489893313900199942) (lf 1130514566271811592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3522845) (lf 98962892029980)) (node (node (lf 55528894275589) (lf 123153356161082) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698586323) (lf 138001058676774) (lf 14698586323) (lf 14698586323)) (lf 3375461) (lf 8456536092)) (node (node (lf 846773498580074636) (lf 981901273039798344) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 140752589652176) (lf 936830091722489876) (lf 140752589652176) (lf 140752589652176)) (lf 105559961894923) (lf 1008900881242652716))) (node (node (node (lf 9739988966106397196292) (lf 98964100399156) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638576148527) (lf 1053959967663226966) (lf 34638576148527) (lf 34638576148527)) (lf 2007261) (lf 1008889885857742872)) (node (node (lf 2214797335) (lf 1053942376819408950) (lf 2214797335) (lf 2214797335)) (node (lf 50033081294923) (lf 137998641905684) (lf 50033081294923) (lf 50033081294923)) (lf 3244337) (lf 116553870163996)) (node (node (lf 12416508069) (lf 1053947873035092032) (lf 12416508069) (lf 12416508069)) (node (lf 9003002017000365523092) (lf 1103490772168654896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473785) (lf 819749695013699628)) (node (node (lf 1450157) (lf 123152013983816) (lf 1450157) (lf 1450157)) (node (lf 61030076604459) (lf 111063023042592) (lf 61030076604459) (lf 61030076604459)) (lf 8053899275) (lf 8043600170231632674868))) (node (node (node (lf 13691363460) (lf 100064014319670) (lf 13691363460) (lf 13691363460)) (node (lf 140750441873584) (lf 119855224127578) (lf 140750441873584) (lf 140750441873584)) (lf 3449251) (lf 8634040080386325397528)) (node (node (lf 18143888236565) (lf 123151745351738) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535388921925) (lf 16844587034) (lf 44535388921925) (lf 44535388921925)) (lf 3522875) (lf 116553870278684)) (node (node (lf 828759099600830600) (lf 954868682172563520) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8120967253) (lf 1103490773510832196) (lf 8120967253) (lf 8120967253)) (lf 3892543499) (lf 7527136367765052981292)) (node (node (lf 169328347856916) (lf 954875279644983372) (lf 169328347856916) (lf 169328347856916)) (node (lf 69826438324303) (lf 882796790993633318) (lf 69826438324303) (lf 69826438324303)) (lf 774702702684110872) (lf 7822284277342989189172)))) (node (node (node (node (lf 1597603) (lf 918833286741590068) (lf 1597603) (lf 1597603)) (node (lf 135252279746738) (lf 963886875201421396) (lf 135252279746738) (lf 135252279746738)) (lf 2023603) (lf 819738698957897752)) (node (node (lf 14161191059) (lf 7822338321638029361206) (lf 14161191059) (lf 14161191059)) (node (lf 97926090784102505085681668) (lf 134699301470216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3227925) (lf 94566053412892)) (node (node (lf 2886000675) (lf 1008923970718318650) (lf 2886000675) (lf 2886000675)) (node (lf 101553310987325458780586000) (lf 138002668584992) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178841) (lf 117656200593436)) (node (node (lf 3288703013) (lf 1053947873974894656) (lf 3288703013) (lf 3288703013)) (node (lf 15101305045) (lf 7674737322161552801800) (lf 15101305045) (lf 15101305045)) (lf 4832313355) (lf 918828888695078956))) (node (node (node (lf 10000375941) (lf 8265123228703135580212) (lf 10000375941) (lf 10000375941)) (node (lf 1414164371814629418) (lf 116556689096788) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 7986798647) (lf 83571339903000)) (node (node (lf 810731505810817156) (lf 981884782378696758) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1753287) (lf 1130534357481406472) (lf 1753287) (lf 1753287)) (lf 3277089) (lf 100059450884124)) (node (node (lf 99517413499043) (lf 8456536122) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430134467) (lf 1130512369261789222) (lf 14430134467) (lf 14430134467)) (lf 3457383) (lf 8456699932)) (node (node (lf 7449485359) (lf 116556286296136) (lf 7449485359) (lf 7449485359)) (node (lf 15772442787) (lf 101166210138134) (lf 15772442787) (lf 15772442787)) (lf 112157031759883) (lf 1053936877919043628))) (node (node (node (lf 10201669764) (lf 98964503199796) (lf 10201669764) (lf 10201669764)) (node (lf 11732417495893935570990) (lf 117656200724566) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 210015244697710) (lf 7822338305145354944536)) (node (node (lf 1677893641) (lf 954868679756480570) (lf 1677893641) (lf 1677893641)) (node (lf 58829979607107) (lf 137999715434518) (lf 58829979607107) (lf 58829979607107)) (lf 3391797) (lf 8053538844)) (node (node (lf 1450151) (lf 7896125303430559924288) (lf 1450151) (lf 1450151)) (node (lf 135254360342726) (lf 16845832254) (lf 135254360342726) (lf 135254360342726)) (lf 3219847) (lf 8633895976193365557292)) (node (node (lf 3691421747) (lf 123153758814280) (lf 3691421747) (lf 3691421747)) (node (lf 1126030764498763946) (lf 828753601907441700) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 810731499300290584) (lf 864790088797077556))) (node (node (node (lf 9961593105863934033926) (lf 7896071254737473241142) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 5033746499) (lf 123153356210272) (lf 5033746499) (lf 5033746499)) (lf 3227913) (lf 1008889886126374936)) (node (node (lf 1279039888305635348) (lf 8456306746) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535388872717) (lf 138000520839194) (lf 44535388872717) (lf 44535388872717)) (lf 3375425) (lf 8053653532)) (node (node (lf 90067113590792198824411146) (lf 963875880085143616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8120868889) (lf 1103496271203270726) (lf 8120868889) (lf 8120868889)) (lf 810742494416699403) (lf 864785693166534700)) (node (node (lf 99517816152213) (lf 963882478899740748) (lf 99517816152213) (lf 99517816152213)) (node (lf 1958065) (lf 882802288551772208) (lf 1958065) (lf 1958065)) (lf 7822194189957278826520) (lf 864790091213045812))))))
set_option maxRecDepth 524288 in
private def p19501 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c065827b06b60bcc1d68b6f075e12f256bc023004a00ac5678ca516d512f658180630112013402c847b08fe15742a6846d097a004c08a827d15ae2daa616c4470232047c6164b6d85a62dcc5b682d116d52db6581809b00c60354044804d16da032c250855d090a12e456b8115075e0c9c17a830719422b3a56bc0f701f22b5c567803f194b0c1c03b4b6d86b60d745b6828105712cf622484ad095615342af84a50976032c08a835b075e0eb2593cacb1672093c12a8afb089a112c37080f701f204345698ac9127200fc03b83b7060e2cf416888fe95970354044804d15962bec03180c90942129c2ae854108f6125c593807f194a2c8c0148056994b0224026805700460094564804100ea2ccc0d38ca4965f00946624b27888e2cfc1fc8b4295972b2c06a8089088e000c0e483f916112b2e6618b2701aa022402680c90942157423d8b2f1596009402b4cc381aa02240dd8002965f013406a80c90942157423d8089088e330c0018057039200a41fc8b2e998b03e40364b2f969632d45974cc381aa02240e08002964f013406a8cc5019212842ae847b01aa022402684470006015c0dd81c1039200a45938cbb1985331606a8089000606ec0e08aff19762bf2661c3f9169531f60268c7c9917070c0dc8b529913072c5a54c7384ca074a241c44718d605346458ae2801b111c635814d19162c3a001c04d090614b4265814d001a000c6394483809a120c2548c8899831124460825310d52c6e58e8c3716352bce579840115e932fe5a9821315c932f664184ac98ef221c4754b27888e2c9c63b8b44996b048c65a4cbb888e068c0c54cb9892601fa65bcb45047a2d4a65ac44703420632659c04d010201b402c8c9f0911032604d80c8905f094c13346b98ace13c62b084f08357013404481130192320c25e40418356010230cc5530a0517b62f68619105e02a435c45ed8bda029c05587108bdb19b405685ec89a3134400984738a5a11ca658ccb115ba038454d4cb181b2035c5504c4f8ace14962b0852489df313c27745538aaa154a28ec5610a3930d60f081f6985b063c5a3488784c6111c4438c35185932b62238cb482cf111c3b787cb04a61e020abccad02ce113c225815704ea32ca0abcb03089e112c2238c7b1962055c3b787cb04a61e04116827082af113c0ab4cb19606113c6588157835e055c5804cb5910e23aa658c44719621dba659cafb1606108420c844715b60894109888710e532b60b381d7160632b422387cb04a6076c3c04cb18f9609643af4887888e221c12782591341221e22388d704a6221a27fc4ff09dd32b622381d70edd059e6598166986b095443944d598b207d20b3cb0115fe2c0c0de844702ce16c42d78c2d0322062c57e8193195a2be454e815701162bec08f8185099e13342a6855f098e1354635825503a511be21c846282f707840fa41679606059c0c8844703162bf20b3c17b186a32c41298cb5160232b40ab8167153a2bec57f804d011631ac23784c2996b2be40c98aff196705c45804cb1888e235c6588af903262bfc0b884210832057c10e4c35888e096412789a1186a32c60b58b00986b10842238af9186a217409a8a8a995f0e1c44c4cad82de05a457f819315f132ae0f282590481158e2b2856318b9127624e855f08f932a60f08241194f13bc2b2854f08892c1657e83d7160932960dc81bb1661328e22383f89937078464d4ca1804a01ba64fc54d08fd2cfe224844706320c6c5a08c37167d327603f849108df11bc26981d2993707d46248240993315942774c9783ea325662c8444990b133464281d098b7316c22244878abe121a23cc4790ac6118a649c4c50abe1332648c0f900fe01bc248855d0909323e042819d03a1323601b8074892b125403f45118a9a144223ac47503a1322e08c818e98db11242238c6c9913015c00080c8990f121c642c55f09a9320e2a684a489b712942a6849488eb11d426d4c8180c6019457e4c7f8aba1282568c0f700ea00fc5684c7d80ae319e03f8c6708f531ee2238125824a063a63cc55f095531de091818e8a1f15742874041808201d263ac4a70a821322639c0c900ae12842ae847a98e3157c24e4c6f83b609e2636c30305dd31ae08f814c98d3073c03f84d318cf15742484c65807e01d2610c42f1841318e2178444989331242774127824e04a42144c61848210441c74c5f81de03fa62ec42f08c5310e62184ee98b707dc62cc55109bf158426f4c57885a315a23bc55308ee140c133432188de145c1904c5783ce081a62ac41103ed13fe23c84fe98a70cb41c74c518876118a627c47909fe09a2274c56509d13136086826898970cbc1c744e189c209a423b85029893159426e4c4783be07da622c39d08b915262a484128a4715942914c438aca153a620c4b3187f15542704c3d803600741e04c3b802a007415341ff83fe027405f4c3985120baa61bc28905e530d62168233048e0812619c24908b930c62a084a6985f0e841874c2d888e2512615c0b1027e0082613c283184d30a614082ba984f0c041754c25824a062229cc5610a71308e1d0845c98431114230854f183f15942b14c1d86720cec0104c1b83ca093c11f4c19824a054a4bec97d06d60dbc4a8497d929a0e044be48b3983222441c088b298330dac1b78894982f260c4c9836912b1) (ReplayFast.packedGroup 6 0x340018aaf02ea2d7a006cca3001a01f4031844f08421064225844704ea008c5a08b5917022c740288265011e08945788cad04262184445823d07ee02045a440238896113c00682751946000c22380f50316058c0c8842108320894011807d00c60464132808f195a0b741e98b4300a231a208cc421083208945998b5b197e0464443817f10ee0fcc10a417f8422008a07ac42108320894225844f04ea01f422381a702fe2c345878b2115ba084c07a417f8046018c132808f195a0b740ca804f00fe125c2a084fb07a62d0c5a5821302fd069e22381a7196e31da0b1caa102ea2c4a08cc3d3195902060c5819118d101b60018447157e2a9c55083d7047a0202006c447001a328c0368162801b06ac0068003156e05bc5b2400d87fe00342108419044a046465a8cbb02e6018c0018449088e2a9454d8abf15422a8c54a805104260c6401780f901061b2c64882db0d8904662108419044a0ffc08c421181de08420d5c003035508562248214823305cc08c421590e222ec07786c881eb08f407a411980062a9c11e811884231b3c35f82530d81074e35f82550da104660018447154a2a6c08c8abe838b000c5508091157506ae0b98aae822709940894195832a2bd20d3cb59168a0f5c5ad419587ae2b8a0c2c50f08f5016e03f83210921008e02d802283070704635416780fe136c06541558892111c1794119842603d61eb8872802312ac26685150021020613288ea802308f40e18063002101f60de81c716650096223818f003e11241794003804a022c040808d00062bfc5618b0718da10040b34003804a02240408ac5011a2c7c6368b1d000631ec58780f516420f5c2248447162a01f411e827d12562c6416c8307121101f6012808901022b140468b1f18da2c740018c7b161e03d459083d701162c4403e8c81162a08f456e809b023205545854119809a00a408e84d1030903d60128089023100461eb801101e9053e0a78b47038a2dd20afc04d01aa032a012c00302be00920b3c00318f6058e0ab8b051611053e0e18c8881eb060c1f782e08023070c11e800f002203d416f8184804b00940018163169d009622383f9004a2c840268003004a31ec0a78b1502ce0f5458741679902055c587823d02ce13342af8493034e01fa0b3c197030500960018c7b089e112c6518275029e00940ad81ae804b03840018c7b1902013410a8211004a06ac0ca816716062bac5b680f91965059e13281d302ce31a43c283f7161106ae0018c7b009a2bf45a38ae301f2099404d827b035609643794215809a00a402b847f0a9a135c0e88c7303262d1a108c00318f601341088adf16562be45638ad1164a08f413d421182b6000a100c49100fd074e132823d0ec9053e64581bd168d0466045808d1622100458f400d801a07240e58b38801b2d0c0e38b748007000c5758add001a2ba4132817115c900360018ae102322b6c0318aeb038e2b740448421083208940268449088e074c0a7800d07f22b9457a83cb15de30dc578831900fe1244249855d0abe1214266821115c608f41eb8184801b2b6c0318aeb089e112c0e68275195a328c57a83f5001904662238119023e063c57141d3809a000c5758adb15c22b740448201038e130c2ae84d3042a074c65f421580062b740448adb00c62b8457581c7009a132c296849900fe131c2a684f9099e1234223821115c6047c11e8261030a0fdc1fc8af484232b6c0318add0112111c0c58cbb03222cbc560420180c6071c22484470906132c26184c70a5a15742a6849909a613e403f825f047a2b8c0c7818b003e064417981cf15e22b9418c831115e5069e224844706320c6c58d400d839201340458c9c8007000c0068b14819315842a3841280db075c0c5400d80da000c57b8213038e013402a8cb10192129c2a084c9001901b60018b0c80b71124660824f04aa24ba011c4491102263412c88e28007016c06a8089009a008c0368cc300062c0c5a9809b019206ac25080f90aba2db4567847b00b201040148b2a8007008c03680d50112071c001406d8046016c06a8089009a2bec59c809b019201b40d584a5159203dc2a68ad309f231940d38b31038605fe11e825e8047016c06a8089009a008c57d8b3900c6026c10a821100da2b2412b80f715a631940c881a71662070c11e820100822c8c014811d02fe133c266854d0abe11fc25284bb00b2032c1b4811684032bec59c8b31047a070c0c88ad3166e018c026844f08962ccc13a81af04021f7c0fb84e70a1215b44778c69167e117a0d3c191009a32ec0d38b33164606f401481cf00ae327c26b425780da2b2457d805b01aa02240268447022609ec25f8257047a150459884d9031632ec0c881cf166501b657d806300b60354044804d088e03e4089827b097e08f42a08b310916062c0c8802500d909ee04d8063167a03c2011c2131606018c6168089009a2db413d8b7308da008c012802900562b3c5958b6b00ea01dc0208191060a32fc5b781bb062231a202dc0d5011201345658b2704262c0c0318b6d185a09ec5b9846d00460094014802b159e2cac5b5807700820c1465f8b6f03760c44633805a88db2c0c04d80d50112013422684490896016423d855d0942032c1ad83b7075909ee5b68b030136018c06a8089009a11242238ad700b211ec2ae846d0942)) (q (ReplayFast.packedGroup 6 0x10a22f1c0ad0156178a02dc09300b52bae136861908892ba61f2897095cb0f944234ae3808a06da570c25312792b7e0ea81b695bb154c6314adb89e2306a56bc25319352b4e1ba837713c52b461f289e2959f04243234acb8d0e0f943464ac9821a03fa563c37506ee0d844e54ac587ca1572561ca2f07ca28c2046c42f086a1f72038c37506ee204a002c08d000900be01780708a8f0e742a3454d88561532238c08708e1221e0168886958311a42944abf84aa31422d5cab70b552aee154817e956f018c03284b0955f02b4307837b0c3517962f485e506f617ba555c39f03892a9e21e843308722a42552c80f137602b437d40cd98ea0332551c11b038e0532550c469080d2a761de82e502b92a6e0218074952b0e8c0b144c5898a05324bec2550d9124ae047816691d301840338bac9177320c065488781fa020c03742258882089223fc02d010611fa038c19d00e121c64388b9105a2301a438c2cb05862e3a02bc08b037608040b3847b0002015a368c2cb05a6302a096c44102591b262848c6287a72e441638b92863710d464a8c468013144c2888c31092a002406541c986360724031802f07a51afe21185d988360d7a2ebc4df03f1174e1d184cc8b9f0b14604447f81fa11fa2e5c42f08bd1726173815c8b8b094c62e45bf89be07d223fc06f08fe02ba2dec5ad172116de2708c348b5f0e7426545ad85920b3c603459181ae2e122bdc2df0ad90016240851305920adc00280588acb0c142b1c28305d5158619f855f852210a21fbc09b01ee03441fb45558aaa13d22aec55d0abe17ac055870e8abf029c056866a8abb185c35a80a91059155613b838e8a9b0cd42a5c441085115262358c328a8f0b9c186454584aa09a22a1c141023115061f884608a7f2ed45d980f9174114f60ef80a703ed14ee12c8c208a67154426f817a899710b42654531867a069a1f1c43503ca07dc1f182188a5b0d5c2b44529849212aa096c33502fe30a41af412b825604b42144521816e046228ac1230311143601d805e8a172a141f687c48a13158c2a74185830a0ada209cc4f071d00d601a8412893b0b441a58059093a02ba283c50104d1059e027816681e3025c07d80f1197a032a27ecc3f0a0513e60a080f4896b0e7c22e40c7873e05fa061c0c7002a030a157c4b50bad0a961528019055d12d625a84f90b8a13f40e283350b7a0dbc2e444fd89f217142e983a307d616fa27dc39b066e071227cc37b0b7913de0318067072113b612982428987111c26144e783b601b226dc3350315134e0ef8255043113461cf84cd866a0712265c24708b913060f38208896b028c0318061096a1302264c4f3187e30d2263c441043d12d62578c9900c6019425a85cb00ce148c1c98411048a16b2261c46708b912d626385cf01460e6422485d9085e018c03283a70b9213242b384630b5a094c2db846b0996117412384c30b2212d425744cb88560d942e244c986a2130a263c3810b79130e03180610983040c2bd44bf88d231ba25ec61904d112ee0568102896f326425744b583c2326412244b183c20912255c1d504e112a60318061021a0402253c32d0725129622d830889430e740d3420d84c2083224fc04300ed0bbe17782f3050630ba0c2c18500b111d601b8076851b11d4254407f877e01fa145c28d051610a224cc03900bd125e1d0830889270cd40bf449183ce03d2246c3a308b9122e1d8831e89070a14155447f85c212221f9cc9f05c2320c1f9805888e7078411f447185fe01ba236c3a30389112e1d881148807100c22e4419803e0aa2209c34b015d0fe6047822287ef032c65e80f2844706e41114079860e01e21fac28105550fce057836301950f7e0dc83de850b0a1c142842887c713a426e43e18372064c1efc11d044732140c0421b8436107c11143dd806e017a03ec01900f90f5e21a8ca887a7020c64843cb85120aea1cbc0b718550d664be8c1680af013402b4059809a0162078c06301e10536028814c80e30184038418180ca0602079c06301e50ade02982b68197013c06540cd809e0332037c06100dd0d5e2aa854886ab155429e43538aaa13b21a8c56109610c862a6852085c3153424f42018aba080216fc5090a0d0b7628484f685b7142427342d98a1212da13dc5330a6109de299852884df14cc25a42618a8614fa12fc5430a75082e2b2820a84af13f4286423d8a8212fa009c55f002508562af850a8423157c260420d8a96104a105c5450825004e2388012830701440c141ff808a07fa104c42d0411081e216820a840b111c1ef41c588560d4a0d5c44707c5069e2248396832b10ac1ac418b88560d520bfc42b06a1058e215835682c3111c1f0415d888e0f720a7c42d040d0466216820c81eb10b4102408185120ae2001c003155d01fe1de802080fb007c0a4406d84ee11541374011802611cc265400d800600340088a9d02c22c02008c011001a000c557816116bd0046225844f002209d40068c7b088e01b45ac8b1d1692099411e88ef11d6328c5c083f311d101b600680110896113c13a816518f6000c5558ca300d90046006800301020034001807d1946003463d8c8102ba31ec0a78003088e2afc553831907ae08f42d780110abe124c03f8405038902060ae8aae80fb057455b400d801a2c0400181751539008e01e805e801b) (ReplayFast.packedGroup 6 0x16213fc31704fe0ada24ec0270939344668885009a2b15ec65e4d13840a05e42584d1189e23432687c0ad188d34360f082409a170e8c0bf4ceb87e22be257dc1e104152abe1cd845c95470794127821687e705e40d743db80ee06da119c24b03ce0616115814e8023046c0088aa281a30344675415f848e08ca042c3db15f500be042802e81ab034c1f9400981522aba002c04f0011000606a8005059230c40af800f00020612684c39f076d13e612584f89a0f0cbc682c0ef071d340e0568c349a03092c22e42a7808e0a9a620cc5f188230d267fc4bd088933f60b581b689fb13f465e4cfb85760d7a577c9b915dd33e620e841f014104be0a8812e98f331e423e4aa7885e2a9a30fc2530c3d33de220835e98df0a044dc48a9915231ba674cce9134533d612a87ce990b11046424cf3831e06d2665cccb06ca0dec4a64cf1881a118a3a9c25504a61d4a677c2530481152e19e854a88e300c42384ced85060082673cce711ee0dec4894ce786ee339a675c0970195334e1bb8634998b0554006428f851e0baa454c8a90702334a553caa7198905f60be87cc89a710ec2694ce9928e093c46c4cbd84a609a25b7ccbd16de28aa669c88f112a0ddc44d4c7599a631d262ac25310c519ce62a867299cf0e04479417d952605f44a34aef88822bba672c18903551e263c783770f11338e0f481eb004126e60f689b880f3010c03c4ce18f2a1eec1ba87ac937307bc01046578cae19441c289b88caf0dfc1bb86569913117c23284371282094c4ce405780a2015a63ac8ed04b2222250ecc75143a32245194cdf88820d040f7842899b324dc48c8cd786ea23f2639ccd919ae31ca66ec4410441336e48d817b106521a6129825510d131be63788ae958f2b1c4ac897706ea264a563cac706f60ddc4a84cd993de29141ba8a8299af0dec1bb89de99ab093c31f487d91be096443e4cd384aa094c43a4cd19162246c60d89788d73094c11f86b908c9333e1a98568999b027404f8428998f05ec1298b04966707840ef886c8a6714cc6314859888a318c42c4af995f2172a512ca25198e0df41b389ca900f18441c388068bff17fc1bd837f0bf517fe3c483870bfd199e1bd83870ccd1806599878b070e1802599c36f06e617ea511cb33137a0dbc5114ccb92960dbc4b6434d83e60d32664c69106fa27ba512ca250cde0dc44df4cc78cb60d8c33c4cc5886e297225fc151044108ce11984be899711ac2654cc3995203d2660c25504cd32fe2bd8460882710e4197841308bd32f6196832f144932ee1f687b4996f0dac50f4cb587d6206a659c3eb0f4932c61b28a52995b0a840b14ca9827a05140104ca5847212fa651c3e9132d32863e083e91511327e2918c528f930fb41f287c8993b0f945404c839906137264dc439065e104c2314c9187760322645c40b071d13f627e81f699130e0c4df4c85867e10a2641c523071d32062ab8261079d31ee11784c698eb31d450e4c7786ee0dec1bf865698eb0de41be89dc98e728d41c089c098df231c1ba889a98db077c21a8216958f2b1c4b74859886221625c0cb81148131ae533832d146501c60388813109a0dd4418407195e201c41c0880695e320341bd882a958f0e044a548a991520dec44a4a1d8d06196c1ba866e9387270c5638af118d5270e50e89c318d9287650e8a3306de26e24e1c36506f6270a636c9dd06c62942635ca2506d226fa634c42f086a10c44694c5986d6202262ac38506d60e0432946738ce60dcc1c389c28ce7195c1b78672989f0bcc18642f185060bc24e4c36b070227223c0c3ed0f0130de12a846e95d704345754c3386de292a616c39b066e05fc27d8c2b8506305e02382a89813028c6234c07866e0e6c0bf4a15885e10c450a4bb3807e0c3a5d6c3e513312e8605184fa91430f9c4504b91821a151223bc47708892e061f487ac96eb0fc40e6840696e70fac40b4b6f8656291a270c10d09c128de054861c8ef325c41f687788f571eac5b783ed146d2dbe1f487ab8f520f943d54b6b86ee1be234ecb6b07ca1a725b5cb6b0e651a761f6869c96db0f945b5c3e90d352a860ed8aa096cb0f941f487c090a31d2c3a6c74d07da21423a5c3e507d21d2a5adc43108892d660ef81f48abf0a3c2af4b5386ee1ef2506c36506ee292a3d0c3e50e1d1e7e3cf8a0d07da0fac3d04a0d8f7e0fbc506479f87ce0f941f4879e969f27cc1f58a3696970f9c1f289f0969307340d744e184aa13825a3c3e707ca2812597cb2f0e652ce659c8996968b0f9c1f28a0e968710cc4c2429185220f025a0c81f07ce214259fc0ad167b31541a64b3987d6259a599c36506f62722598c3eb142d2cbe1f58704904721441f5882296570f945254b2787ca0f9c3814b2587ce0f9440f4b2387ca29ea590c3a3060205fc19c833705e52c7e08681070cfd2b7e1248ade963b03bc37d4acf959e1bb258dcb1913ae0e1c33f4b1987020e1432c4b15850605fa527c38106de293a0abc0ef02ad2c4607784b0961f0f9451d4b0d83ae06da585c43b04aa1182584c32508ce2bca583c0ad15f92c1662484729603094c6318c4308e52bfe2a88c6295fb30d462c8c6295f7063c00f82f295f32b742b44af781ee09a2270c4e1188d2bd62a8844482df05a40b781b68be302b405585f095e7075c2034af186d60e044da4aef8682))) (q (q (ReplayFast.packedGroup 6 0x89661f8d94824f049c1124cf184a633c46774d959ad230d44004d93849e09026c8c253049e1b3a6c7c10d19791a0633f83e50d0119b633583e50cd928661f28a189b1b282c1bb89f69b17211c35a810d0ffd36266c486d7015617826c4c0ad014e18d269dc33d1a4d32b626e8be7983e31420e3c0d1011e06ec14641c3838e070c5f34c9597361332644c375126d1dce07b8cbc8eab1d543b94c158e6a2a3453d89991046233225bcac9096e302e1298d0c973f2454498837712792e7612c846e973702cc05c802081c3071c070400581220012191c09106452abe21c845e85c70b8c64a4a2588d22aba0a3c24b028d26d61d18cac90bb0cd469d485b8b96322206ac09701a9152e224854a8ca3194451240f9810603e2425c84b05960b1c1618b9c9097212c16882cd173d212e60a82d3173516f62de8c0a902302ec266474d90b61d3442583811021208e086857a8f27041c65e44b5885612d23a6c74d064a208a3c0c0ef04a635fa3a6c4670f02101c0eb874c8f030fc442d8af910b903fe05680fe8ccf0f943c0465392f202b4379454785ce12841a280c1008e00fc2a346518ca20dbc33346518ca20dcc1bf89b48ca319441b28652818708c411480c28a830f943c9434d81de090212bc2590ee101be28e834d019100c6018829f04ae01ba204c3b9081215041024207840e108c6934d878ada118a6c2c25308dd31e64f789df06d62732000c3130001036e06d8c789b07029c05586e69b030cdc6934c978862325a6bfcc5d1afb159c630c4f10a4a318200bc017003603026bdc047090535e6127825912b5127604c849c8957054466e423588ce092c11a84aa9a97071419dc42706720cec6a54d7787d60f9c5454aaf84922aba6bac03f00ed21fe434887e9ae706ac2b281b49ae3007c0c44c2388ce308a25ac467096935be0a18b0c9adb093c68cc1071ab13406223845c952b0a8c54a4ce9848e09d40228d1899ab079c11580b704112ec60f3822b098d29ce218842f14e52e2612581411a7902160d881b708b6021418542f385060bca5c2c01d003202fa139c45b04e52e0e5c18bb101be2e125c1c0d901a62e0a2c8c591171132ce224839d18ef10b4680464d87d624c2317c2e1015d081e17381aa828f051c05e82068c3f01d41864167884a106c10e400b8c3e193412a82590c5d001618980d7058e0d74002800b02cd001606b82c706ba0012036c23100d9053600e82ba81c3084c0a640598112038402c4005800a0ada570c1bd0401287614582b8899313246864669943a195e32b8c77070e0e04334488581ea315c02280c090df0fac41345fd8bfa18141f78662900f0fb465945fd87da0fac2fe478586fe0e14517453f83ae201a07dc0fb0a7d1d9657089988ea71d4c3b283ed0ee7233c4cd824f127d1d961f687558eaa221412c88e68eab0954129886e8ea71d4c3aa876504b21e123a9c7530ec6093c3b9464d8c3e3354326461f8c3e18b25c4cb8901b22ef263acc7519d135ae441825911c935a64bb86f1015a20023d1c3eb0f45359e2f886709acb26e426343e195020de4520409381260f826b1c08f07c10c8e18983b1058e0c8a51bc03f0189188614182aa82cf059c002800f056d187e30f86208be317c451b86bc90db094c12a886c98ab095462a4d619162246c12789789abf249c45b824f1309355e1f589b28f0f0fb41f587869a9732a41044cbf821a317a2bdc57b157d13f60f084fc81f303e408a4c95868612825abc0770369201e1258141035d078e1298cbf197902960f180a503ed17a61298d11197917962158b5507ea2d5a2dfc5390b7e103c1e44121823604840fa45df886a32545ac455d87d61992228c3eb134900266ab842b08a2157400480ad0bc900262ae842d0012177a2aec42d06fe02ac05486ba88a3355c215842d1a96157422888068abb352c21585e9070e1bda228cd571a9610ac216855d014e10ac32883810cd210ac228845787d6197a228c45708a2357619283b696f70fac40e488785a20b4c5bd4487890e221a6adc307093d2dde6ad8b7716c20b2c0ba8ab09ab70b0c1688b6302ea2aca6abc0a31aad356621a8cfe9aaf039c0ba80e899b3339c66c4ad394722b4c53d4d5386f6354a6aac9d715a626ea6a9c381145d354621583f49a9f0fac4d84d4d8c3604d43434d4b885610b4418866f014e1c4a6a4c71301561aea6a3c3eb142535161f5870695b72b6c2804d43849e306c1338d4182f22d2220cc017083134fe05184cc95df2bbc0104cf7866a33da557c42b08922aba69dc4d1073e2e96023817e847f09640f2823e81f734ec07d8ba49a7b08a42484497864a125a69dc0fd174934e61ae80d09917307c2918c8b08bd34de1d181948af715ec2a24ba5975203dc5d240fb81f62f1269ac23d09b1164607085909a67026c065412b82560622698c0151a6109060f282409a6300741544d2f847201b2601c23909cd123e5f782131805095e12b848e88970244225448b858e122a696c24903aa06ba695c3dd02ed34a61248ca49a4f0b9c2504d2581760462691c17b0ed1348602481489a3f338c01080b1029d14b629684629a3b24c412c88c2841b08341e64d1b88b6071213ac24704e934661138c5684eb089c24841d98492076423482748b5f11242d74d17809233b263cc027013203dc04480f318f2) (ReplayFast.packedGroup 6 0x1e42095c12b03550d5653d83eb14110d1648383ef0ed90d0e1f6876686631934482431d9996260c1b18976862b01840338ba6851f10a41ca828e861303bc64d428d873e0652112cc1d02c507066428aee83030d141a18020823f047c0e0818084270efc0c3820481c3092c2a140cd8426033407041d383a635243704211877a0efc5cd41f7885612320e8c37b06ee1e3a02dc31500b5052e1ad867313ba0db432d412f8ce619e44e5838314a1049e1858a9b061104460888a0f07de1f02088c3ed0f4503fe3e48ca08067061c1df812e8023116c0c8835b075200cc108801101fe1cbc36f873903c2049c38984cd014630d426e84df09d2326428081d1021e044409686cd087e093c6c982191546099c699814b051907460518c3509be140422d8269049e04b43664127806603fc1d4872f06ea1bfa07fc3a900660eac008821101fe24dc22d81d1146607dc051812683ef299c07781f7025a231a0e8ca6701de0d1c0568d0309ba1394291826f03a103fe1d5803301fe274c1ba822481ff00cc07f80ef19ae089207fc211044a00440868033075603fc25984af187e148c6298d0312590896008810d00660eac1128a2b123203bc0198011123208442f48a44844b004401983ab0422116c112831d06610cce1f58a008663043419880ef117e133412780a30b6d0cc626680a3096e07dc46c431d88b604b2112c45b099a028c0198011042204b443a84e1128d00461d582490066262c0198249044a25dc19a845b02fe00cc1248999044a25dc1f2899f066a115437888ed01de0eac10882930022075c2038c29184e17640ae4011933a0eec0f085b90b760fc44d1843710b6322c2b385690a6e13c40648c6106aa0f24655833306620f3c09b8010862303bc6818c9f09b90896124803311da1bc407783470496314c112852685f303bc6c9426b8ff61a9c07787de842300cc125845507560ea412488010fde1aec426810d108603bc421884d04223184280852f0ace09ac1d981cd063a101c1f8846510bd0846129885e83ef311c6248d9283a32b245338c6b071d049e2668a328137093c2778d9280df30a467b403380de07dc0f08033075630d426e85230136316c2058d0514e5026e037803303ee07841d4809b18b610c4395409b870201bc0fb803307560d6c22d819104220be404d8311024e0cd40e886c2824f0cd461a84e504de116c22c844f197e224c1c284cd02fe049c32a431180de00cc0fb82f9186a1394137821107560ddc1888cbf136d0c4610883770ded0be603781f70066092461a82db0ab62552108c06f03ee00cc1d48c3505b6156c5ad89d883ef0ea40fb893107d6084448242e1805e321c647421184220cd41d481f700de00cc22d844f02fe0a8c15082e11666367463742e198b610c449942118752339a0fbc3a919ce09240fb821084db0cd42668cf717360a040bf42118702236a0fbc1f707021b4a042c085080d07de1c283810c6201bc0198211189a140428184df0aa607dc206844484a318cc1f5863a84230cd422d817f099a11642278127015f315447f406f8752092c057806f0fd502be12583a900e208441d483ab0496094441f80ef04921ff4057845b08b2113c19a84cd02fe09b4630855116b62122136c24f024e1f62128c3ab049609441c0880a84a30844125824900660944086826d06ee1fda136c249049600cc10880af04a2043422d8459089e0cd4266817f04da049c3e882591005049e05c8335088233dc6378281084a049c5cd426d8492092c1088d7f1005094662f84b3095e154c29180ef071e102c22240af84220ea41d5824b049200cc057860b0ade15c430986150c1a03bc0868ac9095e0b6413785230a6a1414134826d04a20e441d9838105f20c4402d40af815e08441d483ab0496092401983850ffa20fc0838c5f04de141465e884e84230ea412586b307021aa20e8ccf7185205fa0e3c9b900420efc2a641b985aa0e4209cc2530c31037639883770e2900ce22d80a301ba133401983a9115208c4074411d9a2209a206ec0a30752116c2668668815f092c1d487eb049601be1c087e08067116c01980a30752133467340338752092401980a308b613345634033849e028c1d4835b0496116c0c884cd1ab2079421a824f038e13c412080991836137c06e80f700de08641a9850304ce023c0dc81d109ae1364170823d022a0ddc35680af00662d62037c0f701ba026403284df009e03441fb84a318e2084401a807116b200cc08e8139002602bc1e2833100dd071e12781e5086a13ac2808217043209a40e3826687c703bc6558add09e5026e12781e507c607dc26e84df09d232642808c6d048209a413381bb0136035c047828d0195369e07785e89acf093c6ac461984d2186463145f18be2359c38a80a71065369600e80190189368e49e83e51285368669a81f89b37366c4dc495596b625526cfca7318b5367615d86be98df33dc637854c9b370a0467b4d9987ca1d326cbc3871295320e077832d190630d26c8c0ef065a15541204d7f81de35fa6c4cc39051e0d7a69ac7f10dc202b448d41d39a92074a0e7c13b0286008208bc08f039e34d408b4d499b221bcc12c86c08fcb1f946c4860a8fcb029c05487e490630cd406344bd820e12f2337c66f1a9202a405388308cdf19bc2f780ad0c3536563ef8cab0fa1)) (q (ReplayFast.packedGroup 6 0x223a44bc3e5112d224e60c81768c8f0f9432345f98c8e0fb42fc4891906e1c5c29e8674911f06bc0db8c191a55189e1f28626804b119c1cf80248bd717ac58f8acf131d1ff621387fc911b1124622448b8122122a000c089000122161928c2e862b018c18a449d867226d202dc1bf00b5035601380d481bf037c24e4879811e2b82245c313091507460e88ce08bd71bb42f5810f0e511e2601f8c4e83a31e240e883810f4d21d643a837f06f6190243acd970c89218e0398d6e8cef0e1c1b786768e7b041c2a2468f8d1e1cf446b89a11ada2512176c2ed0add217614d82990cbd212614d82991201202e0a28047023120262658ca902311ff60f484cb152a338a00dc23719c6006a3f0c3391985006e68f801b19851f7e05d84d08fa711ac1db47d18492075410947c9908e0ddc41646c38d860ddc6584549941a1522135c26b1b2916e63c285b88f87109c1af475f91920ddc458475d8f861d741f2875e8f870fa41f688ca8f53247c1b986388a0713445c28502804b31dc29f802500191e8e19a83a3094632522ecc5d90f6d06060c084a08f230dbc1bd8a1e8cd70e1c1bd866a8f1b3334060477f86821a6a0c2c1e701760612395cc1d17362aaa37dc24d09691b363f582530ff91b0e51a836b144d1a6e2208cfa8cff30f466645358a6a26b2333c7c307de2842331c70307de1a6a32cc7a907de27c2195c32b15f519561f386628c9b079c4428623987a337a309c3ef0efd17661f78a048b7319fc1bb866a8b5f0fac4fd4571873211722b7c3370736069a214c42b08920cdc21445539aee28422a4ccb7145d132e05e84ca8a6f0e8c29b81c502fe0a845cd453787460ce460e8b9b05460652297c9c506ca26ea291cba5038914161bf837b0c1d140e42e82a9106113560f0813109a90e5e333839689af111c0e344cb816a00821f1c1ef04410e5e651877e84f3051466a422b8496079c119822b072e03d2120cb0b16ea3302109c23904f1078e04d89ef13c6226c47e80af0dfe078c109823584b231440778d7c83c7026c4f789e3113623f405786ff137e078c40989ef04b226fc6568d0e83c709640f281e313a611a40f8850508d232cc6a7421393a6289426b41e388760cb429683bb13cd02be04d889b13de256405789dd10461bfa057c09b13c60fac26c89b08137026c23480af03c6084c12082350996140c29183e28a0b0fb4282878687c70f8c4e783850caa0fb411c8ac10f19140e12c856f1afe091c4e8880f0e2613ec26e8c08899723e447b83850c620fb46948766846b090404d80af03c6084c11a84cb08d2140c291ca250e2613ec26e80a307da1e1c62385058b5e1d12281c259086a118c2818566899709643668d7f13a108d611a88f8848302bc0f186d304b21b2211ac39f085611a41f6876704921412109c1e3015e026c2348213048208d46aa8259099635fc29144cb86ee0f8c4e78aff09be0fb42978536846b084c120823509960f8c291c9b715fe13c411f83eb07ca05e44d282071379132e1b28aff09be140c68784490732132c326450389e232ac1f580ef09b226a211ac9bb06fe0d9432c89c50bb2136465589ad09e630fc68783ef101e08d43c8424191f2148c28142138df61f443e441e3813627940f1842b08d20fac1f283ed136627b43cb83a3049234020f1cc7304262792057c09b112e218c05781e3112a22cc1c28623048e1f4c39584df186a0fac051857083c7026c44b80af073e10ac44b83ed07ca1d5c2a48898815f154c454409b815e09040f186c90135148e26c8522813723fc4f2870112b6084c4ef8c79021a0cd41f583e5013626cc4f680ef1a4e2752109c4d91aad078e44e889710c61b0c43c842f0aa62254459810d070a0fac1f283ed03c6188c44688990eae0fc42e98a9d04262e6a2a9c4d90f45114660f85c4848302bc30985b908a2339c5638d550c321f2408683eb07ca26ac4ed8553047e09040bc80ef040e273a3e4cb6b0ded114605787c90fbe1f842288ccb074e35fc4a7445189b2114426c836507d6269c4048cab05ba15b42e2480981de0e9c4d447e193760d944e285d90aa632aa2ecc3a70bb11f7e37d87d189b20fac37a44d988ce13623e4c46711f20fac26c88f08b73184c47f89c10e02256c6398365139a1f246c9855389e6154c2dc47c981de0e9c4ea4613815e227443186c3111e0d943098d7f11251e8e1f5888c8a0b3404282476d82f234b2395c5510b711c4e12c8be68d9b0e6c19b846b076e069c61682e716411aa61cf8549888e1522353c0ad18b509e623582788c9b01c41d388088c2722a41d388908bf70e8463b45d9963a27422dcc44518c610d444e40af815e21e40578d7911b502be057824f18aa22722dbc3ed0bf515c62e9888c8adf278c58c89d68ad3278c32c83731389150e1b989a68a8327641b589c68a6f0fac4d544b79a9e278a0a5c4b7029514d61f78790896f0fac25b414b829626b2297c52f1a061be2297c78f19662032291c3eb11e114161f288fa8a07339c47e44eb93c6135e1f6879486870d0c47c437589ae0dd226cc3a11ab9135e1f68540896f0f944d744b387ca27aa0a5c3e713c104be0a5812e89470a84685448f814e316a246c427155510fe1cc84c2881b093c13443f788ce31da1e7c427029d0efe2478bc2872b0eec6404247848e32921bac9e107d2) (ReplayFast.packedGroup 6 0x29b22eec5f50bba17dc30182350c111436286805f00720462145c28b06bd19d65918a808a0b0a6414d8798858b2d9416242cf99122462162c50511a90b0633a82c1058a0b3c6094675981e2e541648c0c85ef0bdc4d545ff8bfe1eb41be86068cc30074155465781d20f72160cb9705822e6232ac80b050610321b8c049055104be1b8812e881b338c20643718ce60dc21e7c3cf031518a61d1830c8c1f0b9400d45cf80fe08122dec0470f1916b602382aa8a77288c5308a4106c627aa282c73b1482250c6c88a7489d3007400c80c089a70fa430344cf8a1a017c05e811886eb16f41ba85cf17250dc61b8838306d219e21b8c68306e22942247c7fd19850f4e36883d2881b132c0a743db87ca23321eac3e515090dd62d682c1171d0cb62338d5c838b0e1c1b78674829727941c3868881db302c3b98c3481c3038407688cb02960fac26c88a48297038407688c507022262076c0e101da136426940ed81c2123c1c0889681c303840a5843501da11142a8855b09e20b7c19687bf038a24ea196c0e102960cb40768435088a156c16f854f183e0fb43cf8467064a09043e5432d886a03b4222855b05be03840a5832d0e6629e40868269049e24ea196c3ed0d3a1ee43b7810d1acd07161278c1b032e099a076c39701c30dd419680e1065a06440a58375019e0714282840d086a11142a784e90aa213c41ea8a31126a07941278d9318362a8c10c80ed023e133c1b288ba87ab04346ac824f06ee245a0e2c14b065a07141ba899107aa0ddc4ba43d5932218141b58980865b052c3a681df038a10d41ea844518b6153c2ad8c1f05be0f6c29d832d015a0c94233824114850cb61ed87330e2210d422285510e9a177c0ef83c501920d94196871b074e1c9229dc74d03be10d41ea84450ab60b7c62d840d015a28c4626824f122d103638883770e590f6e21a84450aa21d340ef8c5b0146177c1d184cd07b62aac19480c903c60f141b78a5687b7293c0f143d58e9a077c21a86ef07aa1a9c4ba43d591d60e8c0ef8435088a316c2a780a3183e13344c08b9d134107160a581c506ea14145a783d506ee038450343d5829607141ba8505169e0fac1bb80e114f107160a581c5086a11142a884df0e9a2cbc6878b4e838b0f5421a81c5088a154426f814b0e9a311c05185df03be13ec5558329086a11142a884f1165e03241e2893b05f229aa1eac14b07aa052c5038381135d0f561f5860f14f1071659c814b82960f6c1ba83d509b2071430283e507d21eac1bb87b6838b10d4222855109be071442887ab1a1e2db20e2c435088a154426f8335074607140518c470e950f560a584d906ea0f6c0a5853b086a11142a78c1f0aa213c420686050c520f943aa8d590caa04344988a7d07aa306a32ac3770e5118a6222855b05be0f94561870f122a363c51d440d802210d4222855b05be1544278840d07ca2e7c1278d431ab204c42ef8d8a881b10d4222855b05be154426f8335074607140518c4707ca1fb46c5840c87ab0f54585453b886a11142a884f107ca266c473853b07aa08fa302c3a310210bc619a8d0a82971e7c178837b02950bc61ba82f107b618a43ef8b4a85e310d4222855109be0bc45a583e707ca2c9c687881e85e310d422285510c520f6c418860505e21926008800d0969191e1c089ac8c530f941f38a050c1f0e040a5460589be13ec0518c4716490f6e30283db09b2183a1edc3db0f3d184651d836514b50f6e308837507b6038611b80e1084213e2313c38106de293230ac3e50a5f1e442974611886a1814222855109e2137c04d836f07ca1c5c41b8921188e093c6c980f71ab1183e21a84450a9e307c1f2860f14960e044e2460f86de30dc4f243db87ca0f9c502836b13f10386216824b01c205040eb8c23016e0f6a302c3e50a8b25fc1b789528a0b02ec11b80e086eb0dd42828caf0c51141621a83750a0a1924222854f183e1a3a282c38706ea10d428284450ab60b7c37e873d13d914164ab837586ea189c1c38375112d134e1f288a0891f0f944614375891e0dd41f483e50c090dd61c38375091f123c28284350c2a183c222854f0ab6307c16f83e509a60c9423382410d11123e24785448c1f141432345458a0a0f9458c86808a0b183c21a84450ab60b7c282837f0f42041c2a28b0e8c1f14141bf8ae88a0b1414247c025091d14161c283870a0a10d4222855b05be1be4083854513bd14161c2838712a1123e247860f0caa195c28286108caf10d4222855109be2b146234655916610d4222855103be316c05184d107ca1952327c66106de193a32ac4df11220dbc2b4460f891e195c30783a309a70f9432a448f8e1a123c1bf8435088a156c16f84d30d5a041c2a2883289a70dfc21a84450a9e13a42a884df03be316c29e80d309a61c52247c37f086a1fdc24786e68e1b1c341c38373086a11142a884df113a134405183e5188e203a44ec435088a154426f83e511211c361c2837f086a2274386848f105522761c2889d07462d1a247c1df091d18561f285b88c1f22c430a83810c1d22ce1f28616916310d4222855109be311c05184cd0ce522761c28435088a154426f889d099a028c6238ae4913b0e141b98b2a87ef11241cc83f68c8b05e411f45e38bc6360c322468f957e1a3a33fc67f01811b36366884e91370f9c483488f83ae)))) (q (q (q (ReplayFast.packedGroup 6 0x6c057823716360e1c2c8428f968a2cc2104cb45151107f61f583ed0eed07ee03f842883d7192c28686f0839307244cc41e981c22eb44cf41c987da1e0a0cac19905ca0d9463a418987b623520a9c69f0ec21e0c3e68107820e15ea094c3b50bdd049e1d18d008037006c09481c908b6092c0ca8153191a01740c48325185e188409341898036092c0af81950ea602bc152848d032a0a940a9816d0252017400d824b03d6110c0af8753015e0f2c27c83fd03f6082421281e9031208120fdc44f085a07f4058807f051e05720a9c01b032a04a40e481eb0886057c057824b0ea6107c19283cf0496113c21683cb0582125c0a9814503f6141224bc44f085a07f46bd41eb8752072600d824b02be0f3c0af801b049606540e48753015e125c094844f085a0f2c0a9814503f614140b6857082a7082421281e903d61084010805d02a507260af801b04960f3c0ca815f003602bc09484d3049632341018753016e07f424b82f5089e10b41e5850503910efe1f681d0839313e40b283fd039222a416183be89a7057c00d824b032a1d4c09480b703fa113c21680af079e0f2c2828570892f006c0ca815f04960a9405787530f3e0f2c19384f8883f006c125819502be0a9405787530ae21e7c1e5c3cb0576007c1744195825202ec20f801a8253065426c81290cd111d623a86888253006c094841f88b6352a0cac1950252006c22d8d4b054906560ca815f0036092c05786690ea6107c1928497079613e220fc75309a63234057816d02e6107c5d78be517fe06742ff441f815e053c29a841e89a702bc3a9857107960aec00f82e9091b038424641958252006c22d81948253183c1aa86090036183c09481fd089e057c05784d3003e106419282bb07a5134e05a8047085a0ea42218285004104a6307812906ab13a42d641298c1e011c02f815f0036092c30780af04060d5426983fd080a05dc60c8129040a0f3a269c0af18520f4a1aac0b5008e132c67682a105d20d54269460f8932057c00d860f09d2092c3a9815f015e0aec2b8460f8932006c0af845b015e092c3a9817f0ae20ce415d45718ae2183a282c4830a0a0a92307cc0d05962e520e4cc0d18222f945d78bcb17ee2f6c02981c88c1302ec24c457185a20b0c5cb4535870e2172290c52104b2095446e452190ca094c43d45058556106c210418185ce060227cc4f9181e0b1c60644f985860b34609448d829e300223ac3ed0c1110866b88680874b0f9453a42ef9272265412788c885cb357c43f825910d22382167cd551aa62b4a14bc3bb0791063e56889ea8257212c03d41198cb20fac1f6879880f71e1c29a401b80f613e4210842d0036308c08c401b80f60b9427c81e902be046429f80af031e14fc0bc81410256006c69284f903ba057c54e83f1158e31cc35c8ce7059d053e37782971471046603d814103ae14fc0db8475112501ee03d815f05ca10b40a78c23064a0464224800d01c20bbc63a8c8d0005053e03d82e502be02bc1d2814f083f04441bd8658874b057c05782e500f6053c152875307da141460041198256183c08c801b027a0ba61de8ce4858b10b42b841999ac221f4129825510cd053e05d848c825705142904119888e046407a80b7084e107c212812a80f701ec0a2813d02be053c17282e918ea06641d282c505c6347a0ccc07b028a04f41728199074b0444174c07b028a04f40af82e501c20ba40ccc60f03323392174c15f01c201ec0a2813d029e0b943a98199054a111c0af80af028a04f42168ce50796006c17483a5080605b41604199877a347a0c6c3ed100e0fac34b87690eb208d43cd407b81ea07a4212841f0842109c1728119016e02c40af814f015e1a3463a86f9031a2e0403d868f058901ee152807b052e2f945d7819917f90a5e14b829b141d1be605b812b02211bbe14c829b13e91a360af80af03a20e041bd865587da28ba0ccc19903a10f3e07080fe825710b4307812a829f0b9405d8d25029e04f40f583cf1012127408843cf85ca02ec692813d02be03840a78425083e1084213842d079e1954095466587da1f322c8c3ed0bb9143608481071325123e34383ff87da181a1dac683021a192a172c50d0d1a057c1728119029e0514671813d091e2e0c32883ff09a50b9624784e90b5a164424784e905ca33141da842d080516460af80af1096123c27482ba8ae311242b8448f85ca123c246c48d029d123e172839f016a1bbc0bf848f02be10b42c884c301c21992377c4270fc1123e150848e85cb1a3433482e50232053c1e78145084e107c671828106be04ba172c0bd016a0b9437c813d1952307437746f985ca02f407a842719c61bbe251879e89a7038426942e585ca1a360a0888e85cb0b9433443ff803a0ef4060814f083e339414487c285cb0ffc0b682e486ab0e1c1c1835487f70fec0ae42e587fe04f40a2840d077a339432a813d077a339414482e502be02bc2c8800b064e0b02267c39b05d2069a1ffc4cf0cd1054e0c4820502a60ffc0bb44cf81ea04640f484cb0d4e109420f8427088e057c216812b05ca10b407a8427084a107c223812b187202bc07a81e9085a109c212841f088e04ac32a84cf064e0dd2269c4d30d19199634683e70cc91b462ae86868d4f0ba42b7468f85c60082340c2e50355180e3458a3d06f229fa2fac7b507da) (ReplayFast.packedGroup 6 0x6da087c83506de203207ac1871ae502f60c18c93023d02de1c28cd2816b0dfc31c40af815e1ea2058c147049603d409f840c815f0e141b5863680370cbc648401794f61cd408689988017010c67940038036005c05780b5000611040f38229001610b42608d3d0442113c22d8151025609e433f84e902b102be0018017003608a45c4800b1762071c0c44017815e005c00140af8036000c1148b89001610b422380af016e080c61180b1038102de057801b0016000c5c481e7085a34f405e80b7043102f600d80af0016151c26c83ac815f002c0018229098204f40a284d903020eb200dc003003605040578d3d016b056c001844103ce08a410e40af817a02d4005800308822e240f38229085a113c057810e8037000c00d80179712005a00dc0031712002c0f38229028202d405e80bb0036082400f813d02a2330c22a8153080a34241d64141800608a40a04159808e1e2203fc1590435006e0be801a8017002c00d8b8900fd043e087801a840b1d9454641e991ce24c408686da82c7108c1de82a902c5041e0c38b56813f28e41bc8a7a802f005c07f407f802e044203ac16506e9005e00b8b890005005e03f8003001607a411b80170c0a11040f3809f017a02d403a8499040a007c0838d3d02b60872102c021195205441024075813e02d405e83a3021e0a8403a830e821f11040f384bf0041027e24e8290802f08dc0f4807f0006002c1478017085a113422d864c802f11040f3842d002e315c2608291089e05142b082850c3d005e274801706aa043c04f8c4f007e0302148c42d18ae1304227862319510a3e11b82799762000a11bc1e90006002c11b83a3065a19cc05d814186760502083c42d017a02d4083423783d213644e14205880a05da0f4c07f0f3d04ae2a582910a6101fe03f8003001604ac0e3c15b046d04ae095807f028a04f4001800b040a307410480b5028107062a383ac825701fc09e814504f2000c00581c7046e04ac22381c103d2080c25a867284f3002c00181c7040a08de0f38cdc840b04ac32841e998ae116c112412b8256000c03f800b0163051409e815b03d202c410441e9841233e41f1412b800601fc0a2813d001604ac05d8c1d028107061548d3119da0ba2095c07f028a04f40e081e9079605b41fe812a83d330ec1568d1705d1071e0ad807e8383000c005807f028a056c0e085cf040a106c1f141c18a2a01fe223800303ce002c21684c103d201fc11b8441031202f405a80af038d06260f38d3d098210b40c4828f07fa005c220845b088e09e41ec81c10b7a2eca147c20507961afa11bc07f03d2000c69e845b08aa002c2608237017a02d4104815102a610141db867284f3116c223830b094a00fc241407f800601fc0f3800b098d08860f3822082fb0cdc267817d099501fe001800b098208dc05e81e71a7a116c03f801f02a2087420e8aba80ff000c00584c1046e02d405e807f1a7a116c60e8021162a3392134c8070ccd08de32881e980062ec40f4421984320c944e1421988b6111c6328505061d082603f8421004107a60058003098234f422d8279017602c422a81890b9e0ff41db89c28313309410d417d82a2086a0a9c49902ed052e0e285688283346c62b410f85c60f042a5409f813e1a6a083c44f004202be150855f00ea18a2012c18d1835002e1148003815e057c001810f003608dc005802503120662057c15f0ea6000e087815f003608dc2168153029605f40a0824b03ae06dc01283dd0006308c0578cc9148902be08380ae83930a3c104410783921574083837d115d041e0838d4483931a1c46681070e6905f60a5817d0cca2a320bec14b02fa23341f6876082fb05f40a9814b020e1a7c1f6873482fb006c11b848f0297043c233801b046e057c0708447029600942fd80af070e19ac1bd84568297054c00d82370d92052c31688d30d9e12f45ad414b82fa11d40a58d6d07da1a820bec63f1a321b820a9c10f003608dc0af81530c9605f4012897703130df4057417d82a6057c0e4415382be043c00d823702a6009443a415382be006c11b84d30bf1043e0af801b02a6038463a823703d2043c541849702f214fc0be410f82be054c070867503d2057c00d815301c231d411b821906a614fc0bc80e1091a043c134850109e208fc0c4435382be054c1e7421982be054c0708da283d3057c0f481538036057c11b815318ea002c1c282ee82a7054c29f817902be109410c8a83126e231c2148992843310940a9853f02f2006c0af823708860d4c49c8685119210d410c435382be006c11b81530a7e05e4212844309de134c27c42199836079427984f106a6140410c80d704d113e62178625194e306a277c01b046e057c31c84d3870e02ba221c99511ca220c2178ca7047d109600d842502a614fc0bc815f046e110c24b84ef0852134c3154429887610a460d44ef8c7a134e1c180ae892f251c34888d9021e13bc60d448d8bde18ac56d8d8e888722244d188ed087610a411f442582be1092214c2dd1b0d10961c080ae85df0bbc4368d6a883f0fac1edc3ed0f390ed61f687ba831b05e41034153803608dc0a98111031a19a4160cc2d0add06360c68b1a82a7006c11b83b502a507ae28681eb021e1cba0a9c15f00360b0460a823707da054c2ee42c1803608dc16083b585ce15bc33442c182be)) (q (ReplayFast.packedGroup 6 0x4143ea8435088a154429c8069026220841dd83c90526154427888050536205c0a2838b028104161f5812b07d601a4098813f16b60eec1f2874d04ca087440b85510a720f2414d880480f71064690406d85aa0e32034c00300d201ec40f806d00d201ec508406d80da01ec03489650e06318c083890680d3000c03d8069020a01b40f4820303821cdc10c8549039a10cc222855109be30d405185251a0e13ec537421980f6296a0e0c07b0381080e631854f183e080c0e081070399080e38b8d850db507a64bf836b131d041603d8105127e01a46bb807b03d21cdc42a8a5b03c210cc62d84450146154427d8aab09e214945378329084603bc1c9824505aa05e40d541e980f61842082c42f088a153c60f8069020a171403d892106de23e2082c07b00da1bb44bf87ff11ce07842198c5b088a0d940518551020a25c20e6c93106d624820e0c83706d6211a083c5510ab6137c27882df01d904162928aab09f60ca4682898880d3000c0e0810500d2080c03d83e70e66041c53c8553021a04e449d410789a22a2c0518afd12750416034807b168101a60e0820304a201ec19682a905d209a40348a7d127e043410c8c4114de0e14083868880d3004403d806d085e318c2a8855b06a2137c27882df01da24c40f48aeb039a06dc0348219020909a61f787b704d2043409c834485d301ec17442a980f601b415488cf14fa1cdc08687551ab10aa603d806d18c615442ad84df09e20b7c15480ed12621d5462642a98ab60b7c2a884f10d8e198c00882a884a301ec036832d1b16070412887ec865b080c036844703fa12d2187c0110969080e03d8203059d0bb65808d41105d080e0e082ed061e01ec0e0820300f6318c2a8855b09be13c416f80ed122a01ec1bd88f8861f0e9c03d884110aa1e043f642ed80f61ad4174c66300221b6c39b8253085e2c046a08476855b0c6c46142a99a861b6a128c13910a90706036807b03820942083c011066a0e6c27d8c070a62148c059810719d90706036807b0382263c1c089528413262411a899a83830704215839f04120044261425187ce265a104c06d00f6184a0e0c06d00f607020fec011049907064b8837b12a504666ba8cf280f7000c08c806d07d608240fe807b10de1c240e0839b04a10a3e6218b5a84a325ac4868a0b140604341b58c4113fe08660518cf71852136a0e0c06d07d607f44b5890d141604340e08a0306d6310469f89fe83830fac48681fd142a07845d08c5a82330fb41f2820903fa0fac03d806d18c608642a8854f0ab2156c26f84f1183e09ec16f811903820a3c128845b07360aa4076896101de075c1f984b0855310bc46e85a10b4624140868aeb0b960ecc02dc38100b50946631855b05be154429284f109be0aa412880ed15fa25840518d07099a257a154c25117422bf2128cc630aa20d4421788dd120a043457581cd04a20a461b5890284a300440d781b7030e01a41368105014e0942147c28f0fe90826104829107d62862104c29103fa0fac413839f0856082415484450aa2153c26f890d05430a8461a42a98866130c00889fe85230fac0368c630aa2156c26f84f105be0a441f2874d12ce1c14076890885230fac0fe829118c6156c16f854f183e154427884df073e10ac03681190552130c00885c512060dbc47842a998c6154426f854f085e1fd446e8afd054305ec05183c515f60ca4555429187da0f44036821883fb000c0fe428f903a363c3f141fd87d607f414783e513e60dec4d9428f83fa0fac63185510a3a137c1f2874d13e609e438241fd87d607f44d9837b13ed07f61e881fc84f302b40fc83c7167907f61f683eb00da08640fe8c630aa2147426f82850fc6240413c8b3e850b318c228854e84f3212447841fd92ba1fd458388dc82330fb40fe81190e8d0866631855b05be154426f86e50daa1aac4178cbd160205ec04783de8283301c40d407b80da000c03d83eb028105163fa87d50d561f8c17c881a8283209c453896b0e12243421a81df049e35641eb80f718b50466076876880f701b41f585210d9101b6036814100f6191c502407b823201b40a083ef00f60e043db4141828a04660368ac104722b7c08c81411aea136c3394145828a0e0403d414587d601b41ed413f8006208208cc06d059e0464036823908d214a41df4119827e08b45608118827f051403685b900da0464696817907d63634631855109be13c409f4145800601b43e4886f04320992036c22903b601b4114827504f20a142818144850b08a408c8279845a11ac294426587da0fac3a3422983b208a200ec01d0efd049e2158126846f0ef434042218672128a09fc22106fe04fc44f422983b634bc04d83870bf908862f386331a06197a10ec42b0d510866696817918c6154427883eb0faa08fc3f1420987da1e92101ca3b06f6279208cc11906fe17f20e3ca6306de27b20e0c9670e0a281c6c7890883130e7c0964183906a1f9c3fc8d8f0d5d06064b6855b05be154427884df144e20a438580ed121d05f61978afa82b308b456041538ade301c14182ec828b18041f78144828f051c1b583811399051e0a389de82a30cd42668b850d35051e1b78a52828b193c1c385428283127c56f413f93ee08fc480413d8e8a0e043a4412b903a0e04402410f821e0e0462c4117837a099408b411f88b6) (ReplayFast.packedGroup 6 0x7dc509806b07de1f12035c06b045e2b02035c9410006215c0fb8a130e721a2c0538c3509ca09bc03580ef14e2289451e836714ba0e9c30141f780060b5422387391282215c285824905b629c423481f7147a055c64142db8a16016c16ac3d5151d01ae081806b03b21f12154c00310ad0a8e63a801b0ea90a86001874c853710c41ca8b5a852f0fb42f9427b87160eb213ccb05186909ae12f8506842f10ec10b8ccf18a109a668a8d8484bf147426f827884af029c0848c4084a327144e688f504a20a144e54251929a078c1f681590f15093e16f82db05ba03b2024c2570ec1002e024800a8293107c2ec41238246000c0a4424181de2c0a038c13500061f6a00eca7b076a007453d8c9d00220e8c19a85230006174c05f8d2700e10076001884d066a342c14985d314f602cc341801d0e5e231c29e84e304be093c098813504821eea127c29714fd09062e980b3066a0044341801d118e000c426872f0a7a137464c8d0b14f60f9454080f51a4e24dc6b986451505007600e833514f60e8c291822109ae327210cc5d3093d082e00a8660831730740c542079a9a181a101c22d09cd07a65468205061224f20e9c45b035a0c320e6c0a1004106664f38363147902860f780a0832b0e7c13641838ada11ba0c0c1e1087203bc19784131a0e0fc4293852b06ae0b741dc8d1282ef1cec0568a4082af28f40568738828b1a7c0538606828303bc421413f970a127209ec7bb0c0e042434f412b954e118a019c1ed0065041614d881681eb0ef46ce4033827600ca06ec1ed095502de2178b4281430d0405040b58c4e150202ec3a30259012e02e807301720a8c0254093835e04940bb408d816e02d4489407187460bc426687a3042204ec07a405b88d209240a2401b8006006a012c2930791006e082813d0036009404680710746016c04980dd0256043409f84350636177c0ef8d59088a028c1e2824f0aa2032449784f1099a0cbc103413f821a230443b836b01de04740a08c40825704141d181e90d9d03764c6888b0de623bc18d80ef01460dac1eb84cd05c9024e46482ef0e6224e40498a6880b704f408282f5085e318c2a8854f0ab2156c1a884df09e2307c13d82df01ba04fc22f819501da04ac08684a915d609541d9859700b504fe631854f183e15442178105074604f409f81810636177c0ef80a3078a055c064418198c61544292888110c21b246838afd028334fc172413f83a6314436040dd827a0372049c0ef07ad023604684450ab60b7c2a78c1f0aa213c40c0813f012621143f886bd05f21f72049c0931b1e33d4095413f907e0bbc3ec86b3069a1faa038c01b00e21b0c09e819901bb0bbc3644071827a006c0a08071027e1d7c21a831b088a34d4329855b049e0f5c06e82df15ed04fe008813d027e060c0ccc6c906ee06620c1cc630ab60b7c2a884df085e2ccc62d81f502620f1417680c90692244a09fcc630aa2137c09e813f06ee060a0cac1d30d91060e4418d0f0dd504fe0cc86c880e3006c038409383a631443514025827a041407082e70ade041409e80e1003634ec63484450ab60b7c2a884f10136024c09f80e103061d7c18d80251a69060e4ca897906c2261209fc13d032a1b22049c13d027e060c1b1819910561fdc09586ac803704140498141027a0384223846703ee004463481c1064a111400d8105027a038463484450a9e307c2a884f1088e119c0fb80110382026c0e68b0907e2172c101836f040f0b94493834d0e3d080e1b788b6839b31a4222855b05be153c60f855109e2137c082832508ce04f40e6820304820dbc52442038542238a0e6c2031101006e2ad82df0a9e307c2a884f118d207340c0801b040e090417c87f0840f1f742e287ce812731a4049418184d6200a049c093027a111404d837b06de0602049c09b08ce041409e80e1064a050422380111846075c20383f1088a154427884df07a20dec0cc8c2116e22d44668809319b5080e460886b01da1b120e6c55b05be153c60f88450fae09043fd41c1864a119c1d082e7028a0c2c0d48206828304140e6820b074605041f6875103d21d8a0a0c20b038207341f6813d088a156c16f82190a9e04140a0831b0bbe077c05183c5040508663a086930e862e443a4420b839a0efa0e0c42f086a0702101c20b02af0ca4236413d800604f20a2c2e7111a105c250413d83b204f200dc6a50d461ac435b86af03ca006a09ec14502ae073408283a3027a07040f4c31b014613340a341cd89b204120a2c145027a0fb45a987ae83830fb43b14157827a0fb43a84145820a0e8419287d2827f20cc1b1883c827b0f94001813f027a1d340e08105028a318c2a884f109be055c6878c470bbe028c0988d2d02f208fc48b83a3126a13344e4415788d209244628377115a28940fb887302ae22f20e0c13d0d9605143a68c630aa213c42ef81311a5a05e411f86dc828b04f4631854f028a1c4c3ae414587da0f943b7413d800604f409f8145020a11a4124844703ee04fc631855109e222a42ef81311a5a05e411f8ce6828b04142348249088e07dc038413d87da04fc0828c630aa2137c217813d0282177c0ef8c47078a0324051832908da07420a0c75b07021d5a09fc105064a33ac550412b821a1862082c00307d6041403481310bbe228c0348131192e0784432410587d6))) (q (q (ReplayFast.packedGroup 6 0xe8c26684d904a20dac4eb40558006203a026c84d00a601344234053909a21642a78c1f109e1b3462e404f8e920fb4423404d96f60fb41f287490e9a11a4124812715e100e647b8931066224dc00d8ce706de0e8c096891e806f00cc29b403584062662013c0270ec100c61f58632805f000c003c61b0c2e0a5c30e802b0c1a001c364402b82b2006a013c0711199008e3d1813e8033268c541810d0e7d001e129860a800b28cc0038004801f1db425840079466001c4b78a35050a244a003c65502b21e9a002c01b145d00065e7802317e200045dc8007062e2fbc0078019171a009c02c847b18fe00ac5f68281177e0014068402b80462fc4003831717de003c0008bb900322e34013805908fa08541a5827d053e0b5c06d8bc68033000402a8bed00022ee41a5802317e206645df80e9012e0f740298baa801f00040ab8b8d057600640184007800e055c01a8b8c800f001c5fa8beb00462fc40338001177200d45c68027011201640158481037a070c11e8be9001e00bc5d583b1178e068c5f980f701be01e45f64035800e2fd45f58037009a00e40de8034809b013c5df40378122023c01b4039800e2fd45f58001177200e407b8bc68073008c5f88067040212e40cc8039089600de5f4840117e5003e0008bb9033203f40078039013900ae0268036800f00045dc802b175603f40418beb0396008c5f88067000e2e34026849501aa2efa003c001000e2fb402ac03d006303a402f402b800e2fb402a802b00622e32015c2d3005501565f581cb00462fc40338001177200c45c6804d004e022401bcc6700b100ae6ad8bf2800f2fac0e5802317e2019c0008bb903320d2c0158b8d006e001c02980311755014e17e847e806f008c5f8806717d6072c0158b8d00022ee40188bab01060bf42438cb8806b05cc5f4402b809a0b440448c67005500c60008656801f00045dc80fd001d00b60d383ac804700b40118bab00022ee41828bed06960c0c5f982cd1a6e2f1c37b8001177203dc5e7402d80022ee40168bed178e008c5d58031003200dc1758b8d07160b4406d8bce8063008c03b8baa805b008c24f8baa80472f1c5e78001177203f4011800f97e6021c0008bb9005a066401a8bed059a0d2c23880310912003c317403598522fcc5f78bcf03320ec4191851b047a03e45e3402380022ee404c8bbf00462e3404480d501be12b45f680f30716309a011c00101d22efc5dc80990332008c5f68035093631fc69c8d3317de0d6c0404039811e044a017c001177206645e78bc701ee0452000c00100a605345f7400180a62fbc0178bed000201541688b8d0072000c062839f106205fc19c82b880ab014c5f7802f00022cd459b8bc700aa2e3401c8003018a0e7c418817f083a109c50e4055979e00bc5f68001075e066402a802b01d6120411e80f9175600fc6328d75018202fc11087fd016100ae015805880a700bc5f682c300a500be0178c2917de014e0008bbf06ba0ea4128402f98522fbc0178bf31ab62eac00083af03320b2c5c6816d02e62f3c5ef8be9033a045c5f5402f98522fbc0cc8313058e014c28b8bbf06ba00ba029cc2917de014c0658bcf09160bd415340cb80063692029cbef058e0c4c00083af01960a0c1108bf1093e2eac04382fb063e146402985110325032e065805380a62fba065c34717de0b1c1898001075e06641ad83890a3e0c84287851904fe2fc41d382eb0aca0bd45d58087063d02762008be8805f143c63f82b7001e032a000c001005e03ac334402f805e00044e1809d19ba078a04ec0010072000c04e80c4805f0004017800317da0b0c5f78da5057500be01780470002065a017c001041500161ad82bc800300bc5f9800117de00145e783b102562fb415d828904420bdc5f8412b800204aa002c2cd18522fb2000c1f7066a00bc5f982c705622efc1af844100022e3401c805f179e02ec1d88005101a277c44a825d03be085a000c001179d07de0178bf300a70b1c120402f864e00bc5f78c29166a2cdc685841d084e0cd450e402f84420aa41808bf1062e0c1c4748bab00a60bd45df82d5005e0b2c0fb402f979e03ac0b6817317be2fa4017848510f22faa16ac35d033209fc2898c311a662f1a154cbed05e20ae45f782c3048309441ae8bbe833306645e741f780462e32018c2ff006100061ae80008333035c5df4197800603120c9c35b04fd055e16882cb17da04ae6148bee80d7250454882a900d626740fb812b02f6331c26f85010332065c53f412b80d62674129819308e613c4280819914fe13cc61f8c3503e204ac1cf8156832704c40fb817903261f140f8812b08b62d240fbc06b133a094c133850109be30d40fb81f102560e8c0ab419980d626746c78738825701ac4ce825310ae1ce4127856d025630d427e84dd09be043464c850114fe11cc4178197832e06643e2412b8146055c266812a83330664035899d1282094c548419988ce0b5439c8199147a0e7c4a082db10ae0fdc63b824114e10b6e4a0873907e20b6c26e8c35014613ec5558a71065203bc2aa8d0c85b7307c2328a9083331ce4001885712820d1c68184dd193234340778a71074e066452e42d583ae119c203832503ed01ae035894083ef07dc509406b8e720b54538806b11a208d454842d58a160b54542805b1a8d07de1f58a8480d7) (ReplayFast.packedGroup 6 0x1114218843318c6297c222843118c60104543407b906201ec0344041888a10c463189e906f60fb451f800b0f8d004e00984c48053010401440d3808224aa02bc04100ad004e020801281831dd43cb878f0d2a363c3b340bf951a1cd411a893c81770a6408240a9817e11ca033c0ad1b3d01964ea8a6f00ca19f41c38a7680cb019453b837b07020dbc5168a691492020c0ca4065803629da031c00915a90186030864b0d0e07641ff406195961a44017844700c219ec001800704c6094c2f780ef15ae17a42648c9b040e027c337830f0cf10186348802f091e000c003826300c619bc27e809f00c22b2a031cacb0006001c2f7824f0ada098c030809f1b0a15ec33c80430c5501860e086d08083010403085510151018603184f103e22adc030858107da037a030c1f109e2037c03080c109e22adc020801b0086169c1b7859e80c313c403085a5156e02ea031c00300c50186001806100c713c4033806300ca161427685948183034c1f280d50aa2030206ac00309e20352069c0c10aa213c400180de818302a402040678082019c054cb5b055d019e060855100ce000c27880a9144a037c278804101a6006a054c4f106a2036c05485a5156e1622054c04100360d44030857501520fb41178ac10afd0186278835100c6018455b80dc81b7018c030858f0b8612ec2bc40678aa2000c06d855109e2000c03380df09e20f9406a40678aa213c4292800301d204c426f806300ce111c07880df01d612d407383910b5103c6020801b0b322d642c740e989e2010406d80df07ca035400d846901e1037e2d5858e81b71494278806300ce036c0748ab701bd03c602080eb024e01a2075c4f10492034e1f680d281d3149427885a5156e036a073c0410aa213c455b804d06a2018c03080650aea0404122810903ba001c63d836b0b15037e25385a881b7018c03380da81bb12ec2bb40db8b12129c2c640d58e9a2adc2d840d380c601942c08ab70afe33a4113827502462f22060c00300820abc14780c081a313fc41740cb87da0152060c587156e167205dc0030b1101062be80410b7602ec2e884a9095e326406585b28177175405d80c10b8e10ac02080d10b9a10fc001824d01a217342ea81c101a503062be80030182164a068c4670afa018c030838b09ee14ac16c8103014603542e384bb01a10356684828d1ab6309c18a40bf85ba060a054c06300c212ec08180a9000d01062ea804101770f942ed4041817602fc124821d0b8e035427a85b3049202fc235806300c2019455b82450b2607942cd8227092209c402081a1174503562be80bf08d6018c033806104de09dc25d84a70b260b142e640cb956e034205fc0cb01aa15cc12385930b9a018c03383910a560b7405f40d58006174406585cd0b2615f412b85b28197032c2be40d387d61702065c0cb01a3000c2c940cb819602ee05d85828197030451285c68183018c03084bb095e326405fcab70b6502ee1f685d4816305440974091899a04ba040cd27182d01fe4188011073e10ac1d384c305e61922037c07f00de00440eb8cfc80ff020400580110856024403f834f016202ec26181c88177004426180e08163020460b828718560d3c0058011085602ec07083fb1a0101fe048800b106201fc05880bb802e0fac059c70712d2043450440b180d205b407540918102002c05880b300aa0fac04840b3985620c419380b317b102c60378ba90102002c5eb80b117b20bec04880b381660b1c5ea40b397b202cc1668bd281670a0460b40b1864e2c4c187409180aa006c4d8408189a201bc005801106b6020407d80e900fe2ed45d48bc517a22ef40698d4901e10206018816f01cd01be6ba806e80ff027c00d85ea80df086426d404582821fba005c00b008a15346ce800b008a11042158080808b01bc19a844d02fd002e00581ed00860044048804505e208c4075807f0231011604881e703de07b402180bf03fe011403481c88123136c005cd9b03da010c008800a808b004419a8073152a011467940438176010c118815b0435010e05880b303da07bc0108043000600440488b0c8177000c05881ef008602cc05f407f82d201fa059c043007e02ea021c0b30182010c26d40c1816602ee0088d6e816702c40f6818b1b3602c622380f50a99027e0f58128811f29640f48a6c8057023c601802a811f023c04f898114c6318c2a78c1f0b8a248a04fc02b0162023c1f283e912fe1ec438b8a5b013e318c41b81071241023e001836f0866111404789570e9a071c37e810711f502c630a853a815f0dac128409d80aa0e0404e409f8176091c11980e08057052c1f2867700560dcc128409d9866015204bcd0d01ee30d2048ca37004635d2018c003047500be017863d015e18ec048854f183e18fc31e83ed0bee00c42e583f1161100be017863a812318fc631863c805f000c31f863d18c6154400385e10036097c31a802b03120e0401c402b80aa16dc01786410056196a017c65b012200bc32e8c630ab60b7c0478631027220bc6b18b008123197400180070a6618c2047c3e500a902261c1837d0009021e05c80b30d4e26e40fd408384620372014c02918f9020619f828a80f31e1404f407788a604b2038c9dd13de23f437f8959021a09a202cc37711e5015647c805503e227944f1853315fa04c40518069154a)) (q (ReplayFast.packedGroup 6 0x1cd40568a39014613ec39a810d00c624f407785e9151900d63438735014e2a3449e8c3509ba137c3898501119a1e4c01a40b7814e29ec12b810900c602dc19e8d27151a03fc27e899900f3289403c40b794f60db452c40b5986a11e426e408f80c61cd4047899904a601fc51c80ef013602be05684c881570344605409b8006214a04bc0030ff2260c4c2809715fa238204bc97f012e0eec05a4097812e028c4c180b700061fe400380410aa2026c0f980c906522aac1ac409b9306000c3fc80070082154426f817b11c1025e18e80548013002461140958012130a040c009080501ee004845c80e31f9436b80ab0d49019e41987151622246a032c39d00c5001e00d8007008e001c001806500aa0024070838106de230c45a839f03fa130a032c00700aa011c1bd88aa800f01940338337003608a400380550702088460384fb0146020401583a70559019e032801b00aa00141d3852e80cb0154032800509b208a2032c22909b208a41d1800700aa019426680a300c6006c1c0803914fa1ca468e80ef0991019600d809c800f006c0af8055000e0e041b7837b009a20dc41684d900f5001e02a815f03b609241c38381000e084c026406380ca018c2fa406580e2119c004806300e2000c421892d03c229b41f283eb14ea28042238c230022291c004806b087a111c6118011064a0eec02a8b09056a0fc41068d0916dd018e04b80670136018c0208065015e041c4948041012a1542057c06700c6019414286d880c701042a8809b012e018c37480a504be262204dc0031082000c03187fb00ca006c020854f183e17143f44097800601c404b801b0082154404d8069026232d4012c4df0a72175c0fa80a3081e0094146409b81b601c204bc00310821c8c03380410ab6018c4c48929049e019204ac25f122101c60318071130e262c1bb80a51312019c1f6877b001625ec045c36900a901c6032807114ce1c84001804d00ce0104083803881130dec02a4071811201c4496408980e2019c494837707da24443b5800b06d62472038c00300e21ac4421810d02720192038c0710e4e0434536806504d213f41f58a47014602b450085d3145501c6142806480cf018c023801b1171018e101806314da076465d406380e2018c00d88b90e4628a40ef806680e3018c038801b117201942ef8c63011604c42a88d2d09e205e4044408b8f6601942ef8c630aa2066c2788089847e24a2038ca6d19760e941248469024e0cca031c0031086006c42040579aee28645084047841e006c02b80690262011c00185df0ffd015e10780470036015c2a2405b86de015202bc009008e083c00d80030dda038422381fd11ce308c4c78377014a0cd46938208808f10d40018af512fa083c00d88550e6e10d426f84f10eaa24fc04b8cfe807f023c39a400980ae0154023800900b610ac5b48b4d037e00fc5b3806316c60b0c5b0816d054a2ca417a82e100e1018e004806302da0afc594800902ca000408d80cf06b62b9c0668b5c80c7002424c8062808f011c02bc1750011011e1fe8b67007f00fc0148b62807f30a45b082cd00a900a61638054801300a40048055008e0b2c16980af064a2dfa014c2bf00aa011c168842b001200fc19282a515da026c1fe8b7d037e0364045841506b60e9c6c48b790632015c0148b3b02b62cb2004c055008e1054215841713860d7c004803f9852221a004c32700aa011c20a842b1386105c1af800905a200fc6148ad8807f015402382cb05a20ff420a842b1386105c1af835b059e10b402a808900b60fb40e8803f0bca35445768b7d16c206fc0658b17060602545bc4047953201540238ab105862acc15f835b0752002454b805b1552030402a804715620ff455e81bf155a10ac2168089059e00140a78a9f07da074401f80cb06062ad404ac0c50632025406940cb80b6116467e403f80b6116401f8ae2808f030420a842b082e0a9419289c300120d7c0238a968183015455c82c7059a2acc6148ab0815f015421582a516ed026e02d8aa905a22d52038cb61060e2b3202dc17302e22ab42028b6705a60152023c04707e90166005802a80ab016c04d80550196080c03883eb00b2030434a86f5064a02ba060c05b0196080c038804100b201541f5855b0006030419280af0e8a1dd41278342818320144a4824f11e102be2338af300b601042a78c1f07e2216a02cc05500b601042ad82df0182016c020855b0006039c02c804d12a2093c01c405980b601042ad82df01d2363c057805881d3016c020855100061fcc12f80a5015f002c05740e78dc60a14369407180b6032c3cb870100aa01042a88003102a097c4e0800b07d626cc06d814680b3016401c405b83c6032c3ca805b00aa27bc37f8003102623f44e98311137e002c12881810965016e27584b7031e016c0e08d3b00e20942002c37b0009037e49e81350fdd031e2b180c681bb10f419540d58082154426f8cdb01aa0ddc02640d582f6368205aca5501aa01ac0208551000620e438c825f144216bc03580b501b7119c1928d0881ab006c03540a5958e25cc4bb80030fee029464b81e111bd02964bb8971003625c400187f7026604dc3bc894b12e625dc21883bb0b6a083c02085510aae137c13083eb12ba2c241f886e711be25e4610829b079a029412d82b3002500161c080048083) (q (ReplayFast.packedGroup 6 0x137c0378143027604c40018063000a3074015839f0026058c05181f90d6a005441b402b801e006c000802500de0272009c447004a003c25a8013018e06aa012c00f000e002c012805500020712012c025027614dc0074025801e001c005805500020714012800f0442001c005800100560274019872a804b003c003800b00aa000402581c480430cdc031400f8002022400d800f008e22aa007c0890082000c007801b8406001a00ac0410aa214940008c4b01de1fb2007c00114760294416800f0e1d004e0d28068801f041c48a400580022d0402b8533113624ea000c3eb003600041f28005009e002c0078013144a000c00a8903121208741b58038802b018c00d80410aa21494002804f0016000400a88191a0e1aaa009c0690262002c4b588dd12be259c29984470fea092c0c284b50c860db44b1400f8026003c000890c8027004c00ac001003601a426a80408027003c0018001104d003e631854f183e1714007844718c615440028001009e004c25a824b00d21f8c0988024802700e41318001000a013c0378290801f318c2a78c1f00020f942e28908800b006c02a80410aa2137c000800300d204c4007837b0009003e05d817b109100162df8b728003003c1f2805b0002001402181f1003601042a884df009e0b8c36e871b186a004400580a30bda020c43181cc801f0f94000839d08920014021801b008215442ad804f0026002c12f800f1485004e002802a801f245c127807f01490006021801b0082154426f854f00c6003c0bd8001078a01da000c01b001e013c000805506f6001401080150036013c00580430082154426f817b026200142ad802f049e0f940098980805f001400d804f00160f945314021803601042a884df0086003c61a80a3000201541bd80050042029c017867104620392017c01b00821544021800f09be30d4053804f00aa0dec002855b049e0294694866c8043013c00ac3e50e22002c38d4013845a01c2007c04f003600140074001800a006c02780410aa2137c0218001014630d4007c05900aa0dec00283e5122d0006000801500be006c118816504350006002801b009e0004149803d001e007c02c82aa801f006c0208551008616fc09883e500aa018c1bd800509e2156c027801300b2290c388824f01de003c0524013922e12740104001803601042a8805506f6001402184df009e0004098803b02760f940bd8037122d0006017801b000a0f740b98001024a08c410d400180360f74118804f0082154402a804309be083c0c8816500020144090803f17f62eec5fc8bc9052a0a740dd8099002500fe1f280bc805f013c01781d7023d00be027804303e2001456f801b0082154402a806306f613c4627849d014a014c0d8817907ca019c5808916800b013c00d80410aa2010c01781310bae028c2df82930066050c01b8055088e001409881d3035a0694173888500d900160048004806f0e8c112402f80f2111c02a804303e2006c02781d7005e08c401b832508ce00240e0807b03fa0afc03981a91a1208dc10d82ab00e900de00d804f005e00dc01f402f89b2006c03c804303e200bc1d180b080f706dc22a808480db018c0f880410a9e307c2a8852509be03542e581f507e21044036816080e30754124809280a7075c027402f808607c400d80530bc617c403d825300e200ba029c043003601042a884df186a0232021c0031b32000c0278043038234ec0874043809e006c0018079010e004443184470012010c019808f02f2014c57c83f1153a110401089b90142030c10f405380a601042a8806309e20ddc033408f846e006c02781d7010e010c00881b3035e01cc0e789b90142030c263408780f2000c031801b0082153c60f85510a4a015404386bd0fe2341c41e4087810e17141b787e6810f0dbc04b407b8a120102027c04f00f3080c00d4077886605f2027c04f07020152027c01b0082156c0278003049a01dc1d08079012a214203cc3e507da02541cb869d0f96093c3b7407780060fac00d8069026201042a884df07da348c132404f87da1a643be8039003601042ad82df0aa213c426f8003009e03b43de403f800a015201ac36300a9005e03b80171332026c01a87d1007d01de49e809b002e266453d807700c201ec39a825700f2018a03dc09b00ee018449e8735016e044203bc077075a01dc52c8a7b002e266403d8a2506c228e203dc11100ee29645468449002e26641ce807b0492021c466822f011e159c55783f101fe0b9c2e48161184a059a047c0171332112449e8735073a01ec124809b09be340c07f8d811471021e00b8999089224f4546839d00f6092404d82590152063407f407780ee233405f80630e6a24f454682590876026c04384fb014602d2043c09b127a2a3451c80ad016901de03b82cf088213ec02e808702a501de0418017133208bc047826d00ee09ca047c063013624f451c83110e6901fe124807a802f005c04d403f89b2044200bc93d007e018c1318a8d00fe1cd400b8da680ff24f401f806304c62a3439a808f01de1f04055819f15ad00fe1318a8d127a081401f8a5908721cd40018853049e361a01fc03f0f820fbc1f48a0f1a762a2201fca8d127a026c131803f09fa0e9c00b407b88d201ea01fc2630e6a028c0568a39018229ec03f84fb007d03162e9806e8183) (ReplayFast.packedGroup 6 0x180090002001c00680090002011c00280090002003c04440058002001402f80098022004c00a80090016013c129808c802b004c00884d9002a022c025401584a60052009c0090016136400283588023001400880090016004c04b803700ae0c2404340138006001c004800b09b2004400980190036005c0464019800a014400c80ef0239006e1848015811600e2009c003000e00240058011000200540178033065e10e40f08d850a5a159c1e183c50b7d00460048021074600041f28013008a0132007c0090016093c129856d07d611bc03f400d87d6010a002c1d9000a01c40398009001609ec1d1800b0042011401640098012024c004800f0012007c01183d1003a0644004802500020fac042805304a6000c003800d04be004427e82790a0204cc0858223105d004612981d903c207d412f805d198e13742b3801b02f20254204801100ce01aa012c1d9001201a403d402380120224000401d83b2002400e801f80d2010a00ec009003a01a4029401d803a00240348084803b0024001800700d201ec129801d00f1005e0778074801313646398009002e01aa004c009003e076426c8253158d005e21b8003000e007c0ec800900020f941f684630ace15b426f84f105be005c61a8473011e099c65e813307f1007e26c83bf0001002600083e50026111c66c8009003e004401f80350119007e00083ed0081007607780ae802f05ec03e81f8801b021405680788017002c0ec8017001a002c09d853700d9002e000800b066a01b41f2801307da0194012803a801b01b4001800d0002007c1f2801303fa174c05184470002002c004801d07da009c01d401f803e0034000806f0022031417880230f45009e1f6800700b601642708076801b0004005833503b20034013806d07ca004c1f68065004b010402c823500ed003600f8239001a01b401482f118522f8200fc01700e2000c00b81d9001a0004012806d02ea007c1f680a0803f0764005801f057600ac01e8b8700aa2f32015cb8b00aa2f72012c4e7002f000c005803105462d7c0fe80170012140a006c0030019005e04f8bd0801b005c036802b05e20c0400683a303fa020200bc06d074600ac000801705e2133418083e5002608440ae84011a5d008e0248024802f01b41d1802b0002076419283ed0046005a024c187042206d418281aa805700ac03682f10746133400580490106038c1518b9900c630a460940498056000c005823917c6076401e8c048057000c015807103b200041f68007013a02840118bb6807b009c0008049026a029c12c803c805701840058031005502261f5807881070a8c602402b9782035c5ec400b800600ac1d1800b012500ae2668151092633dc05c828104623592011c0a3005601dc05080411882008a03ac07518c2102c054407d806602b401f407383b2024a038c1d909b2024a036c09303b201ba024c04900b10196022806500990156164805480c70b2c02a404d834e018a022c2e700c5008e1d5806280370e640314017812219a2003c07d000e008c01e8017003601340e08044809b01cc00d804d021a00f400b8071008a09a469d8088808b018c022806d00fb0764003c007005501b6038807300da005c038807304a601f40bc806b086e020c1f884610ace13c4677841100e9020e0dc816080fb01c4129824305ba15b403e84628047008c000407d881601d61c7806d8a5609dc16e856b19e1019e06e807e80bf0fac03d405d80f602941358078808f0fac029402387d6020a00fc01f004500961f28012802f004c1f28000802701a403e8025002601b4023801700ea000c3a6824f0ada036c0028017002601b4012805f1b0a019c005805c80d30fac000405f80be004c03688230049005e002801300da02ac02f80750136005c0318069004a0004007804705c6363c280825f0e9a08ac04c80608157005c0318069074e00d402e409b802601b4012806704aa10ec001874d013602d40234017802e011a054c56708c5005e03a8069004a004c036825301de02bc15040018002005a053c00101bd01860008060814b0004059404580020112013c001004d027e000809e8033000400c404980020122035c00100d50076000801c8143000409e409d8002051204dc00102ed026600083e081270004088408f800235a2046c00112490226000883a810f00044764085800227d2041c001104901fe00089fc80fb000450b407b800225a203cc0010e0d01de000869e80eb000439d407380022002038c0010fdd01b6000899e80d3000452040678002235202fc001150101760008a6080b700043c1405980021f3202bc0011345014e0008a1a80a300044a3404f80022992025c0011505011e000894280870004485404180021dc201fc001123100f6000885e807700043b0403780021bc2019c0010dbd00be000873e805700043a7402580022a4a00dc0010d750056000871c80270764002400f80020722003c00107da005a002c0ff00030014007801300d2001c00084d90a6e020c04e400580022c6c00780050036000c00a800d0df50056007801300d2000c09f801b000a055437d40138026001c001800f0312001403e82bd02da05ac02a83d310e20c941b84013800e01540008005001e0e040a4805d1865001600780250582006c000802500d2003c00380410aa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19501 : (runProg 6 (evenMask 217) (s19501,get4 s19501 0) p19501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h79 h84 h93 h108 h111 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u111 (R u79 (R u71 Z740 71) 79) 111)
  have u77 := (R u111 (R u79 (R u71 Z746 71) 79) 111)
  have u75 := (R u111 (R u79 (R u71 Z749 71) 79) 111)
  have u95 := (R u111 (R u79 (R u71 Z751 71) 79) 111)
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s19501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5350 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1328,(R Z5730 u124 124),Z1328,Z1328⟩,⟨(R u120 Z2914 120),(R (R Z7733 u28 28) u95 95),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4775⟩,⟨⟨(R u7 Z335 7),Z5435,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1689 65),(R Z5848 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3355,Z4885⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5532 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1951,(R (R Z6256 u28 28) u77 77),Z1951,Z1951⟩,Z3615,(R (R (R Z5001 u78 78) u100 100) u127 127)⟩,⟨⟨Z1046,Z5621,Z1046,Z1046⟩,⟨(R u44 Z2259 44),Z6672,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R Z4199 u93 93),Z5243⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5368 u115 115),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1391 u75 75),(R Z5756 u115 115),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u121 Z2960 121),Z4800⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R Z5458 u114 114),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨Z1743,(R Z5972 u80 80),Z1743,Z1743⟩,Z3422,(R (R Z4936 u78 78) u127 127)⟩,⟨⟨(R u1 Z825 1),(R (R Z5553 u93 93) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2053 u56 56),(R Z6348 u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3727,(R Z5029 u78 78)⟩,⟨⟨Z1103,(R Z5649 u127 127),Z1103,Z1103⟩,⟨(R u126 Z2388 126),(R Z6891 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z4377 u93 93),Z5264⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5391 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5784 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z3060 121),(R Z4826 u100 100)⟩,⟨⟨(R Z488 u78 78),(R Z5487 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1819,(R Z6036 u75 75),Z1819,Z1819⟩,Z3489,(R Z4953 u78 78)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z2125 121),Z6428,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3823,Z5193⟩,⟨⟨(R u7 Z1141 7),(R (R Z5671 u100 100) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2556 u114 114) u115 115),(R (R Z7252 u28 28) u75 75),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,(R Z4547 u124 124),(R (R Z5301 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5418 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1577 u15 15),(R Z5812 u124 124),(R Z1577 u15 15),(R Z1577 u15 15)⟩,(R (R Z3233 u61 61) u64 64),Z4850⟩,⟨⟨(R u44 Z564 44),(R Z5512 u93 93),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1894,(R Z6184 u75 75),Z1894,Z1894⟩,Z3566,(R (R (R Z4978 u78 78) u93 93) u127 127)⟩,⟨⟨(R u84 Z1004 84),Z5600,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 Z2243 44),(R Z6538 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3875,(R Z5220 u124 124)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5694 u100 100) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2769 u118 118),(R Z7524 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩,(R (R Z4737 u78 78) u93 93),(R (R Z5328 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5354 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1338,(R Z5736 u124 124),Z1338,Z1338⟩,⟨(R u57 Z2939 57),(R Z7743 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4783 u127 127)⟩,⟨⟨(R u7 Z339 7),(R Z5441 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1698 65),(R (R Z5858 u114 114) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3375,(R (R Z4893 u114 114) u127 127)⟩,⟨⟨Z771,(R Z5538 u93 93),Z771,Z771⟩,⟨(R Z1971 u118 118),(R Z6292 u77 77),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3620,(R (R Z5011 u78 78) u127 127)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5626 u114 114),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u44 Z2264 44),(R (R Z6783 u28 28) u80 80),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z4275,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5373,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1422 84),(R Z5762 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2964 121),Z4809⟩,⟨⟨Z453,Z5466,Z453,Z453⟩,⟨(R (R Z1761 u100 100) u114 114),Z5986,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3428,(R (R Z4940 u78 78) u100 100)⟩,⟨⟨(R u65 Z853 65),(R (R Z5560 u93 93) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2083,(R Z6362 u28 28),Z2083,Z2083⟩,Z3739,(R (R Z5036 u78 78) u114 114)⟩,⟨⟨Z1110,(R Z5655 u100 100),Z1110,Z1110⟩,⟨(R u111 (R u79 Z2434 79) 111),(R (R Z6936 u28 28) u80 80),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,(R Z4391 u93 93),(R Z5271 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5398 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1541 126),(R Z5795 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 (R u121 Z3156 121) 126),Z4834⟩,⟨⟨(R Z514 u15 15),(R Z5493 u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1825,Z6052,Z1825,Z1825⟩,Z3503,(R (R Z4961 u78 78) u115 115)⟩,⟨⟨(R Z915 u114 114),(R Z5587 u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u44 Z2140 44),Z6472,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3837,Z5201⟩,⟨⟨(R u7 Z1148 7),(R Z5676 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7333 u28 28) u77 77),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4603 u115 115),(R Z5308 u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5422 u93 93),Z247,Z247⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5822 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 (R u120 Z3305 120) 126),Z4861⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R (R Z5516 u93 93) u115 115),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1914,(R (R Z6196 u28 28) u75 75),Z1914,Z1914⟩,Z3572,(R Z4983 u78 78)⟩,⟨⟨(R u84 Z1010 84),(R Z5606 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z2247 44),(R Z6566 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3883,(R Z5224 u93 93)⟩,⟨⟨(R u121 Z1270 121),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7578 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4741 u78 78),(R Z5332 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5359 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1353,(R (R Z5742 u114 114) u127 127),Z1353,Z1353⟩,⟨(R u57 Z2947 57),(R Z7775 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4789⟩,⟨⟨(R u7 Z343 7),(R Z5445 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3382,(R (R Z4903 u124 124) u127 127)⟩,⟨⟨Z778,(R Z5543 u93 93),Z778,Z778⟩,⟨(R u7 Z1981 7),(R Z6308 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3645,(R Z5017 u78 78)⟩,⟨⟨Z1076,Z5634,Z1076,Z1076⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6841 u28 28),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,(R Z4295 u115 115),(R (R Z5252 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5380 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1428 84),Z5770,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u57 Z3020 57),(R (R Z4814 u93 93) u100 100)⟩,⟨⟨Z469,(R Z5472 u127 127),Z469,Z469⟩,⟨Z1765,Z5998,Z1765,Z1765⟩,Z3452,(R Z4944 u78 78)⟩,⟨⟨Z864,(R (R Z5566 u93 93) u114 114),Z864,Z864⟩,⟨(R u57 Z2100 57),Z6404,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3762,(R (R Z5041 u78 78) u127 127)⟩,⟨⟨(R Z1125 u118 118),(R (R Z5661 u100 100) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 Z2472 44),(R (R Z7043 u28 28) u75 75),(R u44 Z2472 44),(R u44 Z2472 44)⟩,(R Z4407 u93 93),(R Z5279 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5404 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1555,(R Z5800 u124 124),Z1555,Z1555⟩,(R u126 Z3200 126),(R Z4839 u100 100)⟩,⟨⟨Z547,(R (R Z5501 u115 115) u124 124),Z547,Z547⟩,⟨(R u44 Z1833 44),Z6116,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z3524,(R (R Z4966 u78 78) u93 93)⟩,⟨⟨(R u84 Z945 84),(R Z5591 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2183 u108 108),(R Z6498 u95 95),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3859,(R Z5207 u127 127)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R (R Z5681 u100 100) u114 114),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2719,(R (R (R Z7444 u28 28) u80 80) u95 95),Z2719,Z2719⟩,(R Z4667 u124 124),Z5314⟩⟩,⟨⟨⟨Z270,(R (R Z5426 u93 93) u115 115),Z270,Z270⟩,⟨(R Z1654 u95 95),(R (R Z5830 u115 115) u124 124),(R Z1654 u95 95),(R Z1654 u95 95)⟩,Z3319,(R Z4867 u127 127)⟩,⟨⟨(R Z620 u15 15),(R (R Z5521 u93 93) u100 100),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1922 u69 69),(R Z6212 u75 75),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3591,(R (R Z4989 u78 78) u124 124)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5611 u114 114),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u44 Z2251 44),(R Z6582 u95 95),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3987,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨Z1288,(R Z5711 u114 114),Z1288,Z1288⟩,⟨Z2825,(R Z7591 u28 28),Z2825,Z2825⟩,(R (R Z4750 u78 78) u127 127),(R (R Z5339 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5364,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1364 u28 28),(R Z5749 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2954 121),Z4795⟩,⟨⟨(R u1 Z392 1),(R Z5450 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1724,(R Z5962 u75 75),Z1724,Z1724⟩,Z3388,(R Z4930 u78 78)⟩,⟨⟨Z811,(R (R Z5549 u93 93) u124 124),Z811,Z811⟩,⟨(R u7 Z1993 7),(R Z6320 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3691,(R (R Z5024 u78 78) u115 115)⟩,⟨⟨Z1082,(R (R Z5641 u114 114) u124 124),Z1082,Z1082⟩,⟨(R u126 Z2377 126),(R Z6851 u95 95),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z4347 u114 114),Z5258⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5385 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1437 84),(R (R Z5777 u114 114) u124 124),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u57 Z3030 57),(R Z4819 u93 93)⟩,⟨⟨Z481,(R Z5482 u114 114),Z481,Z481⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6010,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,Z3469,(R Z4948 u78 78)⟩,⟨⟨(R Z887 u20 20),(R (R Z5571 u93 93) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2117 121),(R Z6416 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3776,(R (R (R Z5049 u78 78) u115 115) u124 124)⟩,⟨⟨(R u7 Z1132 7),(R Z5665 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2507,(R Z7097 u28 28),Z2507,Z2507⟩,(R Z4461 u124 124),Z5294⟩⟩,⟨⟨⟨Z163,(R (R Z5411 u115 115) u127 127),Z163,Z163⟩,⟨Z1566,(R (R Z5805 u114 114) u124 124),Z1566,Z1566⟩,(R u126 Z3206 126),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R u44 Z555 44),(R (R Z5508 u124 124) u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1876,Z6138,Z1876,Z1876⟩,Z3548,(R (R Z4971 u78 78) u93 93)⟩,⟨⟨(R u84 Z999 84),(R (R Z5596 u100 100) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2188 u108 108),Z6512,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3863,Z5211⟩,⟨⟨(R u120 Z1223 120),(R (R Z5688 u100 100) u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2757,(R (R Z7448 u28 28) u80 80),Z2757,Z2757⟩,(R (R Z4707 u115 115) u127 127),Z5320⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5431 u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1658 u80 80),(R Z5839 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z3341,(R Z4874 u124 124)⟩,⟨⟨Z654,(R (R (R Z5526 u93 93) u100 100) u114 114),Z654,Z654⟩,⟨(R u54 Z1927 54),(R Z6240 u77 77),(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3609,(R (R Z4995 u78 78) u100 100)⟩,⟨⟨Z1023,(R Z5616 u127 127),Z1023,Z1023⟩,⟨(R u44 Z2255 44),Z6606,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R (R Z4099 u78 78) u114 114),Z5237⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5719 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u115 115) u127 127),(R Z7633 u28 28),(R (R (R (R Z2877 u87 87) u103 103) u115 115) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u115 115) u127 127)⟩,Z4771,Z5343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5351 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1331,(R Z5731 u127 127),Z1331,Z1331⟩,⟨(R u120 (R u116 Z2921 116) 120),(R (R Z7734 u28 28) u95 95),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z4776⟩,⟨⟨(R u7 Z336 7),Z5436,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1692 65),(R (R Z5852 u124 124) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3357,(R Z4887 u124 124)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5533 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1954,(R (R Z6260 u77 77) u95 95),Z1954,Z1954⟩,Z3616,(R (R Z5006 u78 78) u114 114)⟩,⟨⟨Z1047,(R Z5623 u124 124),Z1047,Z1047⟩,⟨(R u44 Z2260 44),(R Z6738 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R Z4247 u124 124),(R Z5245 u124 124)⟩⟩,⟨⟨⟨Z35,Z5369,Z35,Z35⟩,⟨(R (R Z1392 u75 75) u95 95),Z5757,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,(R u121 Z2961 121),(R Z4801 u100 100)⟩,⟨⟨Z440,(R Z5459 u115 115),Z440,Z440⟩,⟨Z1756,Z5976,Z1756,Z1756⟩,Z3424,(R Z4937 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5555 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2055 u56 56),Z6352,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3733,(R (R Z5030 u78 78) u114 114)⟩,⟨⟨Z1105,(R (R Z5652 u124 124) u127 127),Z1105,Z1105⟩,⟨(R u126 Z2391 126),(R Z6920 u77 77),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z4379 u93 93),(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5395 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5785 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),Z4827⟩,⟨⟨(R Z489 u78 78),(R Z5488 u114 114),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u44 Z1820 44),(R Z6040 u77 77),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z3498,(R (R Z4954 u78 78) u100 100)⟩,⟨⟨(R u84 Z902 84),(R (R Z5582 u93 93) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 Z2126 121),Z6448,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3830,Z5195⟩,⟨⟨(R u7 Z1143 7),(R Z5673 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u54 Z2566 54),(R (R Z7258 u75 75) u95 95),(R u54 Z2566 54),(R u54 Z2566 54)⟩,(R Z4567 u114 114),(R (R Z5302 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5419 u93 93) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1606,(R Z5813 u127 127),Z1606,Z1606⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z4853 u114 114)⟩,⟨⟨Z586,(R Z5513 u93 93),Z586,Z586⟩,⟨Z1902,(R Z6188 u75 75),Z1902,Z1902⟩,Z3568,(R (R Z4979 u78 78) u100 100)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5601,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u44 Z2244 44),(R Z6542 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3880,(R Z5221 u127 127)⟩,⟨⟨(R u57 Z1245 57),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2770 u118 118),(R Z7526 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4738 u78 78),(R Z5329 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5355 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1339,(R Z5737 u127 127),Z1339,Z1339⟩,⟨(R u57 Z2940 57),(R Z7749 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4785 u93 93)⟩,⟨⟨(R u7 Z340 7),(R Z5442 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1700 65),(R (R Z5859 u114 114) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3376,(R (R Z4896 u115 115) u124 124)⟩,⟨⟨Z772,(R (R Z5540 u93 93) u124 124),Z772,Z772⟩,⟨(R Z1974 u118 118),(R Z6296 u80 80),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3633,(R Z5012 u78 78)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5630 u124 124),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2295,(R (R Z6784 u80 80) u95 95),Z2295,Z2295⟩,Z4279,(R Z5249 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5375,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1423,(R Z5766 u124 124),Z1423,Z1423⟩,(R u126 (R u121 Z2997 121) 126),(R Z4811 u124 124)⟩,⟨⟨Z456,(R Z5467 u114 114),Z456,Z456⟩,⟨(R (R Z1762 u100 100) u114 114),Z5988,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3443,(R Z4941 u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z5562 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2086 57),(R Z6368 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3741,(R (R Z5037 u78 78) u115 115)⟩,⟨⟨Z1114,(R Z5656 u100 100),Z1114,Z1114⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z6961 u28 28),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,(R (R Z4399 u93 93) u114 114),Z5273⟩⟩,⟨⟨⟨Z87,Z5399,Z87,Z87⟩,⟨(R u126 Z1544 126),(R Z5796 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z3195 126),(R Z4836 u124 124)⟩,⟨⟨(R Z515 u15 15),(R Z5495 u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u44 Z1827 44),Z6060,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z3505,(R Z4962 u78 78)⟩,⟨⟨Z935,(R Z5588 u100 100),Z935,Z935⟩,⟨(R u44 Z2151 44),Z6492,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3839,(R Z5202 u114 114)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5678 u100 100) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2632,(R (R Z7362 u77 77) u95 95),Z2632,Z2632⟩,(R Z4631 u115 115),(R Z5309 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5423 u93 93),Z267,Z267⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5824 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u126 Z3306 126),(R Z4862 u114 114)⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z5517 u93 93),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z6200 u75 75) u95 95),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3574,(R Z4984 u78 78)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5607 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u44 Z2248 44),(R Z6572 u95 95),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3885,(R Z5227 u93 93)⟩,⟨⟨(R u121 Z1271 121),(R (R Z5703 u100 100) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7588 u28 28) u95 95),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R (R Z4745 u78 78) u114 114),(R Z5333 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5361 u100 100) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1358,(R (R Z5745 u115 115) u124 124),Z1358,Z1358⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7777 u95 95),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4791⟩,⟨⟨(R u7 Z344 7),(R Z5446 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1712,(R (R Z5871 u124 124) u127 127),Z1712,Z1712⟩,Z3384,(R Z4921 u78 78)⟩,⟨⟨(R Z779 u15 15),(R Z5544 u93 93),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u7 Z1984 7),(R (R Z6312 u28 28) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3647,(R (R Z5019 u78 78) u124 124)⟩,⟨⟨Z1077,(R Z5636 u124 124),Z1077,Z1077⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6843 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R Z4307 u124 124),(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5381 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1431 84),(R Z5772 u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z3021 57),(R Z4815 u93 93)⟩,⟨⟨Z470,Z5474,Z470,Z470⟩,⟨Z1768,Z6002,Z1768,Z1768⟩,Z3454,(R Z4945 u78 78)⟩,⟨⟨Z873,(R (R Z5567 u93 93) u115 115),Z873,Z873⟩,⟨(R u57 Z2102 57),Z6408,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3763,(R (R Z5043 u78 78) u114 114)⟩,⟨⟨(R Z1126 u118 118),(R (R Z5662 u100 100) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7058 u28 28) u77 77),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,(R (R Z4415 u93 93) u124 124),(R Z5286 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5406 u114 114) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1557,(R Z5801 u127 127),Z1557,Z1557⟩,(R u126 Z3202 126),(R Z4840 u100 100)⟩,⟨⟨(R u44 Z550 44),(R (R Z5502 u115 115) u127 127),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u44 Z1836 44),Z6120,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z3545,(R (R (R Z4967 u78 78) u93 93) u100 100)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u115 115),(R (R Z5592 u100 100) u114 114),(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,⟨(R Z2185 u108 108),(R Z6500 u95 95),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3860,(R Z5208 u93 93)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R (R Z5685 u100 100) u124 124),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u54 Z2722 54),(R (R Z7445 u28 28) u80 80),(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R (R Z4675 u114 114) u115 115),(R Z5315 u100 100)⟩⟩,⟨⟨⟨Z292,(R Z5427 u93 93),Z292,Z292⟩,⟨(R (R Z1655 u80 80) u95 95),(R (R Z5831 u115 115) u127 127),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,Z3325,Z4869⟩,⟨⟨(R Z621 u15 15),(R (R Z5522 u93 93) u100 100),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6216 u75 75),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3593,(R (R Z4990 u78 78) u127 127)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5612 u115 115),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u44 Z2252 44),(R Z6584 u95 95),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R Z4043 u124 124),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨Z1296,Z5713,Z1296,Z1296⟩,⟨Z2836,(R Z7592 u28 28),Z2836,Z2836⟩,Z4768,(R Z5340 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5365,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1388 u75 75) u95 95),(R (R Z5752 u124 124) u127 127),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,(R u121 Z2955 121),(R Z4797 u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R Z5452 u100 100) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1726,(R Z5964 u75 75),Z1726,Z1726⟩,Z3412,(R (R Z4931 u78 78) u114 114)⟩,⟨⟨(R u1 Z814 1),(R (R Z5550 u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),(R Z6324 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3692,(R Z5025 u78 78)⟩,⟨⟨(R u54 Z1083 54),(R (R Z5642 u114 114) u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u126 Z2380 126),Z6856,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R Z4363 u124 124),Z5260⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5388 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1443 u124 124),(R (R Z5778 u114 114) u127 127),(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R u57 Z3031 57),(R (R Z4820 u93 93) u114 114)⟩,⟨⟨Z482,(R Z5483 u115 115),Z482,Z482⟩,⟨(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),Z6012,(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115)⟩,Z3470,(R (R Z4950 u78 78) u124 124)⟩,⟨⟨(R u84 Z891 84),(R (R Z5573 u93 93) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 Z2119 121),Z6418,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3780,(R (R Z5052 u78 78) u124 124)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5666 u100 100) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2509 57),(R Z7108 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4463 u124 124),(R Z5296 u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5413 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1568,(R (R Z5806 u114 114) u127 127),Z1568,Z1568⟩,(R u126 Z3209 126),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨Z557,(R (R Z5509 u93 93) u100 100),Z557,Z557⟩,⟨Z1879,(R (R Z6172 u75 75) u77 77),Z1879,Z1879⟩,Z3550,(R (R (R Z4973 u78 78) u93 93) u114 114)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5597 u100 100) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2189,Z6532,Z2189,Z2189⟩,Z3864,Z5215⟩,⟨⟨(R u120 (R u84 Z1226 84) 120),(R Z5689 u100 100),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2761,(R (R Z7453 u80 80) u95 95),Z2761,Z2761⟩,(R Z4715 u124 124),(R Z5325 u124 124)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z5432,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1659,(R (R Z5841 u114 114) u124 124),Z1659,Z1659⟩,Z3351,(R Z4881 u124 124)⟩,⟨⟨Z657,(R (R Z5528 u93 93) u100 100),Z657,Z657⟩,⟨Z1928,(R Z6244 u77 77),Z1928,Z1928⟩,Z3610,(R (R (R Z4996 u78 78) u100 100) u114 114)⟩,⟨⟨Z1025,Z5617,Z1025,Z1025⟩,⟨(R u44 Z2256 44),Z6610,(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R (R Z4103 u78 78) u115 115),Z5239⟩,⟨⟨Z1319,(R Z5720 u115 115),Z1319,Z1319⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7644 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R Z4772 u100 100),Z5344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5352 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1336,(R Z5732 u114 114),Z1336,Z1336⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z7736 u28 28) u95 95),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4778 u114 114)⟩,⟨⟨(R u7 Z337 7),(R Z5437 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3372,(R Z4888 u127 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5535 u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1957,(R Z6272 u77 77),Z1957,Z1957⟩,Z3618,(R Z5008 u78 78)⟩,⟨⟨Z1049,(R Z5624 u127 127),Z1049,Z1049⟩,⟨(R u44 Z2261 44),(R (R Z6754 u28 28) u75 75),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R Z4259 u93 93),(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5371 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1393 u75 75) u95 95),(R Z5759 u124 124),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,(R u121 Z2962 121),Z4806⟩,⟨⟨Z446,Z5460,Z446,Z446⟩,⟨(R (R Z1759 u100 100) u114 114),Z5980,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z3425,(R (R Z4938 u78 78) u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z5557 u93 93) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 Z2070 120),Z6356,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3735,(R Z5032 u78 78)⟩,⟨⟨Z1107,(R Z5653 u100 100),Z1107,Z1107⟩,⟨(R Z2396 u78 78),(R (R Z6922 u28 28) u77 77),(R Z2396 u78 78),(R Z2396 u78 78)⟩,(R Z4383 u93 93),(R Z5267 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5396 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5788 u124 124) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4828⟩,⟨⟨(R Z491 u78 78),Z5490,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1822,(R Z6044 u80 80),Z1822,Z1822⟩,Z3500,(R Z4958 u78 78)⟩,⟨⟨(R u84 Z904 84),(R (R Z5583 u93 93) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z2128 121),Z6452,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3833,(R Z5196 u100 100)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5674 u100 100) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u54 Z2567 54),(R (R (R Z7297 u28 28) u77 77) u80 80),(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R Z4571 u115 115),(R (R Z5305 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5420 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1614,(R (R Z5816 u124 124) u127 127),Z1614,Z1614⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z4857 u124 124)⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z5514 u93 93),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1903,(R Z6192 u75 75),Z1903,Z1903⟩,Z3569,(R Z4980 u78 78)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5602 u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u44 Z2245 44),(R Z6548 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3881,(R Z5222 u93 93)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7531 u95 95),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R (R Z4739 u78 78) u100 100),(R Z5330 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5356 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1340,(R Z5739 u114 114),Z1340,Z1340⟩,⟨(R u57 Z2941 57),(R Z7769 u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4786⟩,⟨⟨(R u7 Z341 7),(R Z5443 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3378,(R Z4899 u124 124)⟩,⟨⟨Z774,(R (R Z5541 u93 93) u127 127),Z774,Z774⟩,⟨(R Z1975 u118 118),(R Z6300 u80 80),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3641,(R Z5014 u78 78)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z5631 u127 127),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6808 u28 28),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z4283,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5376 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1425 84),(R Z5767 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4812 u127 127)⟩,⟨⟨Z459,Z5469,Z459,Z459⟩,⟨(R Z1763 u114 114),(R Z5990 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z3445,(R Z4942 u78 78)⟩,⟨⟨(R u65 Z856 65),(R (R Z5564 u93 93) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),Z6370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3756,(R Z5038 u78 78)⟩,⟨⟨Z1119,(R (R Z5657 u100 100) u114 114),Z1119,Z1119⟩,⟨(R (R u111 (R Z2448 u103 103) 111) u127 127),Z6965,(R (R u111 (R Z2448 u103 103) 111) u127 127),(R (R u111 (R Z2448 u103 103) 111) u127 127)⟩,(R (R Z4403 u93 93) u115 115),(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5401 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5797 u115 115),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,(R u126 Z3198 126),(R Z4837 u127 127)⟩,⟨⟨(R Z518 u15 15),(R (R Z5497 u114 114) u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u44 Z1829 44),(R Z6062 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z3519,(R (R Z4964 u78 78) u124 124)⟩,⟨⟨(R Z938 u20 20),(R Z5589 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6494 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3854,Z5204⟩,⟨⟨Z1182,(R (R Z5679 u100 100) u127 127),Z1182,Z1182⟩,⟨(R Z2634 u52 52),(R Z7404 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4643 u124 124),(R (R Z5312 u124 124) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5424 u93 93),Z268,Z268⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5826 u114 114) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3317,Z4864⟩,⟨⟨Z605,(R (R Z5519 u93 93) u124 124),Z605,Z605⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6202 u75 75),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z3575,(R (R Z4985 u78 78) u114 114)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5608,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u44 Z2249 44),(R Z6576 u95 95),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3886,(R (R Z5229 u93 93) u114 114)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5704 u100 100) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7589 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4747 u78 78),(R (R Z5334 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5362 u100 100) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1360,(R (R Z5746 u115 115) u127 127),Z1360,Z1360⟩,⟨(R u121 Z2949 121),Z7798,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4792⟩,⟨⟨Z387,(R Z5447 u100 100),Z387,Z387⟩,⟨Z1715,Z5956,Z1715,Z1715⟩,Z3385,(R (R Z4925 u78 78) u100 100)⟩,⟨⟨(R Z780 u15 15),(R (R Z5545 u93 93) u114 114),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u7 Z1987 7),(R (R Z6316 u80 80) u95 95),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3663,(R (R Z5020 u78 78) u127 127)⟩,⟨⟨Z1079,(R Z5637 u127 127),Z1079,Z1079⟩,⟨(R u111 Z2332 111),(R Z6848 u95 95),(R u111 Z2332 111),(R u111 Z2332 111)⟩,(R Z4311 u127 127),(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5383,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1432,(R Z5773 u127 127),Z1432,Z1432⟩,(R u57 Z3022 57),(R Z4816 u93 93)⟩,⟨⟨Z476,(R Z5475 u114 114),Z476,Z476⟩,⟨Z1773,Z6006,Z1773,Z1773⟩,Z3456,(R (R Z4946 u78 78) u114 114)⟩,⟨⟨Z882,(R Z5568 u93 93),Z882,Z882⟩,⟨(R u121 Z2112 121),(R Z6410 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3764,(R (R (R Z5045 u78 78) u114 114) u124 124)⟩,⟨⟨(R Z1127 u118 118),(R Z5663 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u111 Z2482 111),(R (R Z7072 u28 28) u80 80),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z4429,(R Z5290 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5407 u114 114) u127 127),Z141,Z141⟩,⟨Z1560,(R (R Z5802 u114 114) u115 115),Z1560,Z1560⟩,(R u126 Z3203 126),(R Z4841 u100 100)⟩,⟨⟨Z551,(R Z5504 u124 124),Z551,Z551⟩,⟨Z1871,(R Z6130 u28 28),Z1871,Z1871⟩,Z3546,(R (R Z4968 u78 78) u93 93)⟩,⟨⟨(R u84 Z997 84),(R (R Z5593 u100 100) u115 115),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2186 u108 108),Z6502,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3861,Z5209⟩,⟨⟨(R u84 Z1219 84),(R (R Z5686 u100 100) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u54 Z2723 54),(R (R Z7446 u28 28) u80 80),(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R (R Z4687 u114 114) u124 124),Z5316⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z5429 u93 93) u124 124),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R (R Z1656 u80 80) u95 95),(R Z5833 u124 124),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,Z3326,(R Z4870 u114 114)⟩,⟨⟨(R Z625 u15 15),(R (R Z5523 u93 93) u100 100),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1924,(R Z6232 u75 75),Z1924,Z1924⟩,Z3595,(R (R Z4991 u78 78) u100 100)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5613,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u44 Z2253 44),(R Z6600 u95 95),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R Z4059 u78 78),(R Z5235 u100 100)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5715 u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2837,(R Z7596 u28 28),Z2837,Z2837⟩,Z4769,Z5341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5366,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1389 u95 95),Z5754,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u121 Z2956 121),(R Z4798 u127 127)⟩,⟨⟨(R u65 Z421 65),(R (R Z5453 u100 100) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1728,(R Z5968 u77 77),Z1728,Z1728⟩,Z3413,(R Z4933 u78 78)⟩,⟨⟨(R u1 Z817 1),(R Z5551 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2030,(R Z6328 u80 80),Z2030,Z2030⟩,Z3708,(R (R Z5027 u78 78) u124 124)⟩,⟨⟨Z1088,(R (R Z5645 u115 115) u124 124),Z1088,Z1088⟩,⟨(R u126 Z2382 126),Z6858,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R Z4371 u93 93),Z5261⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5389 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1461,(R (R Z5781 u115 115) u124 124),Z1461,Z1461⟩,(R u57 Z3032 57),(R (R Z4824 u93 93) u124 124)⟩,⟨⟨Z486,Z5484,Z486,Z486⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z6026,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,Z3471,(R (R Z4951 u78 78) u127 127)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 Z2121 121),Z6420,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3787,(R (R Z5053 u78 78) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R Z5668 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2550 121),(R (R (R Z7192 u28 28) u75 75) u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4495 u100 100) u115 115),(R Z5297 u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5414 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1571,(R (R Z5809 u115 115) u124 124),Z1571,Z1571⟩,(R u126 (R Z3210 u118 118) 126),(R (R Z4848 u100 100) u127 127)⟩,⟨⟨(R u44 Z559 44),(R Z5510 u93 93),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1885,(R (R Z6176 u75 75) u80 80),Z1885,Z1885⟩,Z3563,(R (R Z4975 u78 78) u93 93)⟩,⟨⟨(R u84 Z1002 84),Z5598,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 Z2198 44),(R (R Z6534 u28 28) u95 95),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3866,(R Z5216 u114 114)⟩,⟨⟨Z1235,(R (R Z5691 u100 100) u124 124),Z1235,Z1235⟩,⟨(R Z2766 u118 118),(R (R Z7454 u80 80) u95 95),(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R Z4734 u78 78),(R Z5326 u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5433,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u1 Z1666 1),(R (R Z5842 u114 114) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3352,(R Z4882 u127 127)⟩,⟨⟨Z663,(R (R (R Z5530 u93 93) u100 100) u124 124),Z663,Z663⟩,⟨Z1931,(R Z6248 u77 77),Z1931,Z1931⟩,Z3613,(R (R Z4998 u78 78) u100 100)⟩,⟨⟨Z1032,Z5618,Z1032,Z1032⟩,⟨(R u44 Z2257 44),Z6626,(R u44 Z2257 44),(R u44 Z2257 44)⟩,(R (R Z4115 u78 78) u124 124),Z5240⟩,⟨⟨Z1320,(R Z5723 u124 124),Z1320,Z1320⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7652 u95 95),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4773,Z5345⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5353 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1337,Z5734,Z1337,Z1337⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7741 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R Z4782 u124 124)⟩,⟨⟨(R u7 Z338 7),Z5439,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3373,(R (R Z4892 u114 114) u124 124)⟩,⟨⟨Z770,(R (R Z5536 u93 93) u114 114),Z770,Z770⟩,⟨Z1963,(R Z6276 u77 77),Z1963,Z1963⟩,Z3619,(R (R Z5010 u78 78) u124 124)⟩,⟨⟨Z1056,Z5625,Z1056,Z1056⟩,⟨(R u44 Z2262 44),(R Z6779 u80 80),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z4263,(R Z5247 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5372 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1421,(R Z5760 u127 127),Z1421,Z1421⟩,(R u121 Z2963 121),(R Z4807 u114 114)⟩,⟨⟨Z452,(R Z5463 u127 127),Z452,Z452⟩,⟨(R Z1760 u100 100),Z5984,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3427,(R Z4939 u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5558 u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6360,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3737,(R (R Z5034 u78 78) u124 124)⟩,⟨⟨Z1108,(R Z5654 u100 100),Z1108,Z1108⟩,⟨(R u111 Z2428 111),(R Z6926 u77 77),(R u111 Z2428 111),(R u111 Z2428 111)⟩,(R Z4387 u93 93),Z5270⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5397 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1539 126),(R Z5794 u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4832 u114 114)⟩,⟨⟨(R Z492 u78 78),(R Z5492 u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u44 Z1823 44),Z6048,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z3501,(R (R Z4960 u78 78) u114 114)⟩,⟨⟨Z907,(R (R (R Z5586 u93 93) u124 124) u127 127),Z907,Z907⟩,⟨Z2136,(R Z6460 u95 95),Z2136,Z2136⟩,Z3835,Z5197⟩,⟨⟨(R u7 Z1146 7),(R (R Z5675 u100 100) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u54 Z2579 54),(R (R Z7322 u28 28) u77 77),(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z4583 u124 124),(R (R Z5306 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5421 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5821 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 (R u120 Z3304 120) 126),Z4859⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R (R Z5515 u93 93) u114 114),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1905,(R (R Z6194 u28 28) u75 75),Z1905,Z1905⟩,Z3570,(R Z4981 u78 78)⟩,⟨⟨(R u84 Z1007 84),Z5604,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u44 Z2246 44),(R Z6550 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3882,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R u121 Z1265 121),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7568 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4740 u78 78),(R Z5331 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5357 u100 100) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1341,(R (R Z5741 u114 114) u124 124),Z1341,Z1341⟩,⟨(R u57 Z2946 57),(R Z7771 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4787 u100 100)⟩,⟨⟨(R u7 Z342 7),(R Z5444 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1703 65),(R (R Z5864 u115 115) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3380,(R Z4900 u127 127)⟩,⟨⟨Z777,(R Z5542 u93 93),Z777,Z777⟩,⟨(R Z1976 u118 118),(R Z6304 u80 80),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3642,(R (R Z5015 u78 78) u114 114)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5632 u114 114),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6840 u28 28),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,(R Z4291 u114 114),(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5378,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1426,(R Z5768 u114 114),Z1426,Z1426⟩,(R u57 Z3019 57),(R Z4813 u93 93)⟩,⟨⟨Z462,(R Z5471 u124 124),Z462,Z462⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5996 u95 95),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3451,(R Z4943 u78 78)⟩,⟨⟨Z859,(R (R Z5565 u93 93) u127 127),Z859,Z859⟩,⟨(R u57 Z2095 57),Z6400,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3759,(R (R Z5040 u78 78) u124 124)⟩,⟨⟨(R Z1124 u118 118),(R Z5659 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2454,(R Z7001 u95 95),Z2454,Z2454⟩,(R Z4405 u93 93),(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5402 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1554,Z5798,Z1554,Z1554⟩,(R u126 Z3199 126),(R Z4838 u100 100)⟩,⟨⟨Z546,(R (R Z5498 u114 114) u127 127),Z546,Z546⟩,⟨Z1831,(R Z6068 u95 95),Z1831,Z1831⟩,Z3521,(R (R Z4965 u78 78) u127 127)⟩,⟨⟨(R Z940 u20 20),(R Z5590 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2180,(R Z6496 u28 28),Z2180,Z2180⟩,Z3858,(R Z5206 u124 124)⟩,⟨⟨(R Z1203 u20 20),(R Z5680 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2635 u52 52),(R (R Z7413 u28 28) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4655 u115 115),(R Z5313 u93 93)⟩⟩,⟨⟨⟨Z269,(R (R Z5425 u93 93) u114 114),Z269,Z269⟩,⟨(R (R Z1653 u80 80) u95 95),(R (R Z5827 u114 114) u127 127),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,Z3318,(R Z4866 u124 124)⟩,⟨⟨Z609,(R (R Z5520 u93 93) u127 127),Z609,Z609⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6208 u75 75),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z3589,(R Z4987 u78 78)⟩,⟨⟨(R u84 Z1013 84),Z5610,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u44 Z2250 44),(R Z6580 u95 95),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3985,(R Z5231 u93 93)⟩,⟨⟨(R u121 Z1277 121),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7590 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R Z4749 u78 78) u124 124),(R (R Z5338 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5363,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1363 u28 28),(R Z5748 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2952 121),(R Z4793 u114 114)⟩,⟨⟨(R u1 Z389 1),(R (R Z5448 u100 100) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1723,Z5958,Z1723,Z1723⟩,Z3386,(R Z4926 u78 78)⟩,⟨⟨(R Z783 u15 15),(R Z5547 u93 93),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u7 Z1990 7),(R Z6318 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3689,(R (R Z5023 u78 78) u114 114)⟩,⟨⟨(R u54 Z1080 54),(R Z5639 u114 114),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2346 u77 77),(R Z6849 u95 95),(R Z2346 u77 77),(R Z2346 u77 77)⟩,(R Z4313 u93 93),(R (R Z5257 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5384 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1434 84),(R Z5775 u114 114),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u57 Z3029 57),(R Z4817 u93 93)⟩,⟨⟨Z480,(R Z5480 u127 127),Z480,Z480⟩,⟨Z1787,Z6008,Z1787,Z1787⟩,Z3458,(R (R Z4947 u78 78) u115 115)⟩,⟨⟨Z884,(R (R Z5570 u93 93) u124 124),Z884,Z884⟩,⟨(R u121 Z2115 121),(R Z6412 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3775,(R (R (R Z5046 u78 78) u114 114) u127 127)⟩,⟨⟨(R Z1128 u118 118),(R Z5664 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z7077 u80 80),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,(R Z4451 u115 115),(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5410 u115 115) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1564,(R Z5803 u114 114),Z1564,Z1564⟩,(R u126 Z3205 126),(R Z4842 u100 100)⟩,⟨⟨(R u44 Z553 44),(R Z5505 u127 127),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1873,(R Z6136 u95 95),Z1873,Z1873⟩,Z3547,(R (R Z4969 u78 78) u93 93)⟩,⟨⟨(R u84 Z998 84),(R Z5594 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2187,Z6506,Z2187,Z2187⟩,Z3862,(R Z5210 u100 100)⟩,⟨⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5687 u100 100) u114 114),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2735,(R (R Z7447 u28 28) u80 80),Z2735,Z2735⟩,(R (R Z4703 u115 115) u124 124),Z5319⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R Z5430 u93 93) u127 127),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R (R Z1657 u80 80) u95 95),(R (R Z5837 u124 124) u127 127),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,Z3333,Z4872⟩,⟨⟨Z653,(R (R Z5525 u93 93) u100 100),Z653,Z653⟩,⟨Z1925,(R (R Z6236 u77 77) u80 80),Z1925,Z1925⟩,Z3596,(R (R Z4992 u78 78) u100 100)⟩,⟨⟨(R u84 Z1017 84),(R Z5615 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u44 Z2254 44),Z6602,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R (R Z4067 u78 78) u93 93),Z5236⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5716 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2839,(R Z7597 u95 95),Z2839,Z2839⟩,(R Z4770 u93 93),Z5342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5367 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1390 u75 75) u95 95),(R Z5755 u114 114),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,(R u121 Z2957 121),(R Z4799 u93 93)⟩,⟨⟨(R u65 Z422 65),Z5454,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1734,(R Z5970 u80 80),Z1734,Z1734⟩,Z3415,(R (R Z4935 u78 78) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z5552 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2052,(R Z6332 u80 80),Z2052,Z2052⟩,Z3725,(R (R Z5028 u78 78) u127 127)⟩,⟨⟨(R u54 Z1089 54),(R Z5648 u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u126 Z2386 126),Z6864,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R (R Z4375 u93 93) u100 100),(R Z5262 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5390,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5782 u115 115) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z3033 57),(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R Z487 u78 78),(R Z5486 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),Z6028,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115)⟩,Z3472,(R (R Z4952 u78 78) u93 93)⟩,⟨⟨Z895,(R (R (R Z5576 u93 93) u114 114) u127 127),Z895,Z895⟩,⟨(R u121 Z2123 121),Z6424,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3789,(R (R (R Z5056 u78 78) u124 124) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5670 u100 100) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2551 121),(R (R Z7217 u28 28) u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4535 u115 115),(R Z5299 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z5417 u124 124) u127 127),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R Z1574 u15 15),(R (R Z5810 u115 115) u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),Z4849⟩,⟨⟨(R u44 Z561 44),(R Z5511 u93 93),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1888,(R Z6180 u75 75),Z1888,Z1888⟩,Z3564,(R (R (R Z4977 u78 78) u93 93) u124 124)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5599,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z6536 u28 28) u95 95),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3868,Z5218⟩,⟨⟨(R u57 Z1239 57),(R (R Z5692 u100 100) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2767 u118 118),(R Z7491 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R Z4735 u78 78),(R Z5327 u93 93)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5434,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u1 Z1672 1),(R (R Z5845 u115 115) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3353,(R Z4883 u114 114)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5531 u93 93) u100 100) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1937,(R Z6252 u77 77),Z1937,Z1937⟩,Z3614,(R (R (R Z5000 u78 78) u100 100) u124 124)⟩,⟨⟨Z1044,(R Z5619 u114 114),Z1044,Z1044⟩,⟨(R u44 Z2258 44),Z6634,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z4191,(R Z5241 u114 114)⟩,⟨⟨Z1322,(R Z5724 u127 127),Z1322,Z1322⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7697 u95 95),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4774,(R Z5346 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19501 ok19501)
