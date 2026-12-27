import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s38947 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 10847144912193109417990) (lf 9150611964845915668504) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 1053962172457893952) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081637) (lf 138002266832970) (lf 16712081637) (lf 16712081637))) (node (node (lf 614411) (lf 3408255) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1035947772606201900) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 125359359737956) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 828743704692031500) (lf 1974385) (lf 1974385))) (node (node (lf 1728659) (lf 136347495383051) (lf 1728659) (lf 1728659)) (node (lf 9002857885867424759956) (lf 1080983769416859700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 137998104789004) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130777) (lf 972878685991010346) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375612447) (lf 7084360455804573614104) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 8855473083357955145782) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958062288) (lf 1103478676869480486) (lf 123709958062288) (lf 123709958062288)) (lf 3162395))) (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 1450149) (lf 8633886968994110799916) (lf 1450149) (lf 1450149)) (node (lf 14564270279) (lf 9150639008433912496192) (lf 14564270279) (lf 14564270279)) (node (lf 131407546245347) (lf 1103496271203270726) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1417357) (lf 1080947480969019403) (lf 1417357) (lf 1417357)) (node (lf 35737416605713) (lf 9150638997438796218412) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434569) (lf 1053967672163516516) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419117745) (lf 936849886958714892) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14429659283) (lf 1035945568885194759) (lf 14429659283) (lf 14429659283)) (node (lf 12282388647) (lf 9150666023434607001652) (lf 12282388647) (lf 12282388647)) (node (lf 66526426882073) (lf 1103472078591655956) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986864223) (lf 107764891713604) (lf 7986864223) (lf 7986864223))) (node (node (lf 1335331) (lf 8633895965198249279512) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 123158724673594) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1130525563401519142) (lf 15369789603) (lf 15369789603)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715875) (lf 119858310627372) (lf 129204361715875) (lf 129204361715875)) (node (lf 1486246156383641610) (lf 1053965471529648200) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16175177901) (lf 101164196823048) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433759) (lf 1116987274916986924) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 123157382381620) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353737) (lf 9150639029324633423974) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 828755800259641370) (lf 2056419) (lf 2056419))) (node (node (lf 1261056276323049492) (lf 131956428857456) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 136902151184565) (lf 8855301946572114755638) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454570648) (lf 1130514567479771162) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227907) (lf 1071971072872398928) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 8412580072309605793816) (lf 1351717) (lf 1351717)) (node (lf 6778560517) (lf 136354072559674) (lf 6778560517) (lf 6778560517)) (node (lf 61029808365639) (lf 138001058758704) (lf 61029808365639) (lf 61029808365639)) (lf 3244337))) (node (node (node (lf 9739988966106397196292) (lf 3424627) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 7896107278036934131756) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906513093) (lf 1080983771698561110) (lf 15906513093) (lf 15906513093)) (node (lf 7449960527) (lf 891817188951375880) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456909) (lf 1026920777309929479) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 1008916279773954100) (lf 3959840787) (lf 3959840787)) (node (lf 679957) (lf 138001058430984) (lf 679957) (lf 679957)) (node (lf 974903) (lf 1071961175925571620) (lf 974903) (lf 974903))) (node (node (lf 10671579283) (lf 1117024657037197323) (lf 10671579283) (lf 10671579283)) (node (lf 1581245) (lf 123159933534262) (lf 1581245) (lf 1581245)) (node (lf 123710025195735) (lf 138003608223776) (lf 123710025195735) (lf 123710025195735)) (lf 3260681)) (node (node (lf 11611185285) (lf 8634040080386325397528) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 981894682815037504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 134703329247300) (lf 131407143526567) (lf 131407143526567)) (lf 3473723)))) (node (node (node (node (lf 286727) (lf 3260747) (lf 286727) (lf 286727)) (node (lf 15503646887) (lf 8855491081263790243864) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 1035951072483262528) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876169) (lf 138003609010270) (lf 1876169) (lf 1876169))) (node (node (lf 1663115) (lf 3539327) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 1026943871886327852) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 136354476015736) (lf 14027448523) (lf 14027448523)) (node (lf 202317723467824) (lf 7453151215494289850380) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3556941843) (lf 1026926274868150279) (lf 3556941843) (lf 3556941843)) (node (lf 1499191) (lf 1053965470187470900) (lf 1499191) (lf 1499191)) (node (lf 14967038163) (lf 1130496974353940492) (lf 14967038163) (lf 14967038163)) (node (lf 2056427) (lf 104465954111536) (lf 2056427) (lf 2056427))) (node (node (lf 14966579355) (lf 1008905282778464280) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 9150666024534118629430) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 134702926446630) (lf 1859683) (lf 1859683)) (lf 3293467))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 1515697) (lf 7379517379178834346028) (lf 1515697) (lf 1515697)) (node (lf 114912455598217) (lf 8412679177889687191624) (lf 114912455598217) (lf 114912455598217)) (node (lf 129207851638955) (lf 1130534361642156102) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647185) (lf 819749693805658123) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 7896026217641687826484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513271052884099088) (lf 1080990369439416422) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 811091) (lf 7969885229540465754124) (lf 811091) (lf 811091))) (node (node (lf 14429905043) (lf 126458467762187) (lf 14429905043) (lf 14429905043)) (node (lf 106115288719541) (lf 123157516599350) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426767385) (lf 134702523645972) (lf 66526426767385) (lf 66526426767385)) (node (lf 25636487262) (lf 130854635896942) (lf 25636487262) (lf 25636487262))) (node (node (lf 2886000675) (lf 900803493190123544) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1080973869248479290) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 134702523826218) (lf 15772442819) (lf 15772442819)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (node (lf 1053936882281627786) (lf 1053936877918699564) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772278987) (lf 8634103157169387765832) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 855780695350837256) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 963869282075574283) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 1116991671687921716) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 1103463281693196296) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 101166210138144) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 1080989264223535204) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 1008916279908171830) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 134701180551200) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 936856487383924804) (lf 3318163) (lf 3318163))) (node (node (lf 55528894341157) (lf 9150449835259330035736) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495621) (lf 136354475212858) (lf 13490495621) (lf 13490495621)) (node (lf 13208400242012121219142) (lf 1103490772168654896) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391797))) (node (node (node (lf 10268778629) (lf 3375481) (lf 10268778629) (lf 10268778629)) (node (lf 97318390243469) (lf 8486403088396713525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756332376260) (lf 1053965472469172310) (lf 129756332376260) (lf 129756332376260)) (node (lf 110620845065368920025317422) (lf 7305793433487435923464) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027202705) (lf 1116992771199516683) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 8855337974269622157364) (lf 12282388643) (lf 12282388643)) (node (lf 565269) (lf 1103490769484300296) (lf 565269) (lf 565269)) (node (lf 16712130791) (lf 104465954029606) (lf 16712130791) (lf 16712130791))) (node (node (lf 981871590588432522) (lf 774702702684110872) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372719) (lf 1080983769551077430) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162911) (lf 1130494776941264932) (lf 123710025162911) (lf 123710025162911)) (lf 3195149)) (node (node (lf 15369281669) (lf 1026940572009267224) (lf 15369281669) (lf 15369281669)) (node (lf 127008023109831) (lf 8633977051981774651456) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 138002266783818) (lf 131407143297191) (lf 131407143297191)) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 11208532105) (lf 810742494819418156) (lf 11208532105) (lf 11208532105)) (node (lf 12101460473106039078920) (lf 8486529200181396406336) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1117024664420122824) (lf 1130514570298343492) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9887652990688889487364) (lf 864774695634010123) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226795) (lf 1117015864433901612) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 1117018066544164964) (lf 13893198023) (lf 13893198023)) (node (lf 16175194289) (lf 8781316788803793485836) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516071190675) (lf 963880277192015879) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396180759362289702) (lf 8634103146174271488052) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16577650887) (lf 138001461116940) (lf 16577650887) (lf 16577650887)) (node (lf 2056381) (lf 1071957878195994672) (lf 2056381) (lf 2056381))) (node (node (lf 35736342749209) (lf 8855247886883911794712) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231151800) (lf 123158187737146) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778806307) (lf 1103490771497566246) (lf 6778806307) (lf 6778806307)) (lf 3244321))) (node (node (node (lf 1409359877) (lf 3375461) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 8412535047308448284716) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 9150548940839411433544) (lf 14564335817) (lf 14564335817)) (node (lf 9224435015574619766954) (lf 1130525565817438282) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 81605370723245044590002182) (lf 900814492802809900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333661712) (lf 8486322028001467220020) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16174948559) (lf 1117024664016584816) (lf 16174948559) (lf 16174948559)) (node (lf 2023669) (lf 104465953882132) (lf 2023669) (lf 2023669))) (node (node (lf 117659959230610) (lf 131956025982983) (lf 117659959230610) (lf 117659959230610)) (node (lf 12953526455) (lf 1116992771199549494) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043081) (lf 1130493676758532122) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248952545) (lf 972885284000301124) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013838499) (lf 1026904284635545624) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1035945568885194810) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542276) (lf 1130512369530224682) (lf 195719848542276) (lf 195719848542276)) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 7896071249239915102252) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314800843) (lf 8855473093253559795784) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929839) (lf 104465953783816) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957261) (lf 1035926877187244043) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1008911881727377460) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1103472077786349576) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 118759604551712) (lf 2007269) (lf 2007269))) (node (node (lf 14564139161) (lf 1080990361923141643) (lf 14564139161) (lf 14564139161)) (node (lf 32439015923739) (lf 8855337975369133785142) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331868874) (lf 138000520839200) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3449251) (lf 972888582937837642) (lf 3449251) (lf 3449251))) (node (node (lf 10773348923200854310916) (lf 8412616101106624823320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47833655337027) (lf 1117018059967332410) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504007335) (lf 1130517867491098672) (lf 15504007335) (lf 15504007335)) (lf 3522869))) (node (node (node (lf 110511187435657) (lf 3473785) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 1008923975818592300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756332327052) (lf 8634103164865969160278) (lf 129756332327052) (lf 129756332327052)) (node (lf 131407411994831) (lf 7969885227341442498568) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3422724115) (lf 117653516009483) (lf 3422724115) (lf 3422724115)) (node (lf 169328347856932) (lf 8486466143189543338036) (lf 169328347856932) (lf 169328347856932)) (node (lf 103367511432038939215151174) (lf 1130517864806744072) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 936849888703545382) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684796045) (lf 981879286967664664) (lf 12684796045) (lf 12684796045)) (node (lf 105565935550622) (lf 1053965470321688630) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708908190) (lf 138001461313572) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326221)) (node (node (lf 125906229436549) (lf 1026943870544150552) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575865450695) (lf 8412679173491640680512) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15504023753) (lf 138003206307928) (lf 15504023753) (lf 15504023753)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 981883686356418604) (lf 12416508041) (lf 12416508041)) (node (lf 110514274869385) (lf 8634112159970596012096) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630363545429098570) (lf 1130525565414785092) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11611021453) (lf 1035911486507892760) (lf 11611021453) (lf 11611021453)) (node (lf 16040583343) (lf 8634112148975479734316) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 1080992568060018794) (lf 16040714439) (lf 16040714439)) (node (lf 16175177937) (lf 828753600296828940) (lf 16175177937) (lf 16175177937))) (node (node (lf 99516071190661) (lf 1053952273296474184) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819308727) (lf 8855473082258443518004) (lf 12819308727) (lf 12819308727)) (node (lf 8120901719) (lf 1130514566540247052) (lf 8120901719) (lf 8120901719)) (node (lf 2007277) (lf 7305793455477668479024) (lf 2007277) (lf 2007277))) (node (node (lf 1297071879269629976) (lf 7896026202248525037592) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1597507) (lf 1080969471201902650) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 1103496269055787046) (lf 7181459491) (lf 7181459491)) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 9150404810258172526636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7969930299079227113608) (lf 1053962172994764872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941739) (lf 1130534362313244752) (lf 1941739) (lf 1941739))) (node (node (lf 1695889) (lf 1035922481624170540) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 864790088797077556) (lf 12953460911) (lf 12953460911)) (node (lf 14027399313) (lf 8855491123045232099428) (lf 14027399313) (lf 14027399313)) (node (lf 2056439) (lf 972878684514615316) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 125359358771207) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 1008911881861595190) (lf 16711622839) (lf 16711622839)) (node (lf 123709622395033) (lf 138001058578458) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162371) (lf 1071965575314260038) (lf 3162371) (lf 3162371))) (node (node (lf 15235080355) (lf 1116976278525132824) (lf 15235080355) (lf 15235080355)) (node (lf 55530236715075) (lf 125358956118074) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789637) (lf 1103500667370799146) (lf 15369789637) (lf 15369789637)) (lf 3457325))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 8486367059599694495788) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15906513099) (lf 9150666034429723279432) (lf 15906513099) (lf 15906513099)) (node (lf 7584210991) (lf 936849886690279432) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 1080962874132037643) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 8855301945472603127860) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 1130496974085505032) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 882806693040783396) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878684850651272) (lf 1080992562758418538) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1414162721943142426) (lf 8486466144289054965814) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 138001997414432) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 7969885260326791331908) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499043) (lf 9150485864056349065240) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 1080992560946430010) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 1103512762401538096) (lf 16577781959) (lf 16577781959)) (lf 3522871))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8855401020266358947884) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 8855473100950141190230) (lf 6376005711) (lf 6376005711)) (node (lf 8855513644349823500462) (lf 6051198665889813790732) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 128649974464523) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 123159933517876) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384979) (lf 1103512759717183496) (lf 14564384979) (lf 14564384979)) (node (lf 206716307161176) (lf 972881984257458214) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 103364428988556) (lf 8633850929201975492632) (lf 103364428988556) (lf 103364428988556)) (node (lf 1581121) (lf 8634103147273783115830) (lf 1581121) (lf 1581121)) (node (lf 141302345490649) (lf 1103496268921569316) (lf 141302345490649) (lf 141302345490649)) (lf 3260687)) (node (node (lf 56628540203047) (lf 1117015863091724312) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 9150548936441364922432) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974503) (lf 134703329296452) (lf 1974503) (lf 1974503)) (lf 3260743))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 90117) (lf 90117)) (node (lf 12282290339) (lf 8634112137980363456536) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852101) (lf 1080983770222166080) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175112393) (lf 134704134602832) (lf 16175112393) (lf 16175112393))) (node (node (lf 1155211) (lf 3441023) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 1053962171115716652) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 126458871365734) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 855765302456254476) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 136348770959418) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 1117012566435889204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384967) (lf 1103472078054785036) (lf 14564384967) (lf 14564384967)) (node (lf 16712130745) (lf 1071957877793341482) (lf 16712130745) (lf 16712130745))) (node (node (lf 6375596059) (lf 7379508360984463310872) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 9150620988537844842550) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589668568) (lf 1130500274633703462) (lf 140752589668568) (lf 140752589668568)) (lf 3195163))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 12416491657) (lf 8855247897879028072492) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125705) (lf 9150666030031676768320) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411962059) (lf 1130517868967493702) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 139271) (lf 1116976278524854283) (lf 139271) (lf 139271)) (node (lf 62126769446957) (lf 9150666019036560490540) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843385361) (lf 1080989269927788644) (lf 62127843385361) (lf 62127843385361)) (node (lf 9445818464107209818288) (lf 972878683977744396) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282224793) (lf 1080981565829988363) (lf 12282224793) (lf 12282224793)) (node (lf 12819292327) (lf 864791188308705334) (lf 12819292327) (lf 12819292327)) (node (lf 8120901705) (lf 1103473178103300116) (lf 8120901705) (lf 8120901705)) (node (lf 210014640652382) (lf 108864403341382) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2617548835) (lf 8855256894083166552088) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1026930672914726970) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 1103512761730449446) (lf 15772475619) (lf 15772475619)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3359083) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 123156845510700) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12175328513094792527882) (lf 1080987069293920328) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941733) (lf 7969732104954111623176) (lf 1941733) (lf 1941733))) (node (node (lf 1695903) (lf 98959939239947) (lf 1695903) (lf 1695903)) (node (lf 16174686381) (lf 1035926877187293236) (lf 16174686381) (lf 16174686381)) (node (lf 123709085524113) (lf 9150666050922397696102) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056403) (lf 909828290133966874) (lf 2056403) (lf 2056403))) (node (node (lf 1261056275853246472) (lf 136354475212807) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12416622745) (lf 9150449851752004452406) (lf 12416622745) (lf 12416622745)) (node (lf 1117012018962432152) (lf 1130517866014703642) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3252619) (lf 999917876880851032) (lf 3252619) (lf 3252619))) (node (node (lf 29140078338083) (lf 8486367048604578218008) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490495683) (lf 125359358771258) (lf 13490495683) (lf 13490495683)) (node (lf 61029808365607) (lf 134702926528560) (lf 61029808365607) (lf 61029808365607)) (lf 3260721))) (node (node (node (lf 79791760533807327459983364) (lf 3506547) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 981894681472860204) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027366541) (lf 1117012568717590614) (lf 14027366541) (lf 14027366541)) (node (lf 7449960495) (lf 936853185225162760) (lf 7449960495) (lf 7449960495))) (node (node (lf 14026940557) (lf 1026920777309929483) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 8412616116499787612212) (lf 12282405043) (lf 12282405043)) (node (lf 729157) (lf 134702926200840) (lf 729157) (lf 729157)) (node (lf 7986798679) (lf 828755801064947750) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698143899) (lf 1117024658312331376) (lf 14698143899) (lf 14698143899)) (node (lf 12685058221) (lf 1026940574022533174) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195727) (lf 134706147213344) (lf 123710025195727) (lf 123710025195727)) (lf 3293449)) (node (node (lf 15369347237) (lf 8855401009271242670104) (lf 15369347237) (lf 15369347237)) (node (lf 113812943986883) (lf 1008916280579260480) (lf 113812943986883) (lf 113812943986883)) (node (lf 127008828350631) (lf 134703463465030) (lf 127008828350631) (lf 127008828350631)) (lf 3522875)))) (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (node (lf 127005875298467) (lf 9150638986443679940632) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101460473106039095364) (lf 1053965470992777280) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2040049) (lf 134706147868782) (lf 2040049) (lf 2040049))) (node (node (lf 1155085) (lf 774702701744422923) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1035951071141085228) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 1035953273251348580) (lf 14027448519) (lf 14027448519)) (node (lf 16175194349) (lf 7674512144379207122956) (lf 16175194349) (lf 16175194349))) (node (node (lf 3556974613) (lf 1026926274868150283) (lf 3556974613) (lf 3556974613)) (node (lf 170427993702438) (lf 1080987067951743028) (lf 170427993702438) (lf 170427993702438)) (node (lf 14430134471) (lf 1103478675124649996) (lf 14430134471) (lf 14430134471)) (node (lf 2056411) (lf 891813893100847152) (lf 2056411) (lf 2056411))) (node (node (lf 1564831) (lf 8412526029114077249560) (lf 1564831) (lf 1564831)) (node (lf 141300197695665) (lf 900825483422728250) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 138001461329958) (lf 6913040483) (lf 6913040483)) (lf 3326235))) (node (node (node (lf 873787397950750852) (lf 3277151) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1450121) (lf 7896026213243641315372) (lf 1450121) (lf 1450121)) (node (lf 14564270277) (lf 8486466154184659615816) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023324234498250) (lf 1103496271471706186) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 385055) (lf 94561892663303) (lf 385055) (lf 385055)) (node (lf 11216124835161333678124) (lf 981884786404933684) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12396716465226540187664) (lf 1117019166458445926) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 7969903243938975268876) (lf 811059) (lf 811059))) (node (node (lf 14429905055) (lf 126458468065382) (lf 14429905055) (lf 14429905055)) (node (lf 12416639157) (lf 1026920777309962294) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 138001058529300) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249018097) (lf 891820490707484740) (lf 17249018097) (lf 17249018097))) (node (node (lf 3422871587) (lf 963853888912834584) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 1117002666804314170) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 138001058709546) (lf 15772442787) (lf 15772442787)) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3539307) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 1080958476085575724) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698504387) (lf 8855464086054305038408) (lf 14698504387) (lf 14698504387)) (node (lf 62129856929895) (lf 7231916385199915925512) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 119858847449099) (lf 1140957193) (lf 1140957193)) (node (lf 16174817457) (lf 7379562419573154644020) (lf 16174817457) (lf 16174817457)) (node (lf 712787) (lf 1130488177992351752) (lf 712787) (lf 712787)) (node (lf 1728691) (lf 936839987327189024) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 1117018059967332359) (lf 14563877013) (lf 14563877013)) (node (lf 136902151184537) (lf 8412616117599299239990) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066907) (lf 134701314785312) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 972885284402954308) (lf 3326211) (lf 3326211))) (node (node (lf 55528894275589) (lf 7896107267041817853976) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543813) (lf 1035953265466703930) (lf 15369543813) (lf 15369543813)) (node (lf 13208400242012121219110) (lf 1130512369932877872) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424565))) (node (node (node (lf 110511187370117) (lf 3408249) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511117) (lf 8633977040986658373676) (lf 103915728511117) (lf 103915728511117)) (node (lf 114362766885004) (lf 1080987070233444438) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507192090855) (lf 7674728314962298044424) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 936845489248239752) (lf 1116992772475125814) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 9150485879449511854132) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257321074708) (lf 1103492968507588616) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16712130775) (lf 882806693175001126) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094669) (lf 7084324427007554584600) (lf 10403094669) (lf 10403094669)) (node (lf 106115691372703) (lf 1117012566570106934) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099727) (lf 1103478676735262756) (lf 122610245099727) (lf 122610245099727)) (lf 3244301)) (node (node (lf 99517413499013) (lf 1053962169773539352) (lf 99517413499013) (lf 99517413499013)) (node (lf 963883583378350274) (lf 9150485886046581620800) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 135805189808295) (lf 134704134553680) (lf 135805189808295) (lf 135805189808295)) (lf 3440961)))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 1368229) (lf 7084360466799689891884) (lf 1368229) (lf 1368229)) (node (lf 114912455614661) (lf 8634103152771341254720) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 1103496271069052996) (lf 1925227) (lf 1925227))) (node (node (lf 1206988890464952330) (lf 1026904284635267079) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 16040452267) (lf 8486529189186280128556) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 1053968771272491110) (lf 14966972619) (lf 14966972619)) (node (lf 141303419363537) (lf 7453178237092054122508) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925139) (lf 963880277192015883) (lf 12147925139) (lf 12147925139)) (node (lf 170432221601830) (lf 8855464075059188760628) (lf 170432221601830) (lf 170432221601830)) (node (lf 9076798002144061571270) (lf 1103489670241091596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105589) (lf 891817191635730480) (lf 2105589) (lf 2105589))) (node (node (lf 35736342700049) (lf 9150395792063801491480) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231151792) (lf 1026926274868150330) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7181492323) (lf 1130512369261789222) (lf 7181492323) (lf 7181492323)) (lf 3277089))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 8486322023603420708908) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013001) (lf 123159933681736) (lf 119311039013001) (lf 119311039013001)) (node (lf 9224444022773874507946) (lf 1130534361910591562) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1187979) (lf 963864884028997643) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 8633895980591412068404) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 8634112179761805312100) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007267) (lf 882806691967041556) (lf 2007267) (lf 2007267))) (node (node (lf 117659959279768) (lf 131956025982987) (lf 117659959279768) (lf 117659959279768)) (node (lf 106115288719513) (lf 7379562420672666271798) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441666201) (lf 1130494776270176282) (lf 119311441666201) (lf 119311441666201)) (node (lf 17248952513) (lf 1071964475802632260) (lf 17248952513) (lf 17248952513))) (node (node (lf 15235063971) (lf 1035911484024504344) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1053959967663112250) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542244) (lf 1130514568553513002) (lf 195719848542244) (lf 195719848542244)) (lf 3375405))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 981890283426283564) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 9150620998433449492552) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584211047) (lf 882806691161735176) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731785) (lf 1053941275965161479) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 8412580087702768582708) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1103473177297993736) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 130854232637472) (lf 2007221) (lf 2007221))) (node (node (lf 119307280490633) (lf 1117019159478976523) (lf 119307280490633) (lf 119307280490633)) (node (lf 172627285393450) (lf 9150485880549023481910) (lf 172627285393450) (lf 172627285393450)) (node (lf 1126021967331868826) (lf 16443179040) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3482023) (lf 972891881472720976) (lf 3482023) (lf 3482023))) (node (node (lf 11611185315) (lf 8486403077401597247512) (lf 11611185315) (lf 11611185315)) (node (lf 56630151028807) (lf 1053968763756265530) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577847527) (lf 1103500667773452336) (lf 16577847527) (lf 16577847527)) (lf 3359031))) (node (node (node (lf 13490069641) (lf 3506553) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488486540) (lf 8412679162496524402732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 8855464093750886432854) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 7969930263337716285448) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5570207763) (lf 14630207499) (lf 5570207763) (lf 5570207763)) (node (lf 169328347856916) (lf 8634040095779488186420) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856315822162) (lf 1103500665089097736) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577650871) (lf 972878685722574886) (lf 16577650871) (lf 16577650871))) (node (node (lf 10335977612) (lf 1008900884731887640) (lf 10335977612) (lf 10335977612)) (node (lf 105565935485086) (lf 1080987068085960758) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926440472734) (lf 1103489671851704356) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162383)) (node (node (lf 8412526040113556504708) (lf 1035951069798907928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575865442498) (lf 8486466149786613104704) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892581) (lf 134705074077790) (lf 1892581) (lf 1892581)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 1515687) (lf 1008905284120641580) (lf 1515687) (lf 1515687)) (node (lf 119311039013063) (lf 8855473088855513284672) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630363545429098538) (lf 1130534361507938372) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11610988677) (lf 1053925882802143239) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 8855473077860397006892) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 1117021365079048298) (lf 16040845519) (lf 16040845519)) (node (lf 132507057660081) (lf 828755799320117260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147925125) (lf 1117002666804314119) (lf 12147925125) (lf 12147925125)) (node (lf 12416639143) (lf 9150620987438333214772) (lf 12416639143) (lf 12416639143)) (node (lf 5973401625) (lf 1103496267310956556) (lf 5973401625) (lf 5973401625)) (node (lf 2007229) (lf 7969876242132420296752) (lf 2007229) (lf 2007229))) (node (node (lf 1297071879269629968) (lf 981884784525885464) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4765294659) (lf 1116998268757737530) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1130517866820010022) (lf 15504023779) (lf 15504023779)) (lf 3227941))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 96218878664867) (lf 864785690750566444) (lf 96218878664867) (lf 96218878664867)) (node (lf 1663051) (lf 1080983770759037000) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 1103512765085892696) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302667) (lf 1053936880133685292) (lf 1302667) (lf 1302667)) (node (lf 16174686383) (lf 900818886352912436) (lf 16174686383) (lf 16174686383)) (node (lf 16175079633) (lf 9150639028225121796196) (lf 16175079633) (lf 16175079633)) (node (lf 2023651) (lf 1071957876316946452) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233365) (lf 125359358771211) (lf 48930482233365) (lf 48930482233365)) (node (lf 136901614297241) (lf 8412580088802280210486) (lf 136901614297241) (lf 136901614297241)) (node (lf 136904298930329) (lf 138001461231642) (lf 136904298930329) (lf 136904298930329)) (node (lf 3187075) (lf 936859785516154954) (lf 3187075) (lf 3187075))) (node (node (lf 12013887651) (lf 7379562404179991855128) (lf 12013887651) (lf 12013887651)) (node (lf 6778560579) (lf 126458467762234) (lf 6778560579) (lf 6778560579)) (node (lf 15369543845) (lf 1130525563669954602) (lf 15369543845) (lf 15369543845)) (lf 3522861))) (node (node (node (lf 319495) (lf 3539313) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 8633941012189639344172) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027415693) (lf 1026940576170016854) (lf 14027415693) (lf 14027415693)) (node (lf 7449960551) (lf 972878683709308936) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436088337) (lf 1080962875944468532) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 9150449850652492824628) (lf 3959873587) (lf 3959873587)) (node (lf 981902380672499858) (lf 1103478674856214536) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 936849888569327652) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1117021358502264843) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 8634040096878999814198) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376054863) (lf 138002265882656) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 7969930296323065118788) (lf 3178761) (lf 3178761))) (node (node (lf 125905692565667) (lf 1008923974476415000) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 1117021358502264890) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 1130534360165761072) (lf 16577781927) (lf 16577781927)) (lf 3359035))) (node (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 9150548925446248644652) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 9150621006130030886998) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317913600174) (lf 6124985642184786214924) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14161191059) (lf 131948912001031) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 1026940573888315444) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 1130534357481406472) (lf 122610110881991) (lf 122610110881991)) (node (lf 25233924214) (lf 1071961176059789350) (lf 25233924214) (lf 25233924214))) (node (node (lf 12617678988) (lf 8855211858086892765208) (lf 12617678988) (lf 12617678988)) (node (lf 21475369008) (lf 8855464076158700388406) (lf 21475369008) (lf 21475369008)) (node (lf 141302345490641) (lf 1103500666968145956) (lf 141302345490641) (lf 141302345490641)) (lf 3293455)) (node (node (lf 10846928735012479320070) (lf 8486529178191163850776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 123159933616192) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711999689) (lf 138001864179780) (lf 16711999689) (lf 16711999689)) (lf 3293511))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 8855473066865280729112) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 1117012567241195584) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974501) (lf 138002669486160) (lf 1974501) (lf 1974501))) (node (node (lf 1269899) (lf 3473791) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1080983768879988780) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 128657894621290) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713616) (lf 7231790286609372577804) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 900825483422728203) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 1026943872423198772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577667287) (lf 1103473177566429196) (lf 16577667287) (lf 16577667287)) (node (lf 16711884985) (lf 972881984525893674) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302683) (lf 7896017195049270280216) (lf 1302683) (lf 1302683)) (node (lf 106115691389105) (lf 8855491097756464660534) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668560) (lf 134702523793446) (lf 140752589668560) (lf 140752589668560)) (lf 3244315))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 1515685) (lf 9150395803058917769260) (lf 1515685) (lf 1515685)) (node (lf 13490512009) (lf 981902379933417544) (lf 13490512009) (lf 13490512009)) (node (lf 131407411962027) (lf 1103500669249847366) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253969) (lf 1116976279800709144) (lf 253969) (lf 253969)) (node (lf 62125695672337) (lf 7084369478396991160372) (lf 62125695672337) (lf 62125695672337)) (node (lf 1513254010252492816) (lf 1117018066946818148) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974947) (lf 909831587729326092) (lf 974947) (lf 974947))) (node (node (lf 14429708441) (lf 15034171531) (lf 14429708441) (lf 14429708441)) (node (lf 16577454263) (lf 900819985864540214) (lf 16577454263) (lf 16577454263)) (node (lf 5973286937) (lf 1103478675661520916) (lf 5973286937) (lf 5973286937)) (node (lf 25636552814) (lf 114361961480272) (lf 25636552814) (lf 25636552814))) (node (node (lf 2885984291) (lf 9150404799263056248856) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1035937872303685690) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1130534359494672422) (lf 15504007363) (lf 15504007363)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3391851) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 1026915279751823404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198019) (lf 1117015866312949832) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 828753600028393480) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 864790088797028363) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 1053941275965210676) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353681) (lf 9150666053121420951658) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056371) (lf 972878684917268506) (lf 2056371) (lf 2056371))) (node (node (lf 1261056276323049480) (lf 1035953265466703883) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 16711622837) (lf 7896107283534492270646) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187843141784) (lf 1130522264061280282) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3285391) (lf 1071975470918910040) (lf 3285391) (lf 3285391))) (node (node (lf 55528357404707) (lf 8633941001194523066392) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369543875) (lf 128657893703738) (lf 15369543875) (lf 15369543875)) (node (lf 65428391780391) (lf 138001461411888) (lf 65428391780391) (lf 65428391780391)) (lf 3309873))) (node (node (node (lf 9740205138888510980100) (lf 3539315) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1008916279237083180) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906513037) (lf 1026943874704900182) (lf 15906513037) (lf 15906513037)) (node (lf 7449927759) (lf 972881982244192264) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456905) (lf 1080963973643681799) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 8486403092794760036404) (lf 12148170915) (lf 12148170915)) (node (lf 729109) (lf 138001461084168) (lf 729109) (lf 729109)) (node (lf 7986798647) (lf 828759099599880230) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 6641602569237720039448) (lf 14698111123) (lf 14698111123)) (node (lf 1548469) (lf 1035947773277290550) (lf 1548469) (lf 1548469)) (node (lf 123710025195679) (lf 138004682096672) (lf 123710025195679) (lf 123710025195679)) (lf 3326217)) (node (node (lf 12148056197) (lf 9150548914451132366872) (lf 12148056197) (lf 12148056197)) (node (lf 118210990497987) (lf 8412616123096857378880) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805726941383) (lf 138001998348358) (lf 135805726941383) (lf 135805726941383)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 1035927981531652258) (lf 9150666008041444212760) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12101460469257547055112) (lf 1080987068757049408) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1974473) (lf 138004682752110) (lf 1974473) (lf 1974473))) (node (node (lf 9887652990688889487364) (lf 83566776221703) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040468655) (lf 1053965469650599980) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 1053967671760863332) (lf 14966989007) (lf 14966989007)) (node (lf 17248952559) (lf 7969660049559096819724) (lf 17248952559) (lf 17248952559))) (node (node (lf 3556941829) (lf 1035933474257109003) (lf 3556941829) (lf 3556941829)) (node (lf 1396180759362289702) (lf 1117015864970772532) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14967038151) (lf 1130500272888872972) (lf 14967038151) (lf 14967038151)) (node (lf 2105595) (lf 936849889374634032) (lf 2105595) (lf 2105595))) (node (node (lf 1826975) (lf 8486313005409049673752) (lf 1826975) (lf 1826975)) (node (lf 869299194305118384) (lf 963875879145439290) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181475939) (lf 1103489671985922086) (lf 7181475939) (lf 7181475939)) (lf 3178785))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 1515657) (lf 981884785868062764) (lf 1515657) (lf 1515657)) (node (lf 119310502109321) (lf 8634040106774604464200) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234498218) (lf 1130517869235929162) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 647199) (lf 94561892663307) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 1008906384169156660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448521) (lf 1080992568462671978) (lf 14027448521) (lf 14027448521)) (node (lf 679987) (lf 828753600833699860) (lf 679987) (lf 679987))) (node (node (lf 100066162573458) (lf 128657491050503) (lf 100066162573458) (lf 100066162573458)) (node (lf 101717107974297) (lf 1053942375476838454) (lf 101717107974297) (lf 101717107974297)) (node (lf 136904298930391) (lf 1130534358286712852) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018081) (lf 909834889216999492) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422904355) (lf 119856968450072) (lf 3422904355) (lf 3422904355)) (node (lf 14161600707) (lf 123159664312378) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 138001461362730) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1116987273641410604) (lf 1417261) (lf 1417261)) (node (lf 15772246211) (lf 9150611991234194735176) (lf 15772246211) (lf 15772246211)) (node (lf 7584211051) (lf 7305703361494888349704) (lf 7584211051) (lf 7584211051))) (node (node (lf 2214731789) (lf 123157382332427) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607889) (lf 7896071253637961613364) (lf 132504104607889) (lf 132504104607889)) (node (lf 679955) (lf 134699301470216) (lf 679955) (lf 679955)) (node (lf 9224480056518695862450) (lf 108863999754272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393353) (lf 1117018059967332363) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 8486403093894271664182) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 137999849668640) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 936857586895552582) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 981894680130682904) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026930679425286276) (lf 1053967664244621370) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911075) (lf 1130514568956166192) (lf 16040911075) (lf 16040911075)) (lf 3473717))) (node (node (node (lf 13490004101) (lf 3424633) (lf 13490004101) (lf 13490004101)) (node (lf 6936768500368374268044) (lf 8855337969871575646252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756332376204) (lf 1117015867252473942) (lf 129756332376204) (lf 129756332376204)) (node (lf 132507192090831) (lf 7969876220142187741192) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1204243) (lf 105557411708939) (lf 1204243) (lf 1204243)) (node (lf 819754100241744018) (lf 1008923976355463220) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761367) (lf 1130514566271811592) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 891813892429758502) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684845205) (lf 7379472332187444281368) (lf 12684845205) (lf 12684845205)) (node (lf 864796144030826654) (lf 1026943872557416502) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245099679) (lf 1130500274499485732) (lf 122610245099679) (lf 122610245099679)) (lf 3260685)) (node (node (lf 125906229502117) (lf 1080983767537811480) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035941177416278210) (lf 981902379396546624) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9076870067985174806694) (lf 138002669437008) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473729)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589991) (lf 7379508371979579588652) (lf 12416589991) (lf 12416589991)) (node (lf 119310502125765) (lf 8855464081656258527296) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076801099) (lf 1103500669115629636) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11611021453) (lf 1026904284635267083) (lf 11611021453) (lf 11611021453)) (node (lf 12819226791) (lf 8855464070661142249516) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 1080990369036763238) (lf 16040714443) (lf 16040714443)) (node (lf 141303419363505) (lf 101164465258508) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876933) (lf 123158724673543) (lf 10268876933) (lf 10268876933)) (node (lf 12416639155) (lf 9150611980239078457396) (lf 12416639155) (lf 12416639155)) (node (lf 1777753) (lf 1103490769752735756) (lf 1777753) (lf 1777753)) (node (lf 2105581) (lf 972881984928546864) (lf 2105581) (lf 2105581))) (node (node (lf 10625612834976808763408) (lf 7084369463003828371480) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1153027620231119024) (lf 1035933474257109050) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913024035) (lf 1103492970520854566) (lf 6913024035) (lf 6913024035)) (lf 3326241))) (node (node (node (lf 4630585349) (lf 3424613) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 8633895976193365557292) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027399305) (lf 1026940575230492744) (lf 14027399305) (lf 14027399305)) (node (lf 16175177963) (lf 1103500669920936016) (lf 16175177963) (lf 16175177963))) (node (node (lf 1302673) (lf 119858310512647) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 8855256909476329340980) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206729) (lf 8855473108646722584676) (lf 15101206729) (lf 15101206729)) (node (lf 2007251) (lf 891813891221798932) (lf 2007251) (lf 2007251))) (node (node (lf 117659959279762) (lf 136354072559627) (lf 117659959279762) (lf 117659959279762)) (node (lf 136902151184567) (lf 7896071254737473241142) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043033) (lf 1130496975293464602) (lf 136903762043033) (lf 136903762043033)) (node (lf 17248821441) (lf 936857586492899398) (lf 17248821441) (lf 17248821441))) (node (node (lf 11476983971) (lf 1053925882802421784) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1080981565829988410) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 1103496269324222506) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391789))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1008911881190506540) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478159274122) (lf 8855491107652069310536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 891813890416492552) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473609) (lf 1053941275965161483) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 8486367063997741006900) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 828753601907441700) (lf 991351) (lf 991351))) (node (node (lf 119309428007061) (lf 1117019160754192486) (lf 119309428007061) (lf 119309428007061)) (node (lf 172627285393434) (lf 1008923976489680950) (lf 172627285393434) (lf 172627285393434)) (node (lf 1126021967331803290) (lf 16845832224) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3514795) (lf 1071975471321563224) (lf 3514795) (lf 3514795))) (node (node (lf 12148056227) (lf 8633977029991542095896) (lf 12148056227) (lf 12148056227)) (node (lf 56630687899719) (lf 1080990361923141690) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 1130522265537675312) (lf 16040911047) (lf 16040911047)) (lf 3408183))) (node (node (node (lf 13490135177) (lf 3539321) (lf 13490135177) (lf 13490135177)) (node (lf 8707709974640019669132) (lf 8486466138791496826924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 9150611998930776129622) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913796814) (lf 5682263784414951669772) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1220755) (lf 125351036928011) (lf 1220755) (lf 1220755)) (node (lf 1387137825643986964) (lf 8855401024664405458996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104419557713788998) (lf 1130522262853320712) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1117028512710705334) (lf 999900283486847014) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12617728148) (lf 8412490000317058220056) (lf 12617728148) (lf 12617728148)) (node (lf 864796144030826654) (lf 1117015865104990262) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1004422578034032798) (lf 1103490771363348516) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211535)) (node (node (lf 1368103) (lf 1053965468308422680) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8634040102376557953088) (lf 1646665) (lf 1646665)) (node (lf 16712081639) (lf 134706147819630) (lf 16712081639) (lf 16712081639)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 1368201) (lf 8412526040109193527340) (lf 1368201) (lf 1368201)) (node (lf 14027399367) (lf 9150620994035402981440) (lf 14027399367) (lf 14027399367)) (node (lf 1630363545428901930) (lf 1103492972668338246) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1155205) (lf 1053925882802143243) (lf 1155205) (lf 1155205)) (node (lf 35737416622125) (lf 9150620983040286703660) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 1117024663613931632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248952529) (lf 855780695619272716) (lf 17248952529) (lf 17248952529))) (node (node (lf 810731505810817156) (lf 1117002666804314123) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405111) (lf 8855491096656953032756) (lf 16577405111) (lf 16577405111)) (node (lf 66526426882121) (lf 1103500665357533196) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941693) (lf 7969885249331675054128) (lf 1941693) (lf 1941693))) (node (node (lf 10625612834976808763408) (lf 1008906382290108440) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5033730115) (lf 963880277192015930) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 1103500667102363686) (lf 15772459235) (lf 15772459235)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (node (lf 129204361732267) (lf 900814488306401324) (lf 129204361732267) (lf 129204361732267)) (node (lf 1486230763019452426) (lf 1117012567778066504) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16175177957) (lf 1130534363252768862) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433739) (lf 1080958477897957420) (lf 1433739) (lf 1433739)) (node (lf 132504104607919) (lf 963869282075623476) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206673) (lf 9150666049822886068324) (lf 15101206673) (lf 15101206673)) (node (lf 2023635) (lf 972881983049498644) (lf 2023635) (lf 2023635))) (node (node (lf 48929945329673) (lf 126458870415371) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 8486367065097252634678) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454570696) (lf 1130511268944838682) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3195139) (lf 972888582535184458) (lf 3195139) (lf 3195139))) (node (node (lf 15235113123) (lf 7896071238244798824472) (lf 15235113123) (lf 15235113123)) (node (lf 6778593349) (lf 128657491050554) (lf 6778593349) (lf 6778593349)) (node (lf 9003074083391570215076) (lf 1130534359763107882) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178801))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 8855301941074556616748) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13624713357) (lf 1035947775424774230) (lf 13624713357) (lf 13624713357)) (node (lf 61030076833871) (lf 1071957875511640072) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5436219409) (lf 1116991671687872523) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 7896107282434980642868) (lf 3691405347) (lf 3691405347)) (node (lf 729171) (lf 1130500272620437512) (lf 729171) (lf 729171)) (node (lf 974951) (lf 972878685588357156) (lf 974951) (lf 974951))) (node (node (lf 1270031589404983306) (lf 1117021359777448042) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953559221) (lf 8855401025763917086774) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 134704133701664) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 7969930297422576746566) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436579) (lf 8412679151501408124952) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 1117024657037197370) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 16443228344) (lf 15503777959) (lf 15503777959)) (lf 3391803))) (node (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 123159933452332) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 8855491115348650704982) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 6272559594774731063308) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269907) (lf 131948912001035) (lf 1269907) (lf 1269907)) (node (lf 101716973625493) (lf 1035947773143072820) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1103463281961631756) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716307161176) (lf 882806693443436586) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302559) (lf 9150359763266782461976) (lf 1302559) (lf 1302559)) (node (lf 21475368992) (lf 9150611981338590085174) (lf 21475368992) (lf 21475368992)) (node (lf 141302345441489) (lf 1130534359360454692) (lf 141302345441489) (lf 141302345441489)) (lf 3326223)) (node (node (lf 10847144907794593103878) (lf 8634103130781108699160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852103) (lf 1026940574693621824) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040039) (lf 134703463514182) (lf 2040039) (lf 2040039)) (lf 3342663))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 548869) (lf 548869)) (node (lf 12282355879) (lf 9150620972045170425880) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 1026943873228505152) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040037) (lf 134704671473752) (lf 2040037) (lf 2040037))) (node (node (lf 1400971) (lf 3506559) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 1117012565899018284) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 131956429504624) (lf 7449862223) (lf 7449862223)) (node (lf 202317723713584) (lf 7305577262904345001996) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1220629) (lf 963875879145439243) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1035951071677956148) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631495) (lf 1130494775330652172) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812229816) (lf 1071961176328224810) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819095707) (lf 981883685014241304) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 9150639002936354357302) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589619408) (lf 138001058676774) (lf 140752589619408) (lf 140752589619408)) (lf 3277083))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 1351817) (lf 819749694074175532) (lf 1351817) (lf 1351817)) (node (lf 14027399365) (lf 1008923977697640520) (lf 14027399365) (lf 14027399365)) (node (lf 131407411765419) (lf 1130525565549002822) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385041) (lf 810742494416699403) (lf 385041) (lf 385041)) (node (lf 62126769446929) (lf 7379517383576880857140) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396716465226540187664) (lf 1053968771675144294) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974899) (lf 972881982512627724) (lf 974899) (lf 974899))) (node (node (lf 14429905049) (lf 125358956437604) (lf 14429905049) (lf 14429905049)) (node (lf 9076653869361651925158) (lf 963870381587251254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 1130500273425743892) (lf 8120901657) (lf 8120901657)) (node (lf 25636552798) (lf 118760007991384) (lf 25636552798) (lf 25636552798))) (node (node (lf 3422855203) (lf 864774695634288664) (lf 3422855203) (lf 3422855203)) (node (lf 14161584323) (lf 1053952271081603130) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1130500274902138922) (lf 15504007331) (lf 15504007331)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3441003) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438154) (lf 1035922479140782124) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698537163) (lf 8486529204579442917448) (lf 14698537163) (lf 14698537163)) (node (lf 1941677) (lf 828759097586614280) (lf 1941677) (lf 1941677))) (node (node (lf 927837191354318986) (lf 900818886352863243) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 132504104607917) (lf 1080962874132086836) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906933904) (lf 1103458883646619656) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1859795) (lf 7969885237237047148570) (lf 1859795) (lf 1859795))) (node (node (lf 10268876937) (lf 1080989262411497483) (lf 10268876937) (lf 10268876937)) (node (lf 12953526425) (lf 981894682143948854) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867454455960) (lf 1130534358689366042) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293443) (lf 891820491110137924) (lf 3293443) (lf 3293443))) (node (node (lf 55528894275619) (lf 8855301930079440338968) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369576645) (lf 131956428636218) (lf 15369576645) (lf 15369576645)) (node (lf 61029808136231) (lf 1103489672657010736) (lf 61029808136231) (lf 61029808136231)) (lf 3375413))) (node (node (node (lf 9740205143287027277830) (lf 3252619) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915460059277) (lf 8412616112101741101100) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906414733) (lf 1035951073959657558) (lf 15906414733) (lf 15906414733)) (node (lf 7449927727) (lf 1071961174046523400) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940553) (lf 1080963973643681803) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 8633977045384704884788) (lf 12148170899) (lf 12148170899)) (node (lf 5973254165) (lf 1103489669972656136) (lf 5973254165) (lf 5973254165)) (node (lf 7986667575) (lf 855780697364103206) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194820755) (lf 6715389545532692463640) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548461) (lf 1053962171786805302) (lf 1548461) (lf 1548461)) (node (lf 123710025162959) (lf 1103473179177041956) (lf 123710025162959) (lf 123710025162959)) (lf 3178765)) (node (node (lf 15369412773) (lf 123159933288472) (lf 15369412773) (lf 15369412773)) (node (lf 127008023044291) (lf 8486403099391829803072) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941351) (lf 134703731900490) (lf 135805726941351) (lf 135805726941351)) (lf 3375425)))) (node (node (node (node (lf 548875) (lf 3211601) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 6715425585324827770924) (lf 12416508069) (lf 12416508069)) (node (lf 12101460473106039095304) (lf 1117015865776078912) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2040009) (lf 1103490773510832196) (lf 2040009) (lf 2040009))) (node (node (lf 1206973497100812292) (lf 83566776221707) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11745452199) (lf 1080987067414872108) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 1080989269525135460) (lf 16040730831) (lf 16040730831)) (node (lf 16175194321) (lf 8191020978444014092300) (lf 16175194321) (lf 16175194321))) (node (node (lf 10268876947) (lf 1116998268757737483) (lf 10268876947) (lf 10268876947)) (node (lf 170432221601842) (lf 8486529193584326639668) (lf 170432221601842) (lf 170432221601842)) (node (lf 16577716439) (lf 134702523580428) (lf 16577716439) (lf 16577716439)) (node (lf 2056429) (lf 972878686393663536) (lf 2056429) (lf 2056429))) (node (node (lf 14966841503) (lf 8633886957998994522136) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 119859652853818) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778806339) (lf 1130511269750145062) (lf 6778806339) (lf 6778806339)) (lf 3211553))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 828759099600830600) (lf 1008906383632285740) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490495625) (lf 8855401035659521736776) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 1103500669518282826) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 647215) (lf 900814488306286599) (lf 647215) (lf 647215)) (node (lf 11216124835161333678096) (lf 8412535051706494795828) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101206735) (lf 1117021365481701482) (lf 15101206735) (lf 15101206735)) (node (lf 1666396739890462770) (lf 7969786154746709934100) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117658348617874) (lf 128657491320938) (lf 117658348617874) (lf 117658348617874)) (node (lf 136901614297269) (lf 1080963973643714614) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509721) (lf 137999044313114) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249018049) (lf 936856486981271620) (lf 17249018049) (lf 17249018049))) (node (node (lf 11476967587) (lf 123155503333400) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1026938369496236090) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 1130511270018580522) (lf 1876069) (lf 1876069)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 7379562415175108132908) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772377291) (lf 8634112164368642523208) (lf 15772377291) (lf 15772377291)) (node (lf 62129856929871) (lf 7969786148149640167432) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473613) (lf 1026919677798285323) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827497320592) (lf 981890283963154484) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151123) (lf 137997836353544) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 114361557975072) (lf 2040053) (lf 2040053))) (node (node (lf 14563877001) (lf 1053968763756265483) (lf 14563877001) (lf 14563877001)) (node (lf 9150449853405433594008) (lf 8633977046484216512566) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 120410684874907) (lf 138000118136864) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 972886383914582086) (lf 3416479) (lf 3416479))) (node (node (lf 10773348927599370608674) (lf 1008916277894905880) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 1080989262411497530) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 1103496269726875696) (lf 15504007367) (lf 15504007367)) (lf 3506485))) (node (node (node (lf 10268844169) (lf 3449251) (lf 10268844169) (lf 10268844169)) (node (lf 8707709976289488486564) (lf 9150485875051465343020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129755929673868) (lf 8486529212276024311894) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507192090799) (lf 7674737322161552801800) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812111379) (lf 109955995090955) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8412679166894570913844) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 1103496267042521096) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 909828290939273254) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684845197) (lf 7895981166252251250712) (lf 12684845197) (lf 12684845197)) (node (lf 105565935550638) (lf 1035951071812173878) (lf 105565935550638) (lf 105565935550638)) (node (lf 8265145767599913156766) (lf 134702523777060) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293453)) (node (node (lf 125905692565637) (lf 1117012564556840984) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575462789314) (lf 1008923977160769600) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16711999717) (lf 134704671424600) (lf 16711999717) (lf 16711999717)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 1450151) (lf 7896017206044386557996) (lf 1450151) (lf 1450151)) (node (lf 13490512069) (lf 9150611986836148224064) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 1130522266879852612) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187981) (lf 1026904287253135384) (lf 1187981) (lf 1187981)) (node (lf 16040452263) (lf 9150611975841031946284) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 1117019166055792742) (lf 14966972615) (lf 14966972615)) (node (lf 132507191877809) (lf 855774098549407756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147957909) (lf 1026930675532202056) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091751) (lf 8634112153373526245428) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 1130512367516958732) (lf 5973401673) (lf 5973401673)) (node (lf 2105533) (lf 1071961176730878000) (lf 2105533) (lf 2105533))) (node (node (lf 1297054836638023696) (lf 7379517368183718068248) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1153027620096901296) (lf 1053947873035026490) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181459523) (lf 1130514568285077542) (lf 7181459523) (lf 7181459523)) (lf 3178789))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 8855256905078282829868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270217) (lf 1035947774485250120) (lf 14564270217) (lf 14564270217)) (node (lf 15906726117) (lf 1130525566220091472) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433745) (lf 1035922479140667403) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 9150404814656219037748) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948553) (lf 9150621013826612281444) (lf 16174948553) (lf 16174948553)) (node (lf 2007219) (lf 936849887495585812) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 136354072715384) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 981890284097372214) (lf 12416639129) (lf 12416639129)) (node (lf 136904298930377) (lf 1130500273828397082) (lf 136904298930377) (lf 136904298930377)) (node (lf 1157561459784024256) (lf 972886383511928902) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12013854883) (lf 1080947480969297944) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 15034171450) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 1130517867088445482) (lf 195719848296484) (lf 195719848296484)) (lf 3440941))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 8412580083304722071596) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027415749) (lf 9150639012831959007304) (lf 14027415749) (lf 14027415749)) (node (lf 7584211023) (lf 909828288926007304) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957257) (lf 1080962874132037639) (lf 5435957257) (lf 5435957257)) (node (lf 3557187619) (lf 8633941016587685855284) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 1103475376321282056) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 855780697229885476) (lf 8121147495) (lf 8121147495))) (node (node (lf 119309428007049) (lf 1080992560946429963) (lf 119309428007049) (lf 119309428007049)) (node (lf 172627285327898) (lf 8412679167994082541622) (lf 172627285327898) (lf 172627285327898)) (node (lf 1126020317460381850) (lf 16845881376) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3547567) (lf 7674737355146901635140) (lf 3547567) (lf 3547567))) (node (node (lf 15369281699) (lf 8855337958876459368472) (lf 15369281699) (lf 15369281699)) (node (lf 56630687948871) (lf 1117019159478976570) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 1130525564072607792) (lf 16040911015) (lf 16040911015)) (lf 3424567))) (node (node (node (lf 900803498022609028) (lf 3187075) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709976289488437388) (lf 8634040091381441675308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 8634112172065223917654) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913796782) (lf 666609712812425228) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10403094675) (lf 126450682773515) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 9150548929844295155764) (lf 169328347742228) (lf 169328347742228)) (node (lf 119311441748167) (lf 1103503963624030216) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 1071957877524906022) (lf 2039929) (lf 2039929))) (node (node (lf 12617728140) (lf 8486276976612030644248) (lf 12617728140) (lf 12617728140)) (node (lf 105015575691422) (lf 8486529194683838267446) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025179345) (lf 1130514568150859812) (lf 123710025179345) (lf 123710025179345)) (lf 3244303)) (node (node (lf 56628540137507) (lf 1080987066072694808) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453701) (lf 8855401031261475225664) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175128777) (lf 138004682702958) (lf 16175128777) (lf 16175128777)) (lf 3227975)))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 11879620745) (lf 8486313016404165951532) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614601) (lf 8855491103254022799424) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630361895557480490) (lf 1130514570432561222) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11610988677) (lf 1053925885017407512) (lf 11610988677) (lf 11610988677)) (node (lf 62126769446959) (lf 8855491092258906521644) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 1035953273654001764) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 909828289194442764) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282175635) (lf 1026938369496236043) (lf 12282175635) (lf 12282175635)) (node (lf 12819292339) (lf 9150639001836842729524) (lf 12819292339) (lf 12819292339)) (node (lf 48934106505241) (lf 1130525561656688652) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153058959936815292) (lf 8781623053369664536624) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1297071879269580816) (lf 8412535036313332006936) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 6644342851) (lf 119860189790266) (lf 6644342851) (lf 6644342851)) (node (lf 15369789635) (lf 1103503965637296166) (lf 15369789635) (lf 15369789635)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (node (lf 129204227498147) (lf 963864884029112364) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175328513094792527882) (lf 1026943873765376072) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974509) (lf 5460866824533992112136) (lf 1974509) (lf 1974509))) (node (node (lf 1695883) (lf 1116987273641295883) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 119858847498292) (lf 12953460909) (lf 12953460909)) (node (lf 16174948497) (lf 8855491124144743727206) (lf 16174948497) (lf 16174948497)) (node (lf 2023603) (lf 828753601236353050) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233353) (lf 131956428636167) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288703129) (lf 8633941017687197483062) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627905540248) (lf 1130512368456482842) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3219847) (lf 972891881070067792) (lf 3219847) (lf 3219847))) (node (node (lf 8338730055520019054755) (lf 1008911879848329240) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715013) (lf 131956025983034) (lf 55530236715013) (lf 55530236715013)) (node (lf 1892455) (lf 134702523875376) (lf 1892455) (lf 1892455)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 9150449846254446313516) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906463885) (lf 1053962173934288982) (lf 15906463885) (lf 15906463885)) (node (lf 61030076833839) (lf 882809989696618504) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9731940489) (lf 1116991672963498036) (lf 9731940489) (lf 9731940489)) (node (lf 3691405331) (lf 981894682009731124) (lf 3691405331) (lf 3691405331)) (node (lf 680005) (lf 134702523547656) (lf 680005) (lf 680005)) (node (lf 974935) (lf 972881984123240484) (lf 974935) (lf 974935))) (node (node (lf 1270046982769172490) (lf 1117024657037197319) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 12953559213) (lf 9150548930943806783542) (lf 12953559213) (lf 12953559213)) (node (lf 1576312102153994270) (lf 138002668584992) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3227913) (lf 8781623065464292442182) (lf 3227913) (lf 3227913))) (node (node (lf 12148121765) (lf 8486466127796380549144) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768226848774) (lf 7896107289032050409536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526599) (lf 16845881528) (lf 131407143526599) (lf 131407143526599)) (lf 3440955))) (node (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1026940573351444524) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 9150666042126304673878) (lf 6375989323) (lf 6375989323)) (node (lf 1076488969238724782) (lf 6493920523659648335884) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1466515) (lf 131950724382778) (lf 1466515) (lf 1466515)) (node (lf 9002857885867424759972) (lf 1053962171652587572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967054551) (lf 1130484879725854732) (lf 14967054551) (lf 14967054551)) (node (lf 25233924184) (lf 936849888971980842) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214846491) (lf 6715425574329711493144) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 8634112154473037873206) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564909264) (lf 1130496976098770982) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490073)) (node (node (lf 10847144912192639614982) (lf 8855464059666025971736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 1035947773948379200) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892553) (lf 138001998397510) (lf 1892553) (lf 1892553)) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p38947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x360c0cd904b20a2369c13480c503524124142805b0e161c240b481fd0b7e171c6e58fab20aa373405886170eea1cfc40284430ca60e6464c90598c1a0fb269bc70b20a505a6824828500b61e8c3a1877702d202c2134cdbd1b06066c68690511b4e06a4041904b20920a1402d870b0e121b0435c837306ee0cc4184826903f6031c82287a31a6e1d0c3bb80b10306375c24b84930bda372c6e685c720af185c64950518e221c34826c2912045412e384807d00fe34dc6d38ff705220094125504780b61c240fd900b0342369c148824a9a1b066c8248dbd1b060a1402d90371a1a408403d8da7208e412c828904d01620ddc05e81699aa205fc0b48d36a0ab1c2c8228d370306375c829c50d0ae941460d4807b050a016c38587090eea1ddc39f87430f5a1e8c0fe85c71b963eac6e686170472094c6b682251b81412e8258d0ca09f012403b50479b7a360c81b90211b4e06a4686819b20920a1402d830903f61e8c3a18777208e413603d817d2099411e6c190372042369c0d4828500b60c240fd87a30e861ddc686807b2092411c826c0b1209703346a850498e161c2424084851b9a3eac6e55047a08a34dc0bf8d50a08b02140b4503f9f56389a818c08d055240963b4901590f21efa808c0890912031a801c8670eed1f163a487c49c7b001c1ed4ddb80fa01fc69a4cf181ba03546784dbd852a1c44386818b06e60ddc18b83969b4b201421f4d7d80c202c4801875a8f0f21343c342698e221c3405a8ffa83371c44387870903364094041826919f60a546be826f036a092a6beccfb1bee0e1418b836e99f7404467d4d659f4e0aa267dc19b19f6376c0c5828b057e0dca67dc2691afa36940d190250106066c12687110e1e1c2414d826f0522092c0128d2d1a8e01f467d83d301b2359267dc291204a020c81884732002031c0c78e3c87a709f402d80b120121ddc1bc874306de1e8c18481fa84d3062c1344371a02a1e7a134cd6504d2411467d4269a04a066c1328dbd207e0a546d281a904d2376c13d807f06e20dbc1bc83d2a08b088c6fb504385523e9c0fd504190ee1e7a81fd025033609a481ec7110e1a408e1bb902306e540ee43c8782a04b066c81b828b204a40e60c58372a04b066c81290378e221c3c384903584e609dc0438291206540c60cd87110e1e1c2405980b5016e0dcc162903104e609dc819c1af049540c604c819aa05f21dc3f9480990f21dd23a2c15d0f061e1c39f87450eea2024058800b0879066e0cd8df6a05b1e340cb502b8f3e21dc3c6502986ee0a2c1cb501d870a0c641b7419b8336403e0c58e3986320dda696c1871fed066e0cd90211b7a01fc0608279052a0a2c6d28ddb0352093c6be831906de0de46b283d3044633ea1e9c3d3026e04e46968e1b81ea04b21e9c0d9201e016c0ca878d0f221e4c39d87430e8a1dcc3cf875f0f8602c40fe806700c20abc2df83d3094200d47148e391f0e386a80ac8770eb5066e0c5901506f240846de870b14821c2454182352022066c80e502790fe2172812c3851bed408e1988396a0431c24809c0872025407e041808502ed3e660448f98a03b0ddc1988df683370a2c0cd8ddaa0371d243d350199102211643d8844a02f1e9c05887490ef540561b8836e82d31c2c0b450138522091a808cd65201f05f4385817f1a8e40360428168a01706a40fd416981fa05a20cdc19b1ac940261549007816240163de900390ee1dca0cdc0d905521f0c3a28793033540063858709090611fc7ffce291f5638ca7fec0b5016e0dda42bc8850d0e1d4e3a988569ff70e5c1b94ff98daa3f7c3924ff78e163fd604281689ee31b547b84ff3892e15fa1b8c3191bed0dbe1b880c106dd1f6638482990cfe030c1b947578eae1f627e5cfcb0fb506e60db81b90d993fc61b08fbc8eab1d544394fef9f9e3f7e7ef887c9fdb025c2384feb8dae1be27f4c6d50e4d3f167e287da9fcf0b547f2c6fd1fc70bcc7f0c86b0f9321ec3e44fd98da63f623a8c86d0ea21fac1bd4fdf8eb221a437e4fdd86ca1c7a7edc6e307aa13c27ecc2e306013f5e37686cf0e5e0cd43834fd58daa1bf27e9c1b300553f463ac87e69f9f1b8439347d390fe1f4a3e5c7cb06fa1d443f54fcd90fa3f2e43f87c69f930b4c1794fc78e5e1b3c1a4870690c32184357477f8eaa1dfa7e2c87f10d13f0e3a887d7061d208e43f8822859b21bc3e542bd859a0af4063468b8d161c7a7e0c025004e16b27dfc1bd052609127dec09702ed3eee36086b31ef53ee614882429f6f0a9c0c983809f6b0a3c1224fb38c72113c2344fb18e461a147d7c87d10fe21427d6c6e106193eae0448491075611527d4c6d3067a0d7417f4fa78f3e21dc3de4fa586be1c7a7d1c3ed0dde0faa7d0c3ed1f3f173c2ec86cc9f3b02fc01541b3836206cc3664f9b89220faa7ccc49308a93e5e24d80c69f2b11d42544f93891a131a7c8c4a51f1f1fcc7c6c87710193e2e146867c9f1315ec38f4f878916104c7c2c3a307d93e0e0f881dd00553e0632386c30d6a3dfe1b3871e9efb1b0c35a8f7b86c21c7a7bcc293048d3dde0da82429eeb1bec2d98f7390d6130e43d8832896712cc26180c69ee31bec39288691edf21fc43e4f6d8db2148437e4c6b8a3231aa7b5c6db0df93da635382f09ecf0a8c3444f6585b60d4a7b1c1b5051e08327b0c2a304ad) (ReplayFast.packedGroup 6 0x34f41cc8503006a351421f8407101601943a687648e8706a402d874286a3066c152818b04d205a46de8351208a376c30b874f1b421d246c985c10c2e1c44387870b0e1220cc0e0824f04de2a0a3a7c4810b7e09fc387870d0e161c240c1865319321a8c302860d191a30e43a78d931f0e0ef46c7474f8e161c2449683a10886201439f87750162032406a8ccf19a90d460cd82a50c2e062c8228ddb04d205a42e183510e9e093c419c70b0e12194c64c860b0c0a326c64685b31fd21ffe7b788308eb3388c3a48e368e9f06a402d86170e8709fc11c87ab0f5a1cec39f87bd0f42402c184836f06f2194c15545c58b66103e357902710610d46134819b0b8e170c2e282a50c2e12040c590451bb605a4388870f0e1a1c2c3848183177a194c1a88c990d46182c302860d093e326c6468c390e8603542078a8304de347c1128ce0881f093c2d9883110661d643a7885d0ffe1abc26e840e8e8706a41e9824f1ee90a960c590451bb609a40cd816904fe36f438587091afe34d402d85c71b623eac3a48e111b6636ec240818301621dcc3ba87770e761cfc3a187bd100a1e8c15281fb06120dbc1bc8653055d0a96384870b0b8e36c47d58db309023692134c18b208a066c0b4827f1b7a1c2c38482691f561d241528d431afe36ec69a8db3090e36da708c0d91a9d36de0c587491b76060c040805b208a384405880c901ba03546db8cd9083e333a708c08100b61dd43bb873f0e8620143d181fd1b4b004c21e4d438e12021c14882471a86347e0c587110e1e1c34113822d04de0a447fd42a5831609a43a49045033605a413f8dbd054a10a430b8d5b1a66347c6d04d5b80fe016c0d48e17047234de3d088790f59347e0cd8dbd02d209a40c582a50852185c240823100fe09fc388870f0e161c240c1892d150609bc11282271a3e02c43bb87431b0e1e8c70b4d1f81aa3382214c07f03161d24384870b1f5641146a08d971c62060c0d4848720990a9603f87490e121c2c7d5904504fe093c12884290d060a8c1528d1f1a82365c718818300b6385c24390169a5f400c3d14d1f8e161c2430b892d0902185c68f807f0e221c3438587091a5e1d0c3d18e171ad208941cb8c009a5f1ddc0588183030234ba68fc07f1a3e368471b805b1c2e118c3d08e190e7e0e746d244298852185c69b4d4d80b6385a69bc70b0e1233c42fc8c9299e31c2c3848c98885301fc3a487090e163eac822827f1a82365c718805b1c2e121c0c187a30e861ddc05880dd085238b23a4c4971a6d10a6384870b1f5641146a0827f091634dc71884870306356c0584269833605a46de870f0e1a1b0435c85ed08521d246a69057049e33c413486a308b6417430b82331c3e35dc5d2822719da118c1fd8e10a0bb1c2c3848c9299e31c2c3848cf10466324a82dc225072d09a63848269197d415e82b80a11a99415e6de86b90d8217b43858a80a09b0f4c6adc0d91ab535360c590450e2205da3a4cdbd20b6062c822819b02d209fc3a48d431b62336424280d51a9a34240178d091a6a376c6a78e3d82fe02c40478daf8ee621dc3b34d4d8e9236f46a18cd91b6241741ff83fb1b6e118c6d74d438e12021c14882471c7a40da3a4c18b0e221c348268429031641143a480e7199d33c6384864d17a5333e3888ccf00ee051c0ba4ccf8e22010c02281788e93066c6de86b90d8217b46a681688853062c822871102ee0fd46de86b90d8217b40c5904502d2066c214905d0e9233c46a1474988b609fc825874901b20354667504b8902121470f4749a0b61c2c384874920ae387a3a4d0631c2e1e9c361874919da1fec82550638e161c2482b8d96a0c31ff4058874d0ef91b0e3cf87a70e761d243ad87fb0d8541766de8e3d20b61ae436085ed033605a413f8d7f1b62336424280d51a9a116c6d983a107b61fcc3fd873b0e921d6c3d38065000a07f282ac77701613536387870d0d46353271ec08303161c24148824706ee099418c822e9a9b1c2c82a8db68d8738f40324429810636f435c86c10bda062c822819b02d21c3c38680df00ea10a482e84350d461b0c6a6505f90ce1fda6a6c075140a08b421b860f1986149c6f846c387ea416c0c5827f0e121b0c35c86831c4636dc2428291086e35341258513004a04ba82ec3f5086a350a828c7a7105a1fea6a1c07f20b61ae436085ed04fe1c3c38686a320a2417470b879f0f461cec3a187bd0eee417c3418e231a8638dc24281830161417e3848cbf17aa08cc156505d80fe09fc3848d9b1a66368423d8683030632fc5ea80b104661dec3e282aca0b7016c02e8d92a0a309fc385905120ab1a0c64a50518e16366c7118e17090a4152214c0df01060fd46de818b033605a413f870b014602a406c80dd0852414421a8d9b1c46385c82ac7a70e921fec1ed83df074213b471684930ae941460c58d4d091a031c1488d4e9a9b062c6db8d9b1c460a441bb80c70612124c1008e2d0f4e0e843a487fb07b510a606e80a3010609fc3848d4d20a210a421a8db71b360a440fe81a10495414621a8e369a9b03646b080d9014609fc2148d4d1c2f06a40fe442981ba036405480a30f4e1d243fd8d5907ea0f6c1ef839b09de357c21484331c2d412e1d083da9a1b10d403b416982d2343466e904981a63542686c22d1b8109a61198bd482d3062c68680831b7a)) (q (ReplayFast.packedGroup 6 0xf641cc83a121ca38023d3c7090fe61fec43b882d101a1e9c25581fd0d0216fc33a50e986460dda873c4770e1219ec33f86811f1f16fc7c750e58e161c2422ac08908a93e3e1ef8f8f0955438e40684a49a9f09fc1428d829a03353c8408d00a19b1c2423d90cd1ffd438620284a4a1170a5c84550df8e12433286ec0592161436e34184a6a1b3016486bc00700c9435622d8176a1a704dc09650cb89da432a868c70b0e1a125c2ba8571018e13ec0748586a19f12342bb8570a19b0a5c8444d458e120a4c6a2507f8e1241fa865c1370265420614390809ac305fc6b050c984a24242863c30906ed43160448489218703a40634e0d83363832860c059201542fe3b487aea17711d402c83a1217542f602c90bb87fe0f6a3cfd00b0f3e1b0c85bc8770b7e1ef485b8676a17304dc09750b78d020aba6d7cdaf011942d604b80c6a167021c3848293049600a4385849508a942c62df90169b6f123c38482931b6d4196058803320c942be7d58e01215b185c220477d8efa02c2855d06d1b593ffe38587091ffd42a66d682831c19429e05890658ee621dc3ad80648023004410b9064a14b185c22150a390ee2034253509f8ed22042845c709211541960088dbd20c9412e8258e2908fa38ca84ec7730161418e8468dac8023062c0088d8aa00b40141574d3b8baa372a008cd3b0186030438480110cfe16fc0c5818d02fa01647168d5720c6382403e80d3202e40fe385870908fe120c7008d8f9f5637fa69dc0c30e120304008867b031602ec6c7827d050236b469d8dc49b1f062c6c54d3b8586091a008c18b0022341e70682851b1500460c58e0d031606340088e088e7740fc7184011a13a062c39d80111a0e362c69d818b20c534ee243817d00b201f4058877310ee1ef40c59017018202ec3848dad1b8a091c12686530559341e0c58e2c8023062c71180111a751cee6e08487213a05f402c807d016200443b988770ece062c03e80c101761c246d68247210209348488d108023121c84e817d00b201f4058877710ce1e8c3ba8879100a1e0c3b988770ece062c06180bb0e161c240088455213e0e9424f845b1a0e428c39d4d0780fa363c6838035011d428e02c90a18b8e385a84fc7090e16062c243817d00b201f4058877510f21e0c40280111f561dcc43b880d1c0a37fc1ff84a4802301f4243817d1c02185c008509d8316034c6ab5017a02e07f2008c443002205727d3cfa70401426e30b8dac9f4f3e9c157485f90f6217c357509380b2424a84cc7690f81418e06080bb0e1206840d49062a12f034c84ac05900cd424e0198060a12300bc046508f8b7e19fa846c27b1b89422e2f4867ea113175c33f5001890e4002697cd2f0401421e126808d1a2140ce14590229013005405888090e791ec641687b09adb1c246b68da7010e40ca842c18d09fe04ba841c0f519e11ff63f287fca103020c3848261048d41fe14686910cf536be6d780b0a0fb1dd40584f8d81623e34252507b816212ac7c6cf8d0ee541b6043906ca0f320cc0ca50778ed21daa83ac28b06e508de03f8236a0db1c24836507391021f7643d87dca0e3205c3f28770a0df21b43f5506d836a0a3c125506b8d2e19ea3aac755103d21b6437886c8ef71dec0584d399c4634e2443c829105e221a40dc87b103541a616a82f29b83388c6e05067845a3392832c21b1bbd418e1258daca0bb089413b4dc19b8234ea7f1c0a104ed37067f18dc0a073387c81c4fd184520c9a3edc37b1fa21f6a7f1ce231fc5415e7f082f0a01f12ec3514e198d0219da6e0ce1f1b82403c69c4dc19c3e061c70c8e391b81413616a82f0a08b38042408e0ca00f02143849006a04f387c811c18706ed401e1248247004a03047fb5003834209227fdc6d50df53f8e1148d389c6f08a41c94e2d9a76388e0c290449c3f0a6414581689c33061c388870d053605a414c90229c230b6c1aa4ddb8e120a642478db78d1e19ea43ec87f10fa3fa26bbc2d506aa1f6c43f88690df534c6698829b02d20a64388870d03163fea6a2c5d50cfd350e24780c69a7b09ec13e8d7e9a5b03dc6964d319a2e0a643848e390186347e33f85f90cf533c60c58cf09a2f0a6c0b44cf1863204b23a7c2d50e9d335611c80b110121eb23d5c8770f550f4e04382910e12091c125824d03420f4a39dc73b005e023a667c0b1199734bc805492d90ce1e8a419c7910ed3219c3af474f85e23f2c1aa474d90fe1f6a3a1c33106ed024603d825501211cfe06183768e771c2c3848fab0e990d467f086fa85571eb480a82ac854b3f8c37d41699b7a350c0b442699b2e171c70f416984d2066c6de82a506a20aac6cb865b02d110fe43c87688853401c15641698336194c6de87090e1605a4387870d08522a0c64c903708b61a8a214c24f1ad208946c342ab833636f40c5904504d20d441528ddb02d21c2c38482ab1f5610a41278d77044a37a2155c19b0b8e06a402d816904fe387c21f874304721eac3d6873b0e7e1ef43d0900b06120dbc1bc82ab05521a0c067874d9c46116c68b47438cb6066a21fc19b0b8e05a4387870d04a2345c22d86a31c461a0c32d8cf086a30a940c590451bb609a42df81691b7a066c387870d0e161c24240861706a234cc02d85c71a7e1d0c1278d31044e332c06a8653087e1a8c64c443f883a122c7c383ed07e2) (q (ReplayFast.packedGroup 6 0x2c43b9877710ee219c3ad87f70f46362c805806500ce0c24003813707b213b409942b785620adc13e8d8a856f02ac03e80590e1202c46d690b30526423c15b42b1842a3712055c49f042a1c2c386870f0e1202ac83682b11b7a1a8c6e28d270eb238346d684930d06353e70086171931349e10a80ab20da0ac46de8dc521521d7e1ff807d00b202c43b98877101a436c70642b181560314008849b056243a43ac42b18156031400890e9092a03141ff821500fa01643848d9b215602aa134c3a104d102ae1ff83cf093e085436086b90e1a1c3c05586a30bda0ac4706879f0d061d7c6e2479f8e161c2464c865b19291d7e02c8d831bca171c36142b19a0e353c67d40ab818a0ffc10a801100b21c2424d82b10156060c3ac8da11bae0dcc1bb837906121d7c3cf8dba8ebf031405f87090496091c0d0824d20850ac624d80c5042a01f400880591ae20ddc18482b11b42375c13e80b1199637a2158c215056208c43af8d3d0fe70a046c1475f856200440628d7106ee0c2424a807d00b202c43bb88670f461d7c8608d968ebf01f402c80b10eee219c3fb877310ee20341ff8709217616fc6b042b1818a00446b8837306f2125405f83ff042a01f402c87091afe092c1238025034206bc1268de91a4e09f46cb8d69006601943ad875f10ee219c3f987c121760ac42df8e189a4f031410a807d002201646e68d6d074200cc032875b10ee1fcc39c83d9002a13b427780ef1baa349c0a5812e9bd31c2406280bf07fe00441b983791afe091c126805901621ddc43387a32012379600880c506ee0c2405f90471b0535fe02c87091b4e35fc13e80b1215a42dc3b94d71818a02fc1ff821500fa01643848de51b5a092c0d78d8b1b8a35c413e90649bcb125406283ff042a01f402c87091b3742340588773056e21dc2df880d1ac319dc34084a684d302c487b8774842b09a4144801121d208526afc4991bc935661d090a4925737fc8578e0c8eb3060c70442159bbe085413442b78eee219c3fb90bb1c0109a60088269056e11cc495907f0516066c800848509021d64862904b0e9238c2495c473093e11dc7d3873a856f09a414580110e161c2415b8d591256366c07490c520d6031c6cb819b010e24bc30b8d7e925709a415b8d591abe066c145801106e60e143858709125637946f68fab01d237a40638087125e185c6d54d5f851600441b9838520d637b2495cd59056e09a4145801106e60e1438586c10d720f3c83f819b0bda171c6f6892b2185356615b8269051600441b9870b0e1a1c2424f8fa70b0a321449282bd0cf6321c326819a856f0adc6ac817f1ac212346af4d59856e09a4145801106e60e147198de5091637b215bc0bf04d20a2c0089045056e05fc6b090d11ab10ade8228269056e066c05f828b00220dcc1c28d87051600441b98385210e43446f25087893e0044145837706121c342c290869aab00441458373070a3552843c07d00b20a143858709190a196c697504584d200441458373070a38cc0bf8d549c670adc134819b051600441b983851b0e0044134828b06ee0c2403e8059050a171c69742b7802209a41458373070a123c15b8dec9a5f34bc05842b784d21264145801106e60e1415b8de49ac3060c6b04d8f8502402a15bc269092a0a2c0088373070a38cc6f483a1217601f487c426980221c2c38482691c0a03a4843847320d6411415b8d8ea10f09a470280e90022421c704848d20d60adc876508784d23814074807d002201643858709030642c48358d071c1a02c43ba8879100a0adc6ff8fab1c02426c0638287210d426e3858709010e426c49742b79c1a362c38586c10d721c241e785c70bda24ac6498bbb018e19341438c951b5a0adc1198a80a0d71c24146906aa16309a47028d8b0e161b0435c87090916123c6ff85ed1c1a171c649864d0d3e3252851c13f032d38ce38490f484d342c46c58e3300221c2c87d857520fe13b470690ed0e161b0435c8709079e0ffc13485c70bda1fcc8518c92a1f701f424b849b092637fc7068e010b8e0e8487c90baa1b321e440250b188e611dc23d847520fe3ffa840c087050e031a134c05907fe09a2719c07d00b21c2c3848e3321021cec7048d8b1bfe060c7d58e0120fe341c05887730eea21dc43c875b100a10f41cc801321b20fd4858473b8e161c2423c84750e7542c685883eca15b0164058877310ee1d6c0328005202d4206719807d00b21c2c38480bf018a11cc7048dff03063eac24c8e011a0e383405887730eea21dc43c8767100a10f40039081210f42b46d650818e12420484382469c6701f402c870b0d821ae438483cf08ee0ffc87d907f1a0e17b47048d8b1c1a060c87e4269879e0f641ef8399074243941348e32a1f70ffc23b83cf00fa016438586c10d721c247048d8b030643ec7068d070bda43f62e380b119261dcc851c64d214543ee062847700fa1c2424a8e01074243e487a90baa1f31fd487bc879100a10f287ac5bf0d2219da879c48d018d43c606390ef810605da81ec299002240f27d3c70b0ae215d438684ff0b0d34ee00880590e120a641b983770cf619fc1bc83090d0216fc2ea8d3b1f4e364a876c7491bfd43ae041846ca1cf435470050d781621dcc3bb887710ce1d6c3fb90d707b11e9e1ff847700b2439c13c8299052636b46c581a90f4e) (ReplayFast.packedGroup 6 0x8e20aec07d02b90f7602e83dc87b701741ed408d80f602321ecc05d07b10f8602e83e087bf01741ef41ff80b607fa100c05b040110f6040843c88830204220408f80f6023a049c07b0125110e0408442907f21bc430483590de20fa413c86f104d1f5e43787d6905f21bc41a47b590f61ed23a0c8670e811e6e433879a900721dc84e473990ee1ce23f8c87710051fbe3f887ee8fc71fc43f147d18fe21f423ddc7f10f7520a64178828903f20bc40f484390b22122420c8591081200642c8800906f216441b474b90fe1d2a41ec87f1085205e43f883c8fcb1f9440b482d905a213a3cec82d0f3920ae426882a8f2721343c9473d90f21cf23ccc8790f311abe43286ae90bb218c357474b90ba1aba00ac74b00291d1e3a380148e831d0400a473d8e7a005239cc739002933ee069805919f5355602d8d8e9aa3387c71c4d4f810e3efa6a2c0871f6934f60438fb886071b4c18143058da60c12316c7090c59092e043824a8487021c1214245810e0912123c087048d34ee0438f768493021c12445538e16154a318c7090c61155638585548aaf1c2c2ab45518e1615422dec6d10b7918be384862e8c671c24319462b8e1218aa180c6d306010c1e369830685ff1b4c17f47078d9e1c1a69cc149210533d61d58f9a8023004467a4ced802233b266ec01119b933660088cd899cb00446724d2788ca1c7a68fc2991a8534463c881969a0f190c38f4d0181ea047267dd07900c133862d4802a9997096c495c7cd0f7321643dc485b86be09ba3d6d0150f590e562b8857309a2155a1c6c3950e2e0e32405c7e51015201611587f78f0640743ba478190ee1e023f9d00b046635923d3c48f08d91e8e03d80cf04aa00e4046479f810a06241bf4783802233823bcc3a307991dde0438f788eeb377c3b9c01120cd02c6058868320091d7e24b85ec83fb016c0fe47598ef202c23a4c0cd1c791cee29c8586856f004415b438581d2122c063437f81d243ca15dc2b9018d0ade1158ce480cf08a41c8401180220adc0b482b7207a004615b806700220a2c1b983851a710ade0338e2c85630b040634215a05e1d6a0afc0590102418485d406780ce034c06a8d5102be019c0698d5482bf019c06a80d31aa2085c10a801100ce035406580d702be381406980c90e161c246888e0d0106116c70086170562122c06382b305760ae45418c9918020dfc3f787f110b63d9a158cd8b1c1a1c2c36086b90e1217b46ff85c71925085603380d52092019c06580d31a01057e03380d502be123c8358dc482bf019c06b80d51ba208a46f64067842a057c0b4806702be1c2423982991a3d057e033847300221c2c0af903f0ebe38220afc15f00ce056c388847d21cd02ae19b832680cf0854033816900ce085481e4067842a01f402c870b0e120adc158906d20c602c43ba8879100a1cec3a4892b0e921cec03382b700fa01640558215056241b483180b10eea21e4402877310ee1d9c7028e0d1ab2380422d90c91a211d2685582b08e77019c1588709052e3814247908887a70c2486942b187a6019c15b807d00b20ac468380b10eea21e4402870b0e1238146ff8d8b1f56380439d8f871bf60e7421e473b81621dd443c88050b7e369480b43d3856e01f402c82b11a0e02c43bb88670f460f4c6c590a11c190f4e35c82b10d820f3c2f68d07056e02ac03e80590e161c246c58dad1c1a021c2e38c93202e06843268249049a10a2158c2b1056f05fc6ab42b18562057c10a908d00fa01640588d8b0eee219c3d1848f00b21c2470b85bf0d1e19d2158c15f1b6e36b20afc0671c0902ae10a82b102d20ac403382151bb63742033c21500ce11cc057847708f611d47ff90cd1a7611dc39d80110e9211dc6ff4067842a02ac0b4849f042a1c3438780ab0d46019c158879f07a60ac424f82150e1a1c3c05586a300ce0044385815f056e414c3ac42b78156341c158849f042a1c3438786a300ce01f402c87091c1a362c3c18683056e021c2df8429202e093480143d38562127c10a870d0e1e02ac351806707a61e7e83687838e161c247068dff1b5a1a0c7d58d4e87a70ac424f82150e1a1c3c05586a300ce057c24b87590e121c2c03380ab093e0854386870f0d460ac40af8fab1a0e031405f807d00b238347008683193210a430b824d048e36b20afc6c10d7238a42f682b68157019c00880ab05320ddc0af90df062e357a0afc21502be0f4c69d8d3d04fa35146c943d380220a641bb830900fa016424d84991b26389c13e818307a602c46658db082bf372c24c8d45211634ec3f98da68157019c0af80ab21bd057e03380110e1602ac0af87590ebf414c6ff415f80ce0ac4055807d00b21c2c3848dff1b163eac6a2827d1c0236b405881a90eea437443c86750f0620143408429088208cc0af40ab893237fa033c49f042a1c2c36086b90e1a1c3c38483cf00ce1a8c0558dbd19f617b415b879f1b06171c3268c928157127c10a870d0e1e019c35180ab07fe004402c870b1b8a1d7c3ac8e0d0aea1a0c15b84ed1f1d1d7e03387a720da42a410a875f1b891e9e24f82150e1a1c3c03386a3079e1b0435c85ed1c1a371415bc6830f3d019e05583ff0e161c243248067053219ec33f85f70bea3dc461e40678156437c008870b00ce1d642ba84ed0f4d019e1ff821500fa004402c82b7211a)))) (q (q (ReplayFast.packedGroup 6 0x1b328c7c363231d465e1a69176a32b1904139519390861f828c5c30f23161bea8c8c58d0b65463e0ef8274a31b1b6c8c64fc39f86220a8c6c30f0dfa462e3ab8874a21f1b4c8875189898e11b28c3c089010a46162688556a3070d840bb518186c20e428bfc71d02ed3f763698fdca2fb12d42c3517b8f8e45e63e9830ea2ef1bac383494586be25128bac1bb037a1b328b9c07f04f61dea8b8c05b03461ce2821c3a3208545be2e383dea2db23dc22a516b810211fc4015169834607328b3c6dd0e49459624c83f0a2c706bc1214047808e01da43ec87d10d145862db915f9ee61bea8aec58d0b69456e02a8f8ea2b3430c30d51578d0e45563a988708627439c7b5401590160052185c30b0d4e0c4a8a9c6170885409606886830072409283bd077011945460438291018d453e31c862c8207040c7fa514d8e7a1d72426c0610eba10fc426514b80aa00aa8a4c5a50de21b323d6c27b05521eb411b514784f606941278238a04b095404690250559451634182aea287061407e8134a28313ec89fc49707e144de2489136a27b0b8c1b283009e0f08cc3268f06a23b02840bd50fd85160dda870d0e1072d3e2e24d8f8aa1c30dfc2c349538b1616ca4a8c817106117162c585c4929f14ec2c14945857e0e5a49ec117060124a60ef82fe921b1cbc38f48f789a2154a468c64d0e4922de49490fd12a61b3c38588f7116e24f438f48b7916e251487e860712a522de32388b7129e1c54870895111ee43f44a9807b00fe212c3dd825b04b244740e4829b121a23441a08396a1c323dc38590fd12a64026367872b201123de87e895300fa01ec03f836706ca22dc46888f705aa0d643f087b921c2096c4a881c90c02251289dc6350e3d44e624d867c927b1cb449e513787560fb289ac5b1226720bc42351318e561c7a897c2f5225b1aac2da512b8fa20bc2894c6c90b79449e1a68706a24b113c845512390d63fea890c6ab0b6143f67fd886b0fba43f288fc3b71f6543f687e88f6a23b01ec03f90dea23707b41825119867e0c1a88bc7310e3d445603a8158a2271cc42608586a2230b4c187510f86ba1c7a181c2e3060544361ae8300a21712d47d95109889e155a883c7df059a41a2882c5590aa5440e326861ca203026423650ff8b3a18aa87ec07d00fe0d5a87dc3650e6a0e4287cc44f0aa143de39982cb072d43d61488372a1e71b4468350f18e661c7a876c3b70b6143a62d0859f0055439e837837ca1c301ec03f836106ce243445b90df8546096286ec2590f721f82868c7bb04b5433616a8358a19306bc122494f8c72190c4a78945218b020403f9022a18721b442350c1857e0e3a811c58d0c3d1fee1489022801b016c3fd905f2036415400681fca17f3fc41b090f0a17b1c7423450b7874610541f550b1887e1fd2857c3db2157085403250a98b4618aa852c03507f60f6c850c21500c542762b5909b89a21542848c64708dd423e29c85809f2f02347cb8196a11b0cdc09a508b89a215842a85089825a04d427f81589c530e8c2868e28a10f034401d808c9c7318dc71c5083849e0694155507f814205da83cc03300c933862d58ce08bcb177c2f286cca0d718e4801506785160b3a832c3af075a1b32831c7fd07b141861b282fea0a708a474f505189160fb272bc22b1cad412e0d1909306e207ea824c2e305fd411e2118076a08b125c1f95043882e0fb281fc479100540f6017808ea063062c063438987121c7a816c87f00c540763f284aaa02f06340964dbd8c7218c2350c281035201fc02d9055125a36f234dc6a10d361c7a80ac58b0b69402e065802f00c10dfe145818f06fd402631f871ea00b063c71e4d5f834a08e46af81d0a00719f433d90018b4618c27ffc39b07b119b633680c69f7f03d409a4d1f8316347a7dcc5bf07d93ed6097802707d53e9e0cb8f9b811e3e5e21f878e9f1f35b41e64f79893637527bbc325063e1b3271ec2991f2d38e62ce86309c6718d43184e31a13e1292716c5bb1b3538a624b83ea8edf036401b876e9c4f21fc0304e1985aa0d4a3b7c2510edd385e24583ea9c130bc4702c7c90fd20dea34cc69d0d321c7a700c5570ae937fe05b80b506e537a63c981969bcb3f0c3ef4ddf804a07ca6edc11303aa00aa6ebc8032059375614c867c9ba313fc0994dcd8c6216742d581f29b970e8c1f94dc581aa09444264dbd83f60c241b64dbb836607ca6dbc76900c936c624c8f849b5f1b4c367834e9b5b0e6c1ed4da78c7609ba138c18b1c3509b6138871d04d90aae13d82ab047136961b081749b430a641b94d9b8746105c1e64d978c721c7a42ec02501fe0c040f94829905221726c9c37906d9363e3b490949b171da40304cfb82fe00c467d4d838eae1aba6bfc63b04e535de85f80648edf08e43d8876f011935c63f7837c9adb0ea41d386cc9ad3060c4014d6585320dd26b0c7d30f8d357e3cd87ae9ab709f46acc0cf0072095443b4d5785fa34be028811c90ff1d7421f808e90f7033c13e8039034609540fd87a1087e023243cd05107b51fce02d87f28e8b02043a2487780f640c2437c07b1b5d219e02d901690cb016c69748638db635da0afc47d02bd1b0e02e86c290c3035c870485988f212aa427c4772179213603d909090930a046ad406580b20192030c05900c1018e02c806283f7016c0fd423980fe) (q (ReplayFast.packedGroup 6 0x4bee16982f4a5f30f1c90e52f78972031a97ac6cf0e5a1c7a979c4d300554bc63708724a5df041c0ad8178a457164c36b922aa5db127c2c252eb9f963862974cffb1f8a3862973d0691fc23fea972c24b00521152971d2ab11054b862978512a5bf148c62152dd8d8e1aec28952db8ca63fe296cc4b50afd434636a90d1108d4b5e42292d590a61a12969c6dd0ca61c8a968c2cd05ed3146326865b18a14b3e326865b19514b36913886aa597135436652c981ba41ea963d06f0df544c63679130a58b1cc42c252c38d621c7a960c2c504ed2436367890ca57f0f542e452bd8c9a3f7a95dc2bf04ed4ae69418c54a56f3dbc92852b58c9a3fe2959c05508e14ac61e48470a46748cc7b552af9086221439252ad879607bc2de52ab90da3fea954c6ab05e54a9e163927aa187430c7f55299877a4582942c6d51ee945761de915ca4f31f44834526ba186440a929c2c104ed487e8398724a3ff196c58c51f18ca63dc28b7c2930cf536de06b8db69fdf1b847f74f97819a3e5a844c18d2111376e0f28dda90bb03d442e4877819e21da8b4c0cd24d53a7636e92529d2f3a7474b514581ba4512851c0d321451dbe13d876e82bf035c0af50b38db24a1271ec0831c7941b601991689f5712148b74d6581a2023a67dc13919f5216606d88589a8f11d493c4d418312487a49ec365127934fe07e91fe9a6b063c6b24d3380fa1c2438580811a823eac69f807f1a6a41b469990b31a8e1b0435c9298a1ff18dc87f51bd831247c28dbc3632379353e39691b6865b045c1964d3b8c4a353a147c28f1a754a9602681f2a0b317e482c52a3a53e23d2950c5c70d854a7e03e807f21994a7624d929b8526031a94cc5c70bda22da94bc49709f642da94ac1c904b5434643686fa919b43140e490d11095231e46688c70c8618e446788d5218a211c41791d2919b233438a860f11ba12d42c292938ab221f2948d0c511a94a3e00c802707994a3634491550dfd4a2e06a86c2a5130e6c1ee4fbf82663efc0ac50af892a0a4c31386788d8742bc36152879022436a942c519099613d2941c6530c9a313a426c02f109947c608291f09c7b037c71e5281829e10cc021527f8b4e00aa7efc6d51fbd49f61d18e16a4f71ccc3515279873a10f26a2c5d523e934360738d0c836b06d46a2484d8196213293bc3190ff5487e249921ea4eb03f467852738c7216a4226862aa4770d9c398923a8cef062c1ba46758cea031433b5271809210bc03b51d98dae162c8ec86faa45748ac37d51f78b8e47da937c71702f53e9e0c08fa6a4db154c22a4fdf9fbe1c8a935c0371f4d49a63d081faa4cf1d4437f52658afa1c7a8b9c2370f6245ca6acc27f1005024612a81a304fa356404883790ed61e6c496916903f60bbc184834e87030a8c1c052638a9a11b2930c46502f5497e083817a9b17362c3c8525d806e03340474d278afa349a92dc75b00c149662c28546871721c437f438987160e2292bc1a303f549561198f64a4a7194c2e447558eaa1bfa928c65322cd493e36c86fca49b1cc42c1524b8e6a160a924c3ff1e7d491e2048f34a48b38842028e0ea48706a4433524183920bdc91fd1a90b6d35361408d4ca47b08c47b2487d90fa3fea3dfc7990f7d48ee320871ea4731b6c91bc3511f9148d643e86f8a46721ac3e48fc8a463118c0bd522f8be60f32916c6f924571d2c434474980fa1d22914d0d90f41489e3e482f6a44b0fec79752238daa1c8a910c44f0c55487e2a68570a43b191c0508470a403068c900521b874210f290cc7c905e1485e2c585b0a36346c437f5215839216da909cf2b1ca942be0098005215d48462658fda9e570ffc2028f2aa41f191438f4e0985a63822852c39b214948368958952a41742641564fb18dba194c7d852099f9e481e1bd92058fde222288ec3672239480e3e482f2a33346648345129a2520bfa900c27d10cd1b0e36181fca3ff06148fec503029e04ba8fdc39b07f20f628fcc1a323ef0a140fe4db7894a36dc40840438086037c03b51f589320fb28f9c0b9016e19fa8f8c54b1fe947be26991ed87661b328f5c447213947a687386fea3cf134435386a50aa615440ad843b06aa464c30c51e582b610ec2aa51e3812e11b28f0c4bd0b09477e39891dd8976161a8edc12f003e031a8ecc86b098616c28ebc6f30d993e9639a8fa4a25f0ef489784eb0d521ab42da91a905e544be40e8821106e1f4489751d58d560bd28e9c3bd23a316342d8432d865a44f20cdc70903360a6433b51cf889e11ba8e6c6f30a25448689082f2a26b19342c691350c31472e32585930c3109ce1b38647014209ca8e4c089010e40028e3c6531e5147167228eeb07f63bb28e1cee31dde185c77b51c1905e21528dfc58d0b6644ae895883aa37b020c043864503da09d28ddc35d05fd46e604480850aa946de2969176a36b3dbc39251ad8112021c71c80830046005c31c91ac8c6718c431986350cf946ce3248724a36321ac3e49068a35f149c0858fe4a33f18fc8cf51ad88de11b425a83cca35716cc8d4c8370f9946561af8083010e0b1c8ca51a7810602140bc51a586c2407a8d1c0bf0176022404291870ae615528d0c2cd20993a76129824f1d393b5e43587c920993a5e74b82511dad467e0448083097611b28cec2330c35466e373830ea3331f4441045cd8b9a) (ReplayFast.packedGroup 6 0xc04289818d022604b29c4d3890aad528e0b581588cff0a6433f54a1892e0fb2a4fc16102e944463709110a93b112c2344d61a6563584888549b82c6154aa4cc23328b53e0e7c1947f2929525e37894770d9952560898300a92700c40315491907a186aa47c3a328fd523678a8edf049e3c12a45c1010d995226a3b8326a90f3c3c76e824f1e0152165648233163d4b2e37992caa90718c43378242a903044c015547f85ca0b9c015547785d251daa3ec3150d9951ee09081251fe951e628284f90d9951de175802a872b05ac1ca547582ca155aa27c72720e60d5aa25d44f2895135637984d505d61b32a39c55925c551c6050846ca8df396c4268ea2a8db045c183546b8d960c9aa34d21f06ad519e607852317c5519636e8b82a8c7058c2ab546186a641cc394545f8fae220a07cc0f901f61b32a05c6d5281551760c48176a8b74bac826545985aa0b4c59454579dae3feaa2ac0f702ed514e26c8552a8a315649eb52e3a5c6488a7d2c63b0e123e92a27c5190a4e26f2033c0670725513628c852713c150dea1b85250a3630c2a25cbf90a3627229e5d3cb1101512636a944789c64d4aa22c5230a4e25b2a21c5230a4e2752a0ac01f2829510628c852712dd50fe291851914c130962918519184950f622c871ea877132442f54398a2e14944c2543793b2145c4f2543594f6146c4be5433a47e0bc280bd0170a2550c61fd8142a85f08c4a14542d84aa2132a15c6dd18f550a621d861ea84f02dc05a8374a84b2a740e48b1aa8470e8c1f754218b1a1862a0fc33d21ed50761519418a8374fcc17f54198c9a455c7ea51138a72444a8bec52b22f9505e2328584a82b005c08e91a6a57f192c95f5413a0e212a2a08caa303922c8296ac4c325a9503e3988586a63b156498e540d85464dbaa05c6df0dc22d7aa04c3410721501e9028724a80b436440754038a6e45f2a00c0b90ae94ffe25a873aa7fb12f425780c6a7f71ccc15e8396a7f31bbc366927f8b4a49fa9fbc5a70055221e44384f2a7eb4b8c9b852358daa48d21c5c38b0b65332e1698ccaa7e707540f2802aa7e307047d453ef8dc220fa9f6c34721ed4fae1f485eca7d318fc23853e789a645229f2c0dd0f594f8e3f88766871720dc1c5530ba6164f528b9c27b22e548b636d922c9ee71be47b9919093b7149c28c89daa36b46d4428482b8c9a4cd2412c2f3104a13ca2afc7591056157a897c10b225d481e1519206a7c302740bd53df85a6042c17953dd8e821204403843c9bbf01446ef53db8ffe464280cd3d520321ca28cbc535232d4f661db85b4a7af3f3c7e6932a9997072466552afa55e4f5226dc029004a136a9eac58d0c354b460e492d104b54f4e04e81768f77072490a825b0f7620ea9e8c2d3279f07248df53cd85463d9c9e0d3c106f54f2e26191d08adf124c2b752f7895a4bda9e4c0250052136c8ba53c782ea05dc9e2c04b02394ece9d98c270a36273a9e1c0b90ae54f063a987eca77f040409853bd868624f29ddc33f12794ee626986cca76f19349b653b588760edc23453b38a2e14944ed53b18c9a4bc29d7c6dd18554eb61518686a75719343708722a7531934151936ca6d708c430d4feba6d645547f553a790e221042e553a582b605d29d1c1af26e94e861a38158a73f1934342539d878a16f29cbd39713f14e6e2918527139d45668ac86fa9997332c17853998b26196c30d53978a4a31129cac22107194e4e3268f708eab1d54275539185a61b6c186538f961a148c570538d8a462d229c4c4930ae546260418089016602fc8c45387a7124e1a9c5d14302e94e2628c8523184d4e1e622851718d94e16169922aa70716840eb85bca703164c325861aa6ff1b6c36c8aa8a6fb4df42908529184d4df64e7851d13b54dee36d86d916694de623780e3098d4dde151837aa6eb0a1c12253738daa3f929b8c64d24454dbe9038724a6db455c7fd536b8ca61a129b4c24f0d0d4b4696887b6a6cf193430c86a50e494d960e493398daa4ce2412c7c910494d8e15181c91c114ce699c8ffaa25707248b092150d4e44aa9b0c7b510d54d7e0e48a808b4f1bc42d386cc84171b1c35e820b0bd94d767b986f8a6b71bbc36653598cb64c9c80c9166a54f190495353578ea21bea9aac64905361a8a9a9d15f23a1430e861932698c7132c631535182164b329a7c4bb25894d3602a83cca697434499353498cb61b74391522d85a648b27b4c2cd1ed144be292912ea68b0f5428e93450df94d1e40b8868a68b21c442085c8a68707242c591aba3564caa9a0c1c9267f162c36b8f74a67b0b4c372874aa677164c32d92bea67321ac3e482f10d563dd299bd1a905ed4a162c69284a66b481c97853338392415e82b8f6aa4f70b2c93d53318392162c169912b0b694cbe36b86faa65b0724995c2d305e147b61d891eca653146463253278b26196c30c5325890e10a2991c2c304dd4c8614d826ea63f0ecc2d6531d893e15fa98dc65b22cd35c66b88888a0af0b4c82b53198a3a1be298bc489098d4c5683482f305a62caa989c6ef0bd94aee1af92baa6231bfc43587c920d20bcc1698b2ca59b4b3437e530f81860dd2986c35f12194c2e423882f23a14c2601280270496031422a52e58182030c972530785224c160c38372a607056c8665301804e007408e52ff8cb6322a97ec0251fe9))) (q (ReplayFast.packedGroup 6 0x18ba8c4c64323120f1ca7c50c18e66443a319c0bf017a0224043863292b30d7c86048bd917a256411988feabff467c80155fda26e414423655fb8052009c17655f983be51b2840c275210209daafbd35d23a1575e1b395d6a26b11c423683b7087644d2afac4470ac61542af9c647056a0b149fe844708d957c604380891c7157be1b181df04dd501ea03837cabdb1c4c2978586abd71b4435986b10d9e184410b85ecabd312546ea55e788765082adbc6cf0da656dc59055e587fe35d2af1c6d10d9e082430855e18bda1842aefc4950aa157761ff8e24a433130c8969218abb7035c06a8dce8357068c0d582f086a31b6c1a8932aabb31aac17855d7858a0e4a10ac2152a5d103e20785b0abab072490655d3880e102470955d1850a09f46ec55cf8346573613e81fcab971d7421f925cab93013c0bd55c788ee1292ae2c22519bd542e06b950aaa7f162ca9f54dd8d661c64a6e55c38e26063c2c155c1ab82383c6f08401045a339aae0c3f9080e378c1168ce8a1cf1b6c87355bf8fba3842adec6d10ef156ee4c981c9140127ce29389f293ef149c4fb55b98a4e2772adbc10b141956d6503810b163502c606e80b0ab670b541198358a7b74f6c46855b18b4618b28acc5930c964562ad7c34921814c867b2837b04624c82ad6c29b2a1d56ae27d8cf4ab530ec42a48454ab4f03e401555a586ca4122ad1c0d521254b2e965802aab43126c24990a885af0b5c179559f81aa09ec0d28033049e0aa43df81cca1334264849559d8e161c7a443c6df110e1c9aacdd1d30a464d72accc64d0c35565eab793d4ab07126cac146918d2242baacac47b21b5564e3d0843f0f45564607b80fb0aa5563e1959048ab1b12ec234466b8cd642a2ac5c71b02e9562663d851b140d51ae35e946aa5431214950558781960192ac2c48b07e11f6e3ed8f6490f306a42428878a2ab45543445583853219ea3e1c7930f8556068ba82429b17362c0cf557fa2ea34f284cd099055155f6209927caaf70e8423e83daaaf300bc0315577820204d2abac43b0aa155ce5119069149555c60c6813286470c8c18d838c816309fc058556f834a093c3d6556d8b7e068c0fe556b86ce18ec97a55698e5a161aa5bc0fd296d559e022811caacb04cc09880b5003201daab1c49107560fcaab0c00d07b6557e007801310cd55761fe84a4aa4b18dca92555b80b60c42aacc043045d216e320885aaaaf03d40985555831604caaa9c10b2405482e06a920b00c94fb61b093ecaaa311d4253554f80aa07caaa6c0f90239552ea3f802b02220c02a20c70b226125ce2938972a86b5104a1a51498da64522aa4c7090c722432aa3c64d25aa4642aa2c685238216c2aa1c2311c3155061b5838caa7f16c495bd2b7106154f64208884aa6b0d74a9a553b86ba079ca9a445388a61542a9cd2510ffe254aa9bc33307193f661948fd8aa6b0ca4824550f8b1a20dc421950f0b654b5e1af82c70e660e4a30cd2d70c3154ce02a94ae9ac31b846b0528b84fa4a2aa98c6e11f863f3a86dc0dd21b5429e02c90a6a07700c407780d302ba40ec03151fb890647eaa97c47d07420f62a96c4131c5154ae077817f02b954a61238243037a18aa851c1812145549e313916eaa4b1674316552381aa0192a90c15b2a39547e26784f283f307e42e5551d85aa0d52419c4cb09e1065606981951066018aa8dc15b1c2154663ee8352aa2f07044a955158ab248d28aad1550df5544e16a874aa29b4534032551185b60c32a87d3d5038208c4137550d81ba45ca34ac6410e2e1a5413b514584fe4512848c0a1212151b61b2946ca83f0d74a0f52ad8e6a16128e7c647255938f60c78e3c929f18e48e747f38e5a253a19dc6ed0e5a0cec96040918196024211ac2350fe521e62e3887923ed542e202803500c51e963d2876100c200140fe5509829652d2162c2c5056a031aa83c361072554162a18deeaa07011403b492986c624a2a80c3630e3d4b0629d87069eff191c7bf50e7a1ce1bea04ac095258153fe027805302e553f606080c30cf553ee316828f0bd9356e7878edd1d46356c77954f98106022423754f7810a02242ab52cba8ee4b2aa7ac36121ed53ce8a18172a9e316840eb820305d206faa77c5a103ae53b610181bea07740ec3ae542b8daa50aa2f3c5e70d9953ae1b0817aa9d315642c1509d8aa2155c84e8189018d4e369c68b74a9cf43d40c38176a9cb05ec0bb80f71a5d538e029811ca773134c1da4f838de64ee20f8c1f11f0546762c9919ca9c30d940bd81770226532a8a4c2e32291537e1198356a9bb19bc31642578466095aa6dc5190a462f7aa6cc56111ed535e2ac87269a6334c466e54d5849e0deaa69c52f29a315842c154cf849e3862a66c6490ab21ca2a65c08500554bf697e8242a9933c0478782511d4552be04494aea98b1c2ca6254c784620d5aa62d47723ad530e66e8d310ee953068c28555297f12342b9545382ca514a8ebc4d123ad52f6143828d0c5952ee1438242a97308cc1a954b7830a04ba6b2c03b1ac952d60c280fd025952ce0c38ff4a96305dc0bd8d2d0ee952be1d2802aa95b148c5d054ab858e09daa54c291049545e643482d322f15216a428a24a94f0c9c0c5812e8f971f2c17854658e4e3f3ca325401816a5002a15c6df28553e0e1b28f82a94b0d9436486bb127a) (q (ReplayFast.packedGroup 6 0x1226b318e83091204a41bb448989123a1c1b68e91090210ec00f966304d2031c0648e83043239ec07e8e750202594401383f30b7e431c7008e8e89130db474882191cf6171c850436d803e598c13480c71d06086473d80fd020203fc0138cff19fa19fc86d8e890bca0db42f186cd0c4a0ddc73e8309025235543d090d909110db6b31836d1d05179667e8cff2cc603fc0808e830cfe436c74485bf0bca428474350db8c460db4366467f84d23a0c08080ff19fe33f42e6867ea143007cb318269018e032474182191cf603f473a965108fa431c747967700fa2194ab083092141431e03e81830bd7431c43244898c26168c221964f07423a1a1b8c62324d90db6192837684d3086473d837106da39f4239805b01fa39d403e965104d23a1c24b849109323a3c7448e910306185c3be880b0bd509a62448e8b043239ec1b8836d1cfa11cc02d80fd1cea01f4b2890db1d22126c24a8e8f1d12060c13450db835211cc07e8e752ca200648fb85c70f52490c3fe818322da3a3c1d084931d1112261b8836d1cfa11cc05c8e83043239ec07e8e752ca2007c2458d1f091a3a1c7488e8f0b8e060c9214371ac4638fc06a964486db3a0c1b88e8106320db21b8c473043239ec02d80fd1cea01f4b2880190ef641543be901b20be202c1b88e9121b612442448e871d16171cb17916d88e602e41ed884f07ea0ff471f963d00ed436e07e8e75043239ec012824b1d1211cc03e965100b61df440586130bd711cc220437188e6009424c84951d0e3a241d083708bc733fc67e85e31d1e120c23f8e871d12593c8b6961c8bc7178c74384771d1612fc33e45e38a1a593a2f0c027003e598c243847b090a3a3c7458e8725ee143470b4219ac6e040407f802519fe33f410682191d0e178c2f586cc843333f467f810101fe009410685e11d2203f473a96512ca6086471f96472c96060c747848d1d16085c86d437186e2110ab25ccfd19fe178410c8e3f1d22121402e807d2ce6592ab29d653003e598c06380c919fa33fc08080ff004a08342f08e91090a017407e8e7500fa5944b3996772c97592c6be567782fe39dab39ccfd19fe598c09b81330dde1744366565184f2594474880252ce659dc2eb820c8a9315d42a4854d221159deb1b9672aca35944b3956758c7242a22f3c3ff2cb117862f085e6ace739ec1408e7d1d060a147488279004a598c67f8cfd06ee092c1758625064a522a8b6c4950c4645b2b38c31b06d959be3b287e510c11a460c086909b6f00d46db420b85d2082c2d3555d88ee55726a1c28d1a8559b6069813f00c542de28190b6acd7007403b566981ae5962b33d0431d0959961fb8ffeacc3120cb308e86acc7062c7415661890e11fc7488e8907563512b2fc697098d59768ba824aacb70354b2c5289a5123a12b2cd6231c7d595e10d8e7aacab140c2a15653843238fab23c0d52c8d594613f9646ac9f12641f9564d831604d2b25c0330bd1592623a839d0885591e10b8e7e8433086474056459cfe58861148e80a5931a0c96454898b46453a846c0ff2915364e13d824f1b26426283dc4ed02691a4623c907a8bd33a041078e7886e3184c1254223844639e20a6d0af0d221a3c075406b80d60c74054c1511d0101ae0a7806a80e30dc4100406b80d602a4745406b829a049c23b847508f63a1c7448e9101120eacab18cf500e21bc42f4806b29110c760ac831b86323a0a054c127023e048c05480e7211902a60938123026e0c247468cff19fa588471f815906360c7418a8e7b01523a1c8329643883a385a054c0a9015e11cc200847d090a3a247488089018e0a4c73e81a92c8307ec1b8909480e311cc044847708f211ec7438e8f1d220eac1f580712009452e6b6914aac7f0634097415784fa11dc02e80dd0172126c24a8e8f1d12020473b818110062034ae383f707fa3a14746815724e158f60a78e8cac77035c0325639849e0ab2b1bc31b1d0156a624995a8a48701fc921563582fa0604747848d0aee13fc2b9525b84022194820800324b558ceb169626ac63171c242905f125a0f6cb17c01323ed055e0ab8e80ac5b037414283ff254158ae1278848ac53115c74256279c7e088e1118e80ac4b0db474050db9cfe09fc06e83ff254239ec86d820f1d01436e73f83ff08ee037473c803300ca1d943f290daa4ef086c74050a183163eac099812d09fe006474683fd08023a2c6868e3e9f573a0443cc14d02a238fc2008e8c86db39dc0be817f030239d47478e83296a21e473d8295068e0db243cd1430a1a49dc73e8e87296a053471f81511d1a1004276813710f23a4414c837690f321e47d580072141588e1168e80ac430534740539ba20e54727adc0dd08f61a0c25445cd8ba61732739c4171a8939b67398e6d07fe3d6a739c3f707f639ca9cbd39b272d140632082c32bdd13de28084f70d990aae06e82aaac3f25cc548561d8a221b32b0dc4d121f1420e06c9082ac33054466f55ddabba38d2b0bd5510c2e203c86c8442ac2b035c20484ab213e018aadec04f2b79584e1d283ccac232ab451781c916d915c62b891a3018d583e0739502a75f1b7c9d7560d8036582e01483ccac13014c680508da11a05627e2cf6b1f8a3d928c7c083010e463a44cc5271131581e2938896ac0b168c6de560381ba55baa48c257046652443d95601a006) (ReplayFast.packedGroup 6 0x425473c8035062a06cc8a58e84801b09f4241831700d60324b118e3f00b200343be8e8b07fe06e20a6c1012cc60534b1b812c8373435c00185ea829b02a403580b719fe33f4093814d1d0e142c28881b90bba08320a6c13700d60324b118e3f029a1d6c84985e8829b02a409b8e7f09da01acb118e3f205e3a0443c80eb2a5e3a24667820e801f120c817806b0192588c71f805907c2003c18b880281530404b31812f01520404b318135025e588c18e40b1853603aa035d6452cb61dec03540ad90221292035c06b1cfa598c05691511d0502b6b118e3f00b25914b2d92771cf609f40568e8709223a2424b8e8f22d61ef40a68e8b09323a4434182af06f201ac73e966321ea3a0a035c14d1d1601ac0568e872c8a49dc73d827d2c4638fcb2d80592cc601fc92190550b7e1da41b68e8507460f3c8fa83ed1d22031405883790d423a0a1e7d6231c7e591493b8e7b07ea09a21b6c035080a58ea0a6c14d015a3a1c24596231c7e591493b8e7b2cb6598c74191511cfa11042df8f871d0a00d41b688070ed224b403086c31aa90db61e780ad1d0e122c22085bf07da0e641b68e891d22598c74191511cfa185c035844288830db47448e91015a3a1c24596631d06454473e861724ee39ec0358d4d0f42436422043cf815a1074743436d86da3a0a18ac1012cc604dc09683151d010db60568e870756122cb118e3f2c8a49dc73d966322a239f420e9643226e16fc22b8d4d1d0a410401a875b2a46101c2818e8c82af17548b2406b815a3a1c080966300d6055c097406b815a3a1c080966300d604d40abc50d1d1e11e424383cf1d1502b6080966302ae02b41b684ed025e01ac09a46c386120404b3190d282af49dc73d81571d161df4b118e3f2c8a09f43d2965b0d86100474696351ced1e9693b8e7b02ae3a2c3be964504fa588c71f965b0202598c1b684ed026a04bc184813724b51df62e383ce86db0db423e877d1d110db60ab8e8b2c8a49dc73d827d2cb60db41e7477d82ae3a2cb118e3f0efa0fecb14477d82ae3a2cb2292771cf609f4b118e3f2cb64a841e7c14d1d21055e1e7964524ee39ecb118e3f2cc658b40ab8e910efa39f4043929a8efb49dc73d81a900fe11dcb118e3f07fe591413e965b00b20404b31877d1006435c3ad84ed217242523bec4772c4638fc1ff964524ee39ec13e965b0202598c3be81fb0f5241043ad9523212a001c09b812f09da418a3bed6452cb60c24b12477bace23a0233cc27b2c7117ae1ff963a8bcf1e743b145e1818e008c1f6450584fe415210cc47707ee36b20abce871cf6086473c81571d2258b4b2c421984fa0174b3484730202598cb198e91092a126c7448e8f01020e842f383170ef6200c82a901b0eb6417c1ec907b06120864b13415784fa1254744849b1d1e179c040966908e6055c71f8033214e0c5e0c08e76841f3a0c05b820f1cf20324b3183171ec6364c73e43d380660c860648064836f06dc190820c84d309f4b2d81012cc61da4496909507a609a218dc401080e3a1c7c38e84844716742de414d891e1a3cb108e7f2cb63a0473b8223016e039c71f8059043639ec13e82251cf20c6c746813f1a86178484a86790eb6184c3d591471cfa3a0c0a68f791d12178c747431b81ce38fc73c80b70d1e123c080966319fe33f42188705063616fc33c86110b3a0544097812d09f21414a3e431b834609f4b2d81012cc607f4820875b21260c6c86945e18baa3a1c2df822301ce38fcb108e7f091e3a0410d8e7b04fa39dcb2d813f1a8642543d2928b0eb61e4c05685e120820674747820106f20c2469a8e8284473a04b2b96211cfe3a0473b965b0d1e598c02d827d045a089471f8e79034617ac746813f2096424c184875b208207f411185bf1d063de46c98e8f1cfa178c8578e888bd709f473b965b0d1e123c21884c700b60404b318cff19fa0544096812f0efa0c5427c8e7d0b9a0a4c2f54d43880e10047428e870baa410a667c5bf08ae4a223bec07f0202598c842812d1d1e0c242f08181199d19fe1d18e728bd719e48d680c68bcb18ec13b45e3830245aa2f0c4831d0e1074b30448981d2350a1f9c5bf0f490db62e3800d801a557c1f0421984320192134d523043300140fd410184320404748822385323a0a080c219020239fc1458e828203040473d8219052a3a0a080d65b04d2086406280fd1cea01f4013836d1d1e121c0808e3f07e63a1c11185bf084a0fb2111d65b04450fceb2d85c704474804111410184d2016c07e8e7500fa594482a905f0ef6406cb3181011d0e171c8fb88650026001418483e1219635f2080c26901fa39d403e96510432031408080ff004e33fc67e83f307ea3e821f9d0ad214e16fc01a966686db009c1b6847b090a3a2c743850d2c850db6b2d965904d2016c07e8e7500fa594482a8219018a009cb31836d1d0e171cb18886508020c247408e8d10f237421b6c50d07e60fac2df83f5215909a607e96771ce9086673b836d1d22178407e8e7502fe01f4b28801f2cc609a406380c9043239ec02d877d0fca178c74384891d120db474880270bca16fc329956307da14341fa841d1d1e216474545e5843239ec07e8e7500fa594400f966304d2031c06485eb1d05178e1b68e91003e598c13480c701923a0c10c8e7b01fa39d403e96510b8e121473b817f0bd5))))) (q (q (q (ReplayFast.packedGroup 6 0x200c3c6819706f90c2e0fa820906162aca3a8c4b50ea13f8e7ae8b1d158a1cb458f873515ae3fec43a87ef1fc61a0c1bd4fe38e5a3dc458f4aff9eba2b143968b1f0e2e1c5458e8aff0be6078c58b865326da0a6c7f14aff9eba2b143968b1f0e6a2b5c58e8a2105464db432993188ea32b1439a8ad70e5a2c7c7ae8b1d15fe288415187511ff52bfe90e8aff211e514ca71911c958b449c56b943316224bb47ae8b1d0b061454a138b1f1faa21c43a986890536200443587dd0daa4ab41b084b5072e2b9c1989299077a2acc562841105b6567c1a954339eba2c74a138b1f25da160c28a8feb263317cc58b51279eba2c74a138b1f25da160c28a86d50dfa21c43a9943325da449c2c1942726323d7458e8515163e1b5437e88710ea61a2414d8367014251c6a728276a6333d7458e8515163e1b5437e88710ea64c62a19cf671441509e2c1852d15e650cc7ae8b1d0dbe21447b794270e4950ce7ae8b1d25da1a14a13c653284d4c667b3864714414b6632986dd2369449e8938af30a5e160a893c6df25da3d7458e91b50ca62c5c96c8b1f0a761ba63749126a5b33d7458e943315ae4bb436f91b50ca62c5c32c865725b22b9c09b88d311aa4c6443e88710aba20043a98689054e41542f987691622147494c83bd2126104296cc53925b150ce36f92ed0b06145429d8b1f0df221c43a983471eba2c741b0839705361a22a14c36b06d24ff298cc6df285215fc25a931915cd50a628a86f8a84f17f458b520f8da2483a7aecf5d269d50260ad94d89ebb182c58f8f5d0a322bcc2b08afe9ebb182c58f8fd510d6130c302860d0bf22c445738b170b160ef42d84cff99fe3d7242bc2a30ca6215c96953fb80aa582c0f953f7879a013c23653c1a782330c32d8cc4a78319343298cc0a6bb190c22583c508dd4d6e247965ea5ff164c32d85caa5e7060491a52d5a13a1144063928b8ada526a944c0ff05d949de2a084c10a8549b62c592d32a7a3a72931c64d25aa474292dc6310c56490e149867ca21f1cd488751b5a36a1a12667c653199d272e29185270a32272a66ac07f19a9488602983cc8b37166c9ad51d5abf6419283bd587019641da8d9c2d505e9464e99b8952a0930a54106432f865e41228c0c35d06820bfc35f8706a2db194c9b642238c6e088a8b5c2db10bd454e23b84a6a27729ec3058a78a237072426187c92bb216ca88cc5890d4a46cc316510586361b1c88450f59dae3f52878d1a1108d436e3559428a1af14d48bb50d3857a1ccca834e3399c238ca3a1c4ff296d1a2e24d8299031e434c86d83610d1602143a193fa8d171a2c38987190da6435c14c818f21a6436c1b0817b01ee021424d90f121ea3504801846f08da1feca7180e906660e5a87ac6d10e261c6436993fd22fa57b48508470a1e302140c7831d28024ff4931468b8532063c34583769a5b0b241cb468b8532063c86990db06c205ec69690f10e661a2a878c299031e434c86d836102f646f46968f79063e173286dc299031e0dca86bc18f0532401404290d3a3060dca81dc1392075432e27f9570a18f0b54a1950b98e5e0d74a04406b890201aa856c36525e942860299301079941ee83283eaa0c7046c089927ea097014c7c75047809e3e3a821c64d27a940fe1998390a03711fc21e4d7d80b209f46be4fd984664e0207dc0fb25e53f3630d919306a53eae171914927ed1a8687481ed0d413a4683283ee9d1f18c422e82749d1b1594a4d4e8b8c724882744d35d0b6d3a1e014824304920a4c9394e858b560c6a741c34328d93a0626187c923aa16ca73fc63f222d39f697f8c8c9cf71c2489d4e79a6563f34978466d8cde19b273bc36328fe0c1273ac35d223139ce1ae953500a23f62738c107223938fe11883529c3f0d9c0ba41418dfe05043bf88729c034f043434dd18c8e1df26d6c36303be563a636c52718d9364e38a871d071d31b628d8c6c93f312d423849db93b627e22b7c1890add35360c48ff49a871cd48c04cff9cda10147384cfd8b4616743084ccf8b165512495c281248521e60748f92900f056c2ab843b26b11ef61b182e70226446a3d2c92b05e11df636995008ef7192c34246c39c3e0dca350c6450b7917a632495248a23036421445058ab254c2248c3b708764242220c2db0a4246321f9ce1102b6441491a43dd821e44721e7c6390dde1af488490f902c60f3a1e9c58d24590f3ead08572863b063c2b9431b889e36f218bc64728e10c563258593292109a61b090f0841f036428241b9808a411a0a6c28d0d2e0b3a080c0db207d02a61ae8fd880d70e748a940138cea19f424a8630801f1124b3a400d80d60034164806b1bfe3a0a006c0a9001a3a1c2818e8d1cfe053473d827d2c4638fc03580c900261024745800f1cee0c6c3c9813f07e5004eb118e3f1cfe053473d82690f22003e054800d1d0e143474785031d1a588c71f806b019239dc09f8181033a3a041bc8e830632509a006ce7f029a39ec13e80a909da00343ad902f2082003c080877d03fa004c1ee4101ac4603ac035400f801a1d6c73f814d1cf609f405484ed2c4638fc1ff84011d163a343be84ff001e3a3a006d6231c7e01ac06481012cc6003409681371f564252006d6231c7e39fc0a68e7b015213b403580c90166040467f8cfd0de60034747850909fe3a3420083d300ca) (ReplayFast.packedGroup 6 0x55a2b50d3ed272d53ee2d194faad3f0d84aa4569d820605d2b4dc647261942f624f90bcad330afcb2756978b1a3152b4ac1c11d055a4e3dc88371ec216cc11885890c595a4616a935309d20a92b47c647014209d2ad6c7532b5a1a1a85ec43b2179298e36d86fb10d621d43ee87ef1eca0dec118829b054609cc531568da97a0384167568ba7ee3ecab44c8532759114e8a4845300555a1e67086ccad0b07549f985a92c4d17a611885e8ad070d1c1c656818c761c7aa40c11b290159fe07a812ea11b423409752bf8b264afa290c7350b0d05062908140a1f70cfc87d567d83da09da887c639221d59ee39a8361072d43060858fe6833f156492541998c7e4302052c19f014a0662b3cc233261520961698824acef192c9d65673a0821d6ca91567188ee0f62b34c2d30dc23f0c9785667844a5996114964ea9ab53547b256638ab23f3ab30c36704dd596e36b965aacbf0b0cb27565b8c96234ab2cc86b0f92595e7388fc8aca70a6cb2756518c8a4c82b27c3670142191c13b564b82aa4472b23c58b07aa16c44a88e9cac8b127c8aa53a78b164e9ab21ce8b0d8e43e2b1ec3b709d558e610995e0ac6f18ac31882932b01193e148935a8943193c250868494e314645384ddb804e44f46ed958eac6b05ec38e8470ac6732841198bc2ac5f1c4c2bf562d8e261c6c1cb52dfa5be32c2b14d4db0a2e2fe2749c07b01023a4a965d0d900d5121605d837287bf12141ef518188f646027c1c475094a41c40464c6d9f064b2a4edcc6d13b5589e38586cd2293136426b802a87630ec48a456258c8e27e2b11d48324b5186e37d886b108a234c127861aac431b5c325932f22b24cfc46988712ade1d4c06e8684a2b31b5c8ac561d8dae234ab05cc5915d24ba45d44c6b98d632c2140c03d1abd06a60d482810471105620a9136abf318ec2d5823f0c5957b69678caca1630a3c8098326a10f4a1c8589086a53b021c94e4d6980fa35a2aecc0b50186131a76bced70df156be199963eab4f148c532558d808a569aac3ca97154654e454e49a5ab0e269428c8998ab0f146c2938b5ea59311ec964557987865272ab5c03101a604e4030556180fe09ec82a555f81d2131a10ccf451dba3cfc79b82191de544f6195913c9ae335c492855458312124c7fb802721c9549e11f85ab29d95406037822ea9a3113cb3a54b1a0f617b2a55c6491d1552462d581bea4f349e441d52038d4e480a7f9c71709163fca837c37d20de3feaa45c5231575520e33990a89c5b0154716547d83a6078401554659572384455254379e4a3c243418f28a8670b548df5427867245daa02ccab269232ba9d2c1c10e9d4d6e35f86b70d8a1b2cb2e534581fe59327abc17f1ead4bfe36e92fea07705fc81d531986be56ba976c18302b902561b08094a53711f490d46c18d661b02946c0e926b54a1e23b96648373054c0dc414d81d2053293ec3432bf149b631f958ca4271c24ab55205819655e242dc2c710b547ee0179586a3c31254a9351d789de47ea7f1c6411fc519ae31a866aa01b0614806518181b24a1a84ec4d12139455e7f4946485d70baca4551278c6a520a870c6d92689417638894b0a07f1c5ca68485d803221727f5c70b23ad3f8e1af94aa9fa7272ca1b45a785d2169a7ccc73523c13d7667a927d08d93d6e315863109324a6a2b7c54d0add3d660288fd29eaf03340cb4f31869a353a6a3c47f1a8e50144304e6f8b0e213e38a84688433213c10c8ea2909f068c8fb90410eb600e42f58e5b2b2608ac7874219834647dc3d487fd0b8e0864798884f08ba3cf2427c1a323ee1ea43f283a1109e3d6c787484f8b8e47e43d487fd109e08ac72d4e6d830e4542735c383070e1c7a734c54d1f3133fe67f8e6d08020ff41fc8e6a99ff33fc7348407080639ba734cf57081239a267fccff1eb12c7e9098f348d831aec36486c11d212c7632184b5078e11a258bc72f23012c4621a842f24392c2614f86550d0d2bfe14d8689893e1a22579c16f08d92b9e1b08d2c95af0d8481f41cd839a2c221dfc3351a8507361df8b1f0e5a07342ac8f5d163a2b5c579852d0bfa161c58b849f1f612b5e56b83bf163e17f457383bf163e07342ac8f5d163a2c5c1ea926d0c0e2c4256bc3bf0c1e2c7a562c2db23352ace36f837b240a1c9a510c12f067604d24c7c73506c243846a148d5896a11a2469d1570df5219624d867a8ea3041c9d243bfa5260732185c3311a850736562872d163e1b5439a8ad71eba2c7446988d51fc61d445738aff16220c2c2948ffb1fd64a34435887110d221d414d82a3053e0a9c26187530fa61fbc3428657131e41f43cc8865039a3eb443392010b223dd20e6c6ab05ba3dd42d883bf039921963968b1f1ff621d43f7898f162e2acc1048a2115ce1cb458f85290e2e1c5446a88652632028482e498f8e6a2b5c0c8837c86173f8c3a8830b15e6263c7ae8ac50e5a2c7c39a8ad7163a234c46a8ffb10e221a443a87531ede1fbc3448685053e0a9c32b812715663f3c893818106f90c2e4c78f5d158a1cb458f8ae70daa1cd456b8b1d11aa147437c8feb10e221a458b87530fa61a24342829f054e195c18592ed06120cdc98c88650aba48d298cc7170e261c3438a8ef124ca3bca976cac50e5a2c7c36a851d0df221d43f788691ede1cd456b88d311aa2acc7e7855d224f)) (q (ReplayFast.packedGroup 6 0x21d43f78ff9090e0c4c1bd81810a21238e36d82d3235d238659d899f11c623845bc923523d236947fc567d8cc2157ab1fc30d179956be07a963ea3cb56bc193461d846656cc8f2861ca59b042c29392cc9ef71cd47bd56138cb63fe2adcd1490aa155d60f3958eaa530cc415f967aaa2307a40eb802aaa0f1564aba54dd8c8a59f288bc365222d534ea40913c89ab1b44384859d09a9533e28c8beea95b061c6d054959cb63ae409c8ed0897f12fc25880c6a9133f0407c50f59faa21d43f7886b0fba43d4a67837aa8871464adc49df8a4e14644ef528b89a24a2a9e1d5290c5d4d5605a93c2a6670b8c18c9495025d411e234904708d94c8e28c8c28a593149c2918982a31b14642938984a183122c83d4fef8f820ab2758c18f018d3816702904c9c1323446094c45815203d45d042eb85d6529a5d0d3f32a692d26978935506f52c9625d964f062e487402a96128d131b544c7967b0a2a0a6c37c923510e215643a986892559299626993f8923b0d1c4c744dd868e137248dc1df2c9d1f2e0e09652881f273c6228155081e273c62687cb1756507c5758b53123629bcb67932d02b61f1ca6c87d3158a30c248dc70b1756507c5758b5305b64b5c91d86b51d1a0ddc148885b29ba07048df8c568f97273c61e4155939e31144e78a6515d62fac5d5836f16a60b6c626891b123a103c61e870b097605546ee8f25247629bcb6496cf1c1239e43e5817f053a4b220aac4bb15d61cc45a9834f0b0a477c2ac815527ae4474b644a658da6103c4e78365173e30f24e7cb49081e2994b50840f14ca2d245928ba127da273a613c4d107e5273e7f78559139e23dc61949cf939e110461348f7a96a23da0cfc515033d2996592836f081e2e845a48c3f231a4e5c7588ae122461f243ee932d209a3d9453281c1046219041b393229d63463408b83431d612d262078b250e622d2486051dd8f924cb2860ce751fdd36960c084870cc6064c2af4ba1881e2e8461cc73126662d2628a91dc968f0d9c83f4b458a4e4302592c40f164a2d246d28aa70daa30e43988b472886534c5a254438a324cce91a8e758ab24d3a61ccc392182265a6d2c3650da62d1c5cfc70b1cfd298e11992ae9257056c70f48638466410a424c7352a0d103e2078c5917562d4c3708c4d125630f226ec735072d103e73a8a6310c636945cf82db1092146436a84e509c61374207858d054a4e3c56e92aba24a0732424c6d51faa48d443588690ab21f743e98e111eca056c1188553099245ac2c5858d25564ccc4249390a55744140e64b9f94c639d46d282db0daa2e7c27282a515bd36965318e7516a22a9c5a38da509ca4b9a6d2d2b525b63fe432494ac90c7298c73a8b4b15c64b9c43196ab020e056c6d24e7594c62e8c5928abb0dc20b4c9b282a51ce228f2531ca631cea313462c8b5317561b84495d2ab0fc624aa955c8890e4a4944468864918a6534462b492b8dc238447b2815b04623114a6c91051862315c26588d10b1a45ac440430d85b61b547fc8f6b062621ac43488751fde06043ee87d30fde121c7b2830d06f603644954e7594c6544428a92ab2dd64e5c08b833f1cea089c0ac518b85b6462a955ca632a221464b7194892d624aac708815b28865ab47fd544386ca510c08b8174a5574aac3ef54439fa64494a249442adc714541b2938d18725b8c5a256b18a2a0d9461f85270a3221f44e88c290ab2160408b96e721155446a448a632a225b94b768b510daa3f5443592350fba15647088f6502b608c4b588552addb3f544348f6f10d61f741b286d32dda38447b28fcf256a056c118855911ee154c36593bb0a86067c8828c40addb1c2c5a487352726365c5a756e598964b6c95a8ff9188e312432494d0aa235224531951116a2463616d918caa233f5495a8ff925b621ac43488750c921f743e987ef0daa5b94a568f6506f654441518848a95b2d3ca688b4ca9130d945318ba9295a5222ad6c64d2b595bae28a898f24960cfc2b08fd2add3220446856e788b605eab72cbe729a22fa2a56c5150a4e1464a5689a9173a5b8e08b8561211605ecb70c45b0b01522695a8ff925b62e9c32494d11749298e61e8a63173e1454b70833f033e4e5a61cc527132d2e7e5a38b9f05b61b6c37c886b0fba0d4c11888691ede3dc43248c3b23e2234461b948918715b861ae8515131e5b7c9cb498fa34a263c92556df822e5aea0cfc19f10f93ac62728eb097c3077cb324a63987a2d1c61d8be114c62e7ab6ec6710ce6031ab5dd00d02e942a6b5d90a8adb745d412456d984664f52b6bcac51eca29841198c2cadab20c441e93d4ada7005421e42b185660ac2b68c2d5279d5b3e5d596c90e9d2bfe57f921cad9b072486348258dce2092b56c8750fde21ac3ee8ba118862f8cb568b48ad935b24575568f86ce5a3ab55cba3189a312c5f28b4b2d562b8ab65d4b502e952c636386cb29615b260e48a6ead8f061c2c2846522fd5b160c38174ad8742840bd42bb85920aeab60c1c12cbd5afe11086a2ad7b17f44e94fcb9f964cb2b5dccf50bd95ae624f8f66ad6f07048c856b586f65ace118829b04e55ac688284c918aa16348b556af89be45aab56cf6506f608c414d82a304e62992b55c6db05aa0a944319357020e056c1518e1f14cd5aa60e092baad4f0d8480456a58f9a20dc4a956a38a76) (q (ReplayFast.packedGroup 6 0x211426181cd23d2311296fc6ff10d21f4c9b2858ea5331bfc929c86b108a130c8f4c58d239b474487dd19113bb0edc4e7c1c120e9247e5bc93651469219e37b89ce862316fc8e681c305a621d43f788690fa621c43a990fb0621194691989fe8623277448f8c7309423edc9d683810ca206444338310a39b29cc886c86921f70b4cb905075ad1e50bc848458f946a29dc5628a4887730ee42c785b09f8b4c440e64c45a56a2c4a4e5d55702620b9c88649418a32149c4d549198c8e026492948e1853659120e2c1c503be599444f48978dde1b2444b947e913f077c49482e5113d14a613b852904e9227eb47964f0a530acc12543f39ff656b443841c58be617e40e243038792015e04e8056838b071419681c506060fccb8285290df221ac26187dd2dda0d9408b8e83038205d48c8815b170a38445ec4529ae0e5c1428c84e326a631f21f9c3030dee14a436a85ff081e148c1f996ed0df25364acd886b02b62e14adf8bd88a535ab437b85ff25bd071618186f7038a1bc4171820906560c9c0c5852906ba54d41b4933310ba17fc44f85471282246244fc7352e32469484297388a53071417186f106560824193818b2e6a17fc47041c5860616fc37b86d5113e5c3c37c886b0fba14a40e2492f844259ea294c5292e3217fc2a141c58daa5c3c37c886b108a255c43a87ef10d23dbcb76892f170a23945a08a3716ba2cbcb928f73122e3fa40e2837b23d20f041dd82e10ab60604150829d101124be1078bd9061a307a107c6f910ea1fbc4349353122e0f041dd82db05ba0b7c5cc88fb0e823fe4189837b0cc24bcc10749178b1a4d4c26f874a913f0c0c36a889f122e5c6c1f949178a4e138c504935313fd227e36a86fb10d61f74294ca8f195a2dcc92a8bc687e732645b48bbf235e2a12181c3f3065a0c0a242c0bd09090c0e1f982e30de20cac1048327031617fc369830306ba54d4739933310ba14a47fc92b50c9231a44978e7304121bc4622927f112f0f9c2f64529aa6a070417186f106560824193818b06ba4ccc36a85151232245c294889f27b6225a48cd53503aa39cc05480fb1395245e48c93db122d272e73982e30de20cac1048327188a49fc1f391cd2b064c4a181c2e30de20cac104832703161b4c36188e1211a52dc09786c70b1203d418189cb03823f5495a923510d6156426185530b663232470c2e30de20cac104832703161b0c83a8dff06e6238405e896e98d31c2c8c384d127f125be17186d302524f9c9f948e186560c0ca81822e87e717fc2df86f7081e23841f990572c7d1a2608b938a88835adc74143f391c217fc2df84410dee103c34486d512de1be443a87ef256a5b2c4b792b50daa1be443a87ef10d6206c3ee84c326c20ef494c85b103824ef435484eb020e0d9418286cb07e62e5c9bb8a4892df147429489ab133225bc4ee89e105b608cc326858d1f99110647085ff0dee103c9be86d50df221ac261844116e2474c5b64441a56a31a45e2844113e923862ff86f7081e16fc7e288e121f658fe29186d52e5e4ad4b1f8b78ae5f1b549b0963fad2a4a6287dc35d21f54b1e9639376a1f7137487d818b21f923867e285ff0dee103c2df852311c21a2619e868891c313b47ea886b10ea130c3f7963f11c2474cb65d72f146958fe95a971b277b30041868bbca6c33f544348f6f0daa382495a963e9f8b17fc37b840f1f8a0d0c2918365277a045c74182e7234e07049f993610896426c11390889f8b0d942ff86f70a8e4e5c377840f203e3f1426896cb05ca5bf41f3948127c251fab65c70b06ca407c36986cd20c65b2ab9cd3fd0b095cde263846aae6b0d94999573383ca014c1834fc5ae562d8436d86f910d6130c7e291d319093f167e28bc2a6c35cac0bd8b6114fa022c36d825b26c21be2b98c5150b0e276a82bc11720ad5cb636a86f7134a1be443a87ef2e5a5cbe9bb8b3eae5b1b5437b89a50df221ac422941d1646218c59d572b94fa32141198bb6a7e3162436493f10b655ca632693acae4f425423a8e30ae4b1b549a9554b868651fcaa557239b4a2c4a919d3b113f9415e1b0938a92771b6c58289391276328482b92330dfa00f4270810910d648b43ee85990b2e1ce43cb81d1178658cc70c57218fa6466a88ac34322295c7e9d881ccaa97552c012941aae3b32e4b098cb4ae37158447b5719867a263ab8bc18f21f95c56243855e92af255c8628946ae270594a6c51ffa3fe0732b88c73527fd5c3e28c852713c55c3629c911495db1464576570b86be0afc26e57098a322d5ab83c51918e55c1636c86db16b95c0e247867aade709f49054b55ac262c3a55ec51916a9285e0e68abd142e495455449f18dae5bca4cec527133918f629389f084d318f43688268ae030724a2d56ffadf607940ea96f8a563027495856fd8d960b9c80b56fb86ca4184183811b28fd5be61b2948128fe0c02b7bc0b7016a02e41bb90d2adeb1bdc30289ceade71b6436d8b58ade3078cb2756ef839a288c8d78ac6addb32e45bd8a95235e2f3ab75c1e71d055b9e0c48572adcb295c609925517255466a8c8880adc7301c1868bc2a62b041c98a56cf8daa1c92b64d4fd06ed5ac62ac849f0b015ab66568b73151e46bc5e356ab82b6022c8c156a186de3c9a8d7c2331f893f96557899f02164c526d2c2d30db639c47f245119ed6) (ReplayFast.packedGroup 6 0x5042a184f310ce474c5ab8b7709963f6c2ac924d16d913ce4f888672b362de21e9cb4d145259dc5a8431190ce474c7f242df828206b47b5886b0fba0b7c18881c507a613cc32e92b514f119767b5886910461f4ca1892b5158a2f52279cf6b10e21d4cad3958917490f4e18883d307af227c0f3966487a70c440e282df0dee050430843118dee05042a181ad062217cc16f83d307ae13cc37b834f1ed655fc7b58871108226f49f444f39ed621ac3e48fc927be138495a81ce87af3dac438875310d61f248868593176a48b42708fc887a7555c88e43118dee05040d682df1ed621ac3e486db0c22219cacd83d3188a0c4499543d385be050437b8da50c210b7e30282df046e07147b5886910461f4c43587dd0db60504b7a959b2ab250c485342df828608de37b81410a860d3cb5041f9826204cc01280c1049507de32d90e08287077cb2f41418c1a06b40fb81c5028207e430489f10df221c43a982dd028608da16ecb5d16b259dc515423796f628c4b3b8b76828727c437c88710ea62104435884510d20fd47b9858d2bee43141dd83c1122e069c2748143046e50745c0423787ae59dc4728b2f04660b84b69861e82871be443a87ef12ce28dc5138fb705c245340a141f983ee18340e289f10df221ac422814103be1824b47814504622dec9c08b76828721cc3bf814283ef050437f886b03ee2664554810b24063f9c59341f78db205040fb897f03f218244cf41f98dfe21ac422814526ca259a0fbc60909961b6430681ad028207dc0fc8b7b283a28c20fcc1f9141e507455a41f9968a4d9451341f78dfe21ac422881b014205145578b6d021658f4b1241459ee616344ee95f6828305040a2860d256a278a0a2c1ad028205140e2860d0c123dac438875303ee31cc637955d2b0507de7b588710ea621ac42287dd10d21b6c7b9858d2bee07041db907514f2245c16d8bb12cee28fa0a2c1411ed621ac3e486db27be05143048aee828b21143ee8f730b1a57dc0e083b720ea285a0a0c1ad028a07140a0860d099618247b5886b0db607dc4fd858d22d626ca0fbcf6b10d61b6c2c9916b1362164c7b588710ea621ac42286db1ee657dc1db89cf136e59dc4b441418c1a05141fa8609035a3dac43487d3038a050445b955909963dac43586db0b1a57dc1e0885f09d20b7c16e96ac82831b6c0d68f6b038a21c4420886b108a07e40a089572e3a1b6c7b588691046132c27990b3090621cc3bf95f7078213a432e4145835a132c30681450bfe18240e78f6b10e21d4c11b877b093e07da11bc98d07a627ea0fbcf6b10e21d4c43588450b2659dc8e5922d08760c5c4b241cf940a4e144c841458c1a06b42ff8f6b10d61f249ef88690fa62b141fa8ac7158605067b588690fa62b14439877f10e21d4c42086db0b2607e41eb967722b2192cb2d877b0b960a9c02d81f722e608dc0c887af028205143b480312c7506b69bd86f910d6130c0d681cf1666474c59d85f316662cd49bd86f910e2210459e91e90c0a2d020e7c6f726f61be443581ad0a86130c0e781c5069e17cc43389bd23a627020e7c6f726f61be443581ad0a8621c43a988410986197c5ef8bf323a6164c5f887bf05de079c3028bf70ef6192c0e785c91dba0ffc1168e428cbf4dec37c81ad10d2208c32f89c3137650c61ea90b28cbf4dec37c886910d606b432f86f70a8621cc3bf8823103626f411284cb216658845f383652862041c18282e7026150c6a1884eaac434dec37c886b0b260f548b58b8a9f231be4434882310d6130c8598f9117ce474c6084f9187aa219a32fc6f70a860d3c4de89c31302132c32f49bdaaca5aca0d6c5ff137a2cd426583f526f61be4438875310822cf42c983d7245618345a091590c96596c3bd827b035a172c06e81fb0f521f9425249bd8bfe0fd49bd86f910e21d4c420886b108a18344de8bf317ee164c32591cb2cb61dec2e484752a5e03747c849bd8c1a4dec30486f910d626f460884cb0b1a45ac5ca49bd8df221ac2c989bd2c42132c8b58b92ac431be443487d3158a58824dec6f910d6132c8b58b988f7f26f44718acc839f164c0fc91590c96596c3bd81a50c36037415487bf039d5aceaab9494a22f1b4c88b5253a4a61be299ec58d2c7d429e5399255175d197e2c9933c8cbb05040a181910326429a1ebc5930cba0f5c2e441f98b26197c0fc56ad8df221cc3bf88691046050427a814303260e6c8a6564596ae4d94515563f93ba4742b0bc3b720e956fe32993acab4f21a43e9886b0fba5b5aac4ca3d2cee2ea25daca152cee2ba253cca7924aa2ed2ac1ca732cee31caabfc8691ede5c7c58c510d95ca4434615555da2b25accb2d555998de2b145e554a584de09dc7b19558a93f595c0e6542f8262527c09953f998ee2b145e953e9932247a44c253bd86de33925bccb7b16ee2de48f48b56a6fb1c2c6cb4ddb86ca376a1b8c6c706e14d8606d955ca21f1c24887534589764fa298cc72f26313a4e03e8e92a6270c7c9a2531188ea585a8a6c0592299024601780909afb03546be4fab8da63eaa6c5c0d31b154b5636394a48767134496a4101830204021b8c3b306e1277e4ef9588a133035484c5021a04255fa950c28525414afead38a908d4346dc35051e98dc64afa0f8c1f12df536960e285f90be636948f452f3aaa627128f4c6ff10d6)))) (q (q (ReplayFast.packedGroup 6 0x450c0ba871727fd0e06a6783810cbe2fbc36d86f917c621a441194310be6302232fc60907010f4eb75814087031b6ca6786f910d62fbc60384cb0b1a45ac5c8414182820e041e9852713410f4e1c0865f0db6271437d88750fde21a47b7889b113a4bc47e7848706f6439c06c827f0302375a1c0c14107a6197c2918997133a1bdc4d28515133615841c046518cb63dc21e9c65f0ca21b6c0a086fb10d621a43ee8f6f07a6148c4cc92550c1226a24ccd44525e2196c2f8897687a70504328865f0db61bec43587dd0986138c8e883d292cf2b3452893d117e1227e36d86fb10d61f2444f8fc88ca31b6c0a086fb10d23dbc32f86510c0a182429188d113ad19460a086511237148c43346518cbe1b6c37d88691ede183432886db0621227e273935286231bec43588450621197e293814089471b6c8c543118b1a4d4c4ee8f7485bb0b4c25141f787ce06b62a3901682874874a578316828306b40a081430dfe21a47b781f7038a2dfc9288b84846f2bfcb2741f7835a05044d082370399073e1db81072241050e30281ad0282050c48f81cd0da60d945b38b9f16e1050e161891b06ce06b40a089a10dee07340fb86d503824b320a0c1ad039e07140a08fd510d23dbc95a931b170105060e78979039e07140d6814302822ce437f88710ea628bc5b9967716dd05060d681cf06ca05040ef820f96c2028432391eb12324a2c84041438c0a06b40a181cf038a1bfc4358b6d108a28bc5b78b290466196c9ea41438286073e0d681cf041e0c4416e92b515690b7637f88710ea6197c44f82dd21ea259a44fd729144d197e4d182dd165d0c465528995021646c459142dd821646c2107c605035a1bfc43584c30c1a1f2418841cf8dee0d3c0d683670dfe21ac42281cf041e078c32285f30c12529414d941917025a3c2c9865b26d5083e0d686ff10d61f2494c8fe4839f0b0c30281cf0c1a2c920e7c60506ce2db42c686f7041e0e2a0d6c89f039e0b7436d86f910ea1fbc4348f6f035a197c0e2899926ee494454c49998db61be443487d317b225fe16d830e8cbf197c0d6c1ad03be227c36d86f910ea1fbc471d64f05360dea0d6c1cf0359227e16e81cf183e271436d86f910d23dbc44f81c524a2306244fc8e303990b760a081cf05ba227c4bcc3650da6259673f895786de1dd244fc6db0df221ac3ee8c85184e2f1216ec2dd0cbf1b6c0e786f910ea1fbc43587dd0f92073416982f10cbe227ca6a93df1369227e9ef89788cbf07349ef89c485bb0b0c48d83670db6073c37c886b0f921bdc0e6932b041f07040fbc5f903ed073e95a82dd0cbe073c0e29613061a2f520e7c2dd041e17cc36d86f910d23dbc43587c9256a1ef47e493df09c2073a3ded1ff25e1197e36d82dd0df221ac3ee820f0282197c0e287bd10e74ad4419ca5d24aa2e623dec1e706ca1b6c37c886b108a1bdc322918f10661ef41149129078a07c23dec7bd0c8a0d94a6e95ef013608c4350845d2116300c9c08bfe906719148c7860903ce0d9439b8547106644a40f882ff07461afcb7e483386ca08b4008920e8cbf0b7436d92b50cbd1efe33a8f448cbf271c56c8b4517310b76302820f85ba083c3df81c50cbd1efe36d86f910d61f2462293df256a27fa107c2dd1ed621ac42290c5256a1b6c107465da56a5bba251c2db15710b7616e86db0cba1be4435886910ea1f747b787ef2dca128c3d7c7310c7e12ec5a4465d8db61be443584c323a6183443342dd83f20b740e2865d0cbf4ad4b8e465d82860b760fc8f6b10d23dbc43587c906ce197c16e865c8eff1bdc30842dd8dee0d3c2fc82dc8cbf07e47b588691ede21ac3e4860d0cbb5c8c62293df2465163e7b588690db6163a0fbc34f0c1a07da2c7c2d3122d13ceb0b91d08947584cb7143d78d7e5bf41f2947e87a725d492a89b085bb07dc0e0835116a907e636d925283ef0b0c32094a4828305040fb81c503f22cfc4d08b5b16fe3db4438875305ba0f5c51a95bf0c0a2e1216ec1f703f205041b281c516fe27c436982dd146a2d9c5b8870b1cfe5cb45c242dd83be593c14d82c3170a194c46941f983ee07144f881410df221a47b781f905ba07dc0fc81c5028227c437c886910461f4c56290b30c12163c5d342dd98ee18141e941f983ee07144f881410df221d43f7886b03f20b7427984a30dee27c437c886b10ea1fbc279886910461f4c859840f0b1f0f549fc44f38fba31dc53b8c710b160e2ca6a8bb2894705040fb81c513e207e416e860d13e21be443487d3158a21d43f7858f26ee2f6216ec6f905ba21aa1e9d25118f907e60fc81f6870312d42c041f983be07e4b4742dd98322fd4609858b099645ac5cb41f7828207340fb89a116b6042c36c8fe7165907de0a081cd03ee0b7436d82d30df221ac438886910ea1f2497987530fa6208c3f7955b07a618142f993df13aa22744f08a03141225e41ea8b0907023d9c9d68833030211ec2518dd687a7182416e42df8f32074216ec141039a07dc48f81cd0db61be443587c925be4f7c4fe41f7828207340fb89a1046f042c7e241f7828206b637f886b0f92527a0a0c1ad02820b7c11b81c513e21be4438875309e6197430283d313e21be4438875305ba07dc5c0941d146507de2c981f68cbb13cc1eb823689e708dc0e289f10df221a44118871108221ac26182df0dee) (q (ReplayFast.packedGroup 6 0x19348da465f963e197c9128e588e8f3d0479d86171dfd1cfe39f8e5907fa395239fc401248d1a860d195932b99197e79583f71ca5186e062873e8c074f043df4599a2820ed2220d3470df50f4e28c8bf08623130c42291d1276a5082107c6d50c9a186a0f6d3272a0e4d220a2c44b02ca00aa0a0d64f04e6487418b81af2a66514c98441198a4e26fa088c14103da5bac088811903da18145c286d5167e05149638a34828b04640a281ed0222083c88e8b4f020e148c7e241ed823204440a28141062207b45ad89790a322e1496d81c516fd0c4608c8111039a3fec48f886b223a1f240839069165905160888b71023304642f98111028a3dc4326865b170107e632681f926e1083e25a92f8828b181408cc141041e04640a281ed822e0d940f641458222083c08c86d306ca05145ab8b632e121b6438586f91cfe21a45bd8f6f11a105160a28119841e044408c8aaf06223fec43587dd16c65364a908b2a862304640888aaf16762d5c36c86fb10d61f24b848311146243d45954311a62a447208cc1410222083c08c831107a62aac9b28a2c87a714bc2b08581096a219c1de97248233083c08881410622046443584c323a20edc1de88670a7201d425a84390bfe558c73743118daa0c420a2c141028a1634b4a8f74841f083c0a096eb041e044437b83d3271a2ce42f8860316de2dccaae965b054628ba1e9c111041e1bfc43587c9155a2ca4a2c906909c217cc9158b6e87030b54a5c420f8222083ca248b6c841f0504088820f16da1634b4a838a841f04441078b6d155a584499c420f82220e045b68aad157a0d9c99c81c1041d0e0637f886b108a130c5b6858d2c7e0e2a168c1c1267105160e289f082331bec36c964526fd04460a081112dd60462088c1190db61bec43587dd0222050408b836502ea056c7088bcd0db61bec43587dd0232050408b836502ea056c70884c302220714741951717a50466088865d039904460a083812dd6051422081410a5e044416886db02321bec4348f6f10d61f743e484ed07a640fc3a394d902f6056c0838e111f924ec456343d38db61bec4348f6f27621b6c37d88750fde21a47b78a85126624c41bd906f25e23f3c33182a107a50e060a281410702045c1b281ed08831b6c37d88691ede0b4408893b10db61bec43587dd178e495454743818db61bec4348f6f27620444168814502820e0429786db0df621a47b796630b0212d4433959b0a465bb2088c44106ce050408886db0df621ac3e49657014205040a284410da2191c1b382d10b321c2c94591eb09a2461c9ae86a10a5e5c4c2b0911d0cbe160437784bd1eb24202350c3670e16483c37b87368b331b6c37d886b0f92595c4348f6f27622c02220c2d1028249f436d86fb10d61f24b2b831110d23dbc9d88b1285a3181416842dd810e020c13a42d18b320d940a08117028a1e7416e86db0df621ac3ee84410db61bec434886b098646440e0830505a2245a2ccc141028a0b743ce83818db61bec43587dd070211065e1925515110e0636d944707010b760a282dd02810f4e0c0967c85bb1b6c37d886b0f921e74b2b831124fa2c1208cc11907a60b7208cc2dd028a050408b8365023207b60bd87472d7504660a082dd0db61bec43584c30882301a088d1b703da046408886a1078a552a0f6c1ed0c8e0c142cc86c9273916660f691b7060a39dc36491ce85bb226c3de814502820b7429786db0df6166436d86fb10d61f7441942dd8f7a226c16e87af0db61bec435884514aa30345c885f31fb230223d7c6db0f5e1bea44dc0a106ce05dc0ad817b020e1b6c37d886b0fba0b74152946490e7163487d93528f7b18140a286db02821e7437d82dd0f5f21a448b8c068f3b14bc8ef47478a5e422c2b096e08b3321a47b788710ea619349d581f9ad621a120a2c141028a045c1b2938a828b1b6c37d88691ede05140fc859915d91986291851915b9166628a851923be4ec457a41f98db61bec43587c91f9213940a2c1f9028a050409b85990c0a4ad436d86fb10ea1fbc4348f6f11ae2bd446c8ff91f9e1984331831306f6157406c8dd68cbf1b6c37d88691ede5c7c3de459983f216bc36d81450df621ac3e482d31f92197c08484e1245a48ac2cb85990be61b6c37d886b0f923f241a8803d10d21f4c169955b116e1d1c3ce81d1235e2f5436d92c68cbf18140fc465d8db645e437d41f9828207e432e865f0a322bba32fc6db288d197636d86fb10d61f2444f8fc92652041c32f858f8a464c8a0fcc58f03f221cc36d81450df621d43f788691ede1ebc62241f98b1e21cc0a0889b222607e432e489b8db6566c433458f8db61bec43587c90b1e226cb2b92b52dd9226e43986db028a1bec43a87ef10d23dbc3d7487392760e062c786db0df621a456082db122d05160a081452dd6051436d860929b61be443587dd0702181488e887287031b6c37c8869104621ac3e481071f922b3456594310be62b520a2c3810db6259c0a294db0df221ac43484c31ede25e44cb414582820e040a2889b12cf05041c081450db6197ca6d86f910d621a42618f6f12ce265e43391d31c1230524b3c1410702051432f94db223a259c2fc86db1f21051608381170db61bec43587c9028a3f244b38ad30996163416e885e828b1b6c3e488451f922b4c56685190289226e29c91148cbf) (ReplayFast.packedGroup 6 0x28be8a085849457087444b45cf8b9e39924f0d47f1d0e1ef24eec3ed23ea44dc06293c2939718d4893862a925f030405a82ce924b39941fd8f4e923f0f0c51547bd8d920c1ca3f435d8c9a32ea07dc0fb065a03ec026807506ba277224ec653194d0f8e41786ab0b650d7607d804d0a66415a19ec5a9060d09b6121899681f70cf407d892f04d90bee3df877484db03ec1ae833d0da63ea4ac786c50e6a350cb3d8f7b21fa061c0c7941702ed03ee1ae833d01f60c0417380a904da062c096426d867a4e5413640fb809a183417d826d093a03ec05f831d2372249207dc26d01f6044c17d833d123e01343078541093a0dac1b48ba107864bdc515956307c642d4235449d867a4e5217dc49d009a09b40ea80fb0f7a0da42ff836b0de6079c17d86d30f7e272c4f085ad00460f946b692f71457089c21c49e184da1ef407d804d03aa079408985ff0f7e0bec4f049cb84da1ef402681d503ca03ec08983690bfe1efc0ef8d3d05f61b4c4e58a278c6631b224ec04d04da07540f280fb02261ef41b485ff03be0dac17d81e70f7e12724f0c35d0da63fac63694b321dd127669e804d0da613fc281947913964c7c2d686752136008ca598ff125ee12724e5c63907ad1efe3848675044205a23dec0fb0de609b417d833d09fb084c19343d78b52259c7ce867c860f11346de40fb809a183419e89cb07ae09b48d281d5290201341f28307067a03ec96a83e5089628aa07dc70b03ca46940ea80fb29020bec1ae833d0da6112c8c2855102d613f41cb8d6d0e2a11ba1ebc04d0c1e32240268a2704da079c0ef91a503aa52041f2833d25aa1ef40e089e107ae1efa513c04d144e14c46444a27809a145413681df234a0754a4081e713c23f5443584c3144e1aec28a87bf87ca1efc515c3c327711efe7ea886b108a10ec3df4a2784da07540f291a501f60c1c17d81e704e20d7419e86d3071e1c3451586cc93c309b40f291a503aa044c67087bd060e077c19e838d0c3634f46ea914e888b4e242a943d78c7a4cfc4f94307844209b6026860d009a0cf48dd86bf0c1e0f5c8d289e10da60d7418386c50d920b94136958d00da01cc36585ff043a34349388425076a276c2a0838d088a375410c43d7809a0cf48dd9535234a09b4036843707ad2786115826c8f7f3204b959023190909b6026860d009a0cf48dd953505ca09b411785ff20920e32136c33d2a6a272c19e953505720d7402683072376469415f96fb023617fc164829b0c1e182436486cb04da0f941eb851508560ed42268445018e4a2ca5a81770116117c3df8fd5145e21aa3dfd3c1192232c434388530622326a3dec5ff009909b635f8431083a5bf2026c33d0099077613682770c765972026c04d03ba089ca9a41dd809a0774113946c83bb4694b7f801d009a01dc05b80b505920ddc1c6404d83ba0cf402687bf1a860da41b587bc8f7f013419e953513c20884386835d0f7d27860cc804d2a7601340ee86f305c639cc3698f8f144e278251ac639132d27860268e7305c6077419e80a9022654d44f081ac94574fc4640404d867a0134b3d87f7009a0cf46a187350da63dec1a0833d009a59ec6a1828b03ba1ef68d2835d0f7a031c17fc56727fa4ab2026c33d009a1b149dd835d1066278417f48338a8e278a0f5d6fb03b207acb7c404da34a0cf402681f106ba079c49841f7804e1bbc0fb404d83320d7419e804d0602046c0898a2b234a077441981ad8da6184453296fe809b28ac8d2833d03ba0d740d6811728da27741cb926f09fe01340ba947f28f6112c84d41ad85ce1afc3658a2b234a0cf40ee96ff106606b2515c221059628aa517c7b52e56096453e4a2b867a41841ae81dd234a51b4b7d8307022628ac13890b894571afc36581ad835a0f9c3084a278106022405980bf2e6d285e2ee822e893b12740634a0f831e0dda504c6ef24fe17b2501d4b502ed226e384884919ba226c68b49e3a72e00422e7cf53080a3d2a27bc5cf09ed273e2838580938b167431b8f5a8b3316644e283fb080a3d322cccf491cbe0ffc7a3433f8dc21eba10fd4450a4a25f20eec33d067e0d7410f81170226046cb07804300ee02dc05a82c9072e0e3438a847108da07742cc421f867a0cfc1ae80a9060e0c0410f82e72c9a0e322ccd53506ed0d060c796c6867f273c4f1872f067e0d0429f892f0682350cb3d91a50e5e54d4b7d90610d961b1436490ad2066460c232846708be17f42cc858493c7273c29e8735067e150a4e7c9cf162e27861108832939f2784a0f833d131e273c2dd83c523125bea4d2c3a9004e00a474389a4913f1b4c089811b05f241ec44f80c5048e06fa4f0c9cf067a190c1ae81e72251273e4e789dd822e4e824e7d41f0c220cf448f89ca867f045c19f49c7a3f207f413e8f1e938b39841fb8e628baf175c117499b8e7e266a4dfccf522ca43fa4ccc9991c89247e104891e937b314495c49a5a95e36f24d0c7331cf5266e79b92491cb5179e2f3906c93333bb41ff8ef0932f004c31649798526090a4b3c62d0c5e0224670483386ba0d043978396867f0cfc1ae8833072124ee76a8e9904a63b8a499c5d920f524c632183c52251097e12f93a2923f0d7417186f1064e0dac999489fa0ca3e7483d41ddaa660e940ee83cc91370a64b644833a6260c023dfcd31071d1ef639a8d2c8f5f))) (q (ReplayFast.packedGroup 6 0x5892460c11118422d0c52f925517350d76088835d197a2a5c5be8c17113f481c97848979d1a031a2f2c639016a025c7de846d089e4bf202bc117068a015c3084599a26e36c4315457d8c7657ba27bc0c50419015e08b822d00ad07de1b185e480af015c0ef9665022d015e02b89cb06ca045c1a1834501f608a4112821b03ee0c140aa836f06ca13dc91882e70d921afc3658365234e4f84a4785ed29fa15f42a1971b2d3915f680b88f689ef0d948d38a2a83ef1b4c17c811b0226488401183a7074a530c53289a50b9a150c7e9811106de3a1c552948d1541015e08b8be106ca272c0fb91a701f615f4088811706860d143698229044a086c182836f02aa1b2c36286bf2db613dc24f8a5d0a4a015ca3f859924c249922ccc5bf11823b7c78a8ef91e0a17541d58aa52c5513de1b2830502aa0dbc8d385990baa015ca3f88970756150c73741f78226046c08b82f901f615f41a289cb06ca0d0c369821b139e103c1b781f719ca418c44f854324ca1bbc63484f708ca45fc2f694fd1fe9227e67282f905fa1b4c46085d91f3e142c44f49cf85f21b4c1b7815519ca16642ec9065139e150c1f584970b01273e4e78f9e8afb15f408b822506ca0c148d3805713c115f659f811705f203ec1a281550e120d944e583430da60dbc2be854311821764860457d86de2d542be88c096ab1c242d186ef0a161b3259fc11705f2272c07d834506861b4c0aa8b3f0a8633fc2ea8cf52ce92cfe1b785990e12168c37786cd139f13dc4e7435d86ba32f22bec57d14f12cce505864d141929765058a0d1402498c1de8a009397045c11689ca94570d94ae489e0941304e475e49cb822e0d1407d83430452089410d93970a8e004439b836f02aa3f7477c8f151dbe39940488ea708ca119c2e74965a26e277449ec0291395045e1b2811687cb16ac1f24931a97a0b3a492cff307e1230649888c1124924c67a38e5f08023d2a494c18d1f7d247e183802a83ef044405e80bf03ed23de7e98a549183101c1fc8e608f7b168ca4191630c611a4e5e88233152d19ee98b846e87cb33841eb808712cd06b63068542822f03ec08b86d312ca06b2180c3e50a56247a0d6c1ad2dfe008446041ad835a045c6a78301004e135c746813486035b7c08b81ad1a9e009c09841ad8cf606b433a80fb02220dbc52e41ad822e1c240d6863925e906b6349867b022e06b418086f50e121b4c6b691ed16a906b608b81ad060346b4b7f41ad822e1a24349906103ca0c0408980230e12079c0d646938cf61b2431996ff003a1a4c3de48d5a1b21e3a3dec67b0d9218ccb7f801d022e1ef490989e08f7b19ec36486332dfe24c43de485da97608ba3dec1170cf61b2431996ff0d121842349c1df13c11a261e18639089a235233dc67b127a1a4c49490610be6217233dc6930d121ef20fbc67b03ed1ef617381310d271ef4180811320c207940ea85f3022e353c07d85ff044e23dc011869291ef0dbc67281ac8f7b045c37786cb0f7a53dc84585612dfe0eac97088f68f7b5b7c59987bd01f6045c6a785f30bfe055417386c9004600741f38a091456085c939811106de52d40bb8b3f2772118c1b7943719392cfe1d2845b0b311ef636586ef022e175459987bd2e36158497047bdadbe007401186ef05ce1b1436586d3296a04b40bb80c129fa0284ac087bc96670b94b7f88c1802e1a4e04194e08b4b03149874117822e2d5a0fbc08706de257446089031e0e258a08bc1f7022e03ec30585f90c0a49cc08885a5076e0e941d38ca51956485c4188f6f191215442ac94048b4b07dc31f80fb022e183493981110c0a182c0aa836f0da632941de8dfb0d325274644449d8b1617244a885b283ef045c93981f701f60dbc79483b5abda4b3c24e41f78be603ec08b927302220dbc2fe85ff02aa07dc1d183e7270e14f465283bd1e9507de07d811724e604442fe85ff0e6e0dbc36983b5074a0e9c3ba8f7f1d0e07dc9c3853d154a32ba0fbc5ff0bfa00740138023141207dc109946c876b17f42d2801d004600a434983b522923222349c5fd167d1a36a9e9250822f03ec1b781170d1a1dd480f96ff07462d54599863f1fba1a4c2344b3381f604441d6867507ce17f45994b57a03e5bfa599cb3319112cd60f382228d1b02241d596fe822f03ec1b78775022e18fc3468fdc822f2cd408b8b570bfa19d25abc60716aa5ccc5ab860f07992d5e014802707520f0c58481df02864a34b274b558c7253e48488b41adfe2aa62d483079d0e0c1a08bc0fb06de2cd43ba86d30e6e29e47ee867529fa2aa42338b41022e05ea5a0cb35203e5bfc0bb8027074e0f0c7fa81f716652aa6554893d022e1b2c36491a7076a5bfa554d01f2dfe16949dc854115512cd659a860b01125bfc07d844d02222cfe2258c88966b0224b7f844d0896009c33a94fd167e17f407d836f0e6e2cd47ee4b3f9fea117c8bf4b358d8a3394113906096671544596c55709365b9a310c0b7017219f21ebc67519c2189431080bd07ad272e2d489ca964f0a341674b23844e33fa58fcc3f0a46329248fc4b5123d2c5e08893c125e22e0a584c6391b7a25e43154aff918208cc4814aef844618dca57963690bb21740984aaf896a18e42384aa993b63c9a383c72d0e0d2a967a88f050c2e3d5253cc7091b2d29769e08f2894ab3d4c73283ff1e9d) (q (ReplayFast.packedGroup 6 0x1bcc51383270b5204a424293f28afb19b4316430799c2247a180d501018d071605d812e8233015c171811701f61b4c08c86f104120714193818b0e12168c366832d05d6142c2f6867306e5046602b80fb022e0c1c266857d060a0b8c369906103aa04642cc863d0a46581cb7f83011869166636980fb00ae0b8c1838305099a045c2be906103aa070408c8599267e32522ccc0fb00ae0c1c26682e3022e41840e0857d0dee54e444c89f32dfe0c0430841199fd64c7c84d908b0ab227dc08c897310ae27ca182c117060915f637b944b286a5c3c1eb89de8a03015c171811720c113361968056871710dc117430780ae0b8c08b80fb065a0d9483083070de208240e2832703164ccc384848512dd0c1e02b82e3022e41840e08307060a133473e8ff8860f015c89e82e3022e41840ea811b07160c1c7ea886b10d221147b7850119664ad465a4501a4a2252465c914903d90c1e02b82e3022e41840ea913d0236044c19685010d7a1aeca7b83068a030b8c36996850176461c097438b81f60704280838b0df23dcc435887509861fbc4a98cbf15324ddc60c450183aa070436a86f910d6130c2d985890c660c1e18394d2899b13341c5c6a50715133637c8f7310d6130c4a98c9289435b748a743638936496a1a1c49f1f650c3624f8310860b0d9480f8b4083ef38440c98f6482ab1b5c36d8b6e822f0cac02bc0570c0a045c0aa80fb06de015c31f8773222d055607d8117068a05540888057195e2f245ba86e105b607dc5488501046237947b241f785b61b846f2925483bf149c4d7415582aa015c16181df014207da172c44f23c60eca0aac117068a015c1a181550c1a4e5a0aac0570c1a05520c9c23102b644120aac0570bf218d4384896506ca03ec08b834502aa0dbc02b83430da6151c116869914a9015e08b834501f6015c0f3819302220b946628c2317122f742f993c125e2220444487dd0fde49541b2965115450b9602b860901f6015c0f38117068a064c17283432cca044418683050dba49446b88881110a22243ee87530fde0dec14f82a7054629bc5508a4d12fa28e42c9935922d638440c884a1099a1d12186c11118422d0c460864d0dc2487a182c111162e481c54e42e58be6015a0c9c05703ce03ec08b8345068617cc59a822906de0b941828cc3141a25846118b8912be2f7436e82db06ca064c55194dd0afa117411890ff06a619243f1888922cd064e186819103260d8c1188e9708ba38e21b1c2db06a61f6c3ef87e3053a1f5c4448ac50e4a5c547e7430d86fa501c3f486490fba48f4a924305822e015c59a83431ee2192487f845d06ca280a172c0fb022e0d1417280570c1217cc59a81e7045a086c114830506de167431b85992c9e0c345268a9d14720b6c36e835d9f864942186c2a3279a0dec7738e491e261fb406b83ff0ea64a849d643058b3a18dc60e8b431736494416d88830fae466c5fc8c0505cf47ac227925a85cb0b9408b80570be61b540f386fb10ea1fbc4348f6f10d61f7411493772c9e0b9c2f48f7085cf49445238f6514650b9608b805703ce2cd411486d3061a0d9418286cb0d7e0b94173964f0b3a1c241e58aee861b03ec08b80570be61b540f386fb10d23dbc43587dd04362cd42ce82f900a6044c18681bf046249445ca8f6516790c36af883c50055015e07d8117068a269418681112782015c6628cc317122f742c986dd22ce22043ee916b1c2213244038c9c80af269407d830d0222045c1a293c106de19d402b835d03be3b8412683f505de0d8c114821b045a3c5c77d8e67054e00cc2f3806486c70d1407d82ef1842307460b86dd255e08a41168f172b3e399a1aec11127820d741b189cf0efa2a7466082331706330437092ae91c7580c343477d97ae29341ebc65324a23ebc9d64363983a305c5a18a5f1736194c928953905b6220444287dd0ea64da41a9430d934a015c07d8117068a0f5c0ef830d11ce18ec1b187090efa1cdc47188e51939238e36e92511102221444484c30fba1d4c3f7897f11f64c844718b7c92ff130c60b858b13c2485a47dc4c311c62f42473ccab192e239622784b5062d238e11b83b7242d0c364d286d507ae077c08b830d11c6194cb2988d291c703ec4d283d703be1b5437d887d1ee221d42ac86490fde238cb218bfe861b0d0c07d830d12fe1bec43588750fba1fbc31d836303be09341a18f710cca199c47d932106f60df447288e71346064c0c8842891f73dc4333887d049a0d0c4db8b2f11fa23ec293851092ff3dc4324887d0ab2590c601430d940a2f545c0830d18350f5e08b8345134a015c07d897f07ae1b744e78cbd17122f7464e858b05b632c48928c7f2336132c6c149cf8dba49443298881110a1d4c2618687139e162c90b89e105462934b578a3893c32d0cb578b9a939f2a5c9d68c1687af30746618b83153a2f5c15187db241232ac64b82310ab212d4a298fb32c860c6c74283c907ad25fe08b8345134a015c07d8343139e1b544bf86d50df60d94369887d0ab2297453c8737235a12d464a933f23b207041db8aaf013a278418285810a56555a52ec8750fde21a47b7925117fe29741bd82a3146529761bd82a312ee2904186c527061925fe37d88690fa62ee44bf8b62945702dc31093c2939f21f47b889cb8ab21924b2149a58bfe015a47bc0a10786) (ReplayFast.packedGroup 6 0x5d49e380252b222c240cf89c483bf27840ef86bf133927860ad86390dfe21ac3ee89e1089211a46de862b076e08c4b6e89e326ca43348ec8a4693c7476458349e18c72031cb1189cf889e271657c844f135f4d9453e49a58c72116c6de8b090c56090424796dd0cf925fe937918301ee538c4a78ff480cf0d84033496581ea4f1a048c19f06c2268434083790dee16bc30682cb27da17e426685471bde374c112821b045a35ec6ce8cf30066024413e80d51a3a0abc04e87c10ed2548c31c8aa913ba0f342ccc5991c49067e3f6819e92bf02848c181890c8e4694af9854d04e6212414881c48fdb028432383612e16539495d419f833e257c1b0837912ca25fc37f886b0f921f7488d891f0fda29224bfc9650b5e1b540e6959b10ce12d44b9d293255925964b286ff10d6446c3ee87c90e6a18e47dd897f12de25ca4bfc7350c723df41b090f9123e29024b2c6d50df221c43a9929312c925ce6a18229109125be0c7837705220a648a749658e6a18e47be8fbb12be0d849568f9921f2127c2578b0122aa1a1414d86491092453c3158e6d21a9257e9a784bb0c7e4694165927b1092401404b868a92930d841a38396923f41a43a8951c8b9f3c9c11685ce922f34e493a817491f707349b28a8c8423074c10844bf8e660d7c25f48e79ff2272c91a48e5a5e2272c7e7426b90ea1fbc4348f6f15562d245674167a33e12ec3988639089e12fc7d9846d009e026413582670d46441471981670cd923065168b4914a522663248310912f17fc9c644bf8c8e113c9be86b50d6615442ab8e8b031219bc33684bf2201217625d92a70cde4b5c507934e90af12ec31f844f1f6618349fb483385aa245a3f6cffb10d6130c8c8858d10e21d4c4228a4b142219349db9599038e4f9434247d9813e0f244a747bf877a2b823bed37d0eef1ad43b9c6b30d873a2c87c864928e51afe7fd886b0fba3dc47b286490462453a34ec5a3292d1a4611892e8892b57c44e24371892a0dc2339c01f1b75198606d86908c670e7498843418e2a0d02229d1b908a5169e1fa96288b330fec70a458fa34a57d444b45318c923dc227ec5b712a62c1c7fd886b09ce3a02266c6f7271e4d9495f44b18b1e50fc9b28660890b0d84ace4395a95e56e2123c0d11f05082e2659512836b1bc40da8249048e1ddcb6d80c50416142ca58432386620c8c1174169857e05a21a2c427085615fa152c2a5246e0b54597432fa2ea4084a5d838c865710ac29e43158346564c8fb42fb8e6a5672171c7092d0d090e26d8242842308fc74741e5a2923eaa0d4d0e92c4d046e6aa8d37035104662d190a8822f5b548c840158742005494d40fb8966161a02bc05716be1b8c5c140578dca1b9c63d401f823617f408d801f0dde03ec369805706560b8c104832702561b0c08b84d10b4e121408d82e30da603ec377832b04120c9c09586c327ce534a08bc11b00ae0b8c369801f01f61bbc1958209064e04ac36193e7023224dcb7f401f80ae0cb408d80570de20b8c08b8209294e007c6ed411b82360d1407d81e51a9e0d9480f96ff003a00a4375860b0c0e1b4c02b82e3065e0844a13860f0e2a1c3410984cd18da419419392dd1bfe3e4a108c6d30236181c1a281e50dd603ec6a78365203e5bfc02b82e3227a0cbc29882fb003a0cb4108860b09a6084c193812b0a0613fc6ff87bf06e647bc0628551098e197c61942fb8c160bec82541e582360d141b2805705c61bb4196913d065e044c31941d5879a53e20e2d3fd08d9046e07d86d306ca071402b832b05c60cb489e95752b1e1bcc08d811303aa079431f8315203e534c30685470422278c636914b23de419426692dd08de12c40958394862b18fc1b2958f05c60cac07d911709761cc427e41e586ca015cac781c12aea04640f28cb1194a54e465541e581f604640f2836500ae563c0e08dad2aea075417181c50da6166434e41e580ae0cac0f281c586ca046407d80571b5a0cac196913d2aea563c08d8113038207540e283150c7e19cc80f96ff1912452422585570aa2518c0b594bf08d919ce31f913d02260d94ac7832d05c60cac88b82130d72529a18ad3c1062a2f745518cbd198a50ac5314315862a297c60b8c1d173630844a982332266410a18ad3c1062a19cca9c8cc128564aba339d3c1062a19ccac3953904663302339ca4d0ce647049d6431597a232dc54b831519751a766028c9d192e2f045438c9b062b0a8c18a4693929e11b425c922083cb0794ad2467397ae254c5e845e7879616f2108c2110bce01da319c213294d12761ea849c8bd7080c103826c8bd33d8c42e45018d2632ea0f3c52b0b01046608c8dad00ad046608c81e70a010c1601985ea823304642fc83048bcf37fc1934305822e046402b83050bce1bcc31f82e301f61cc425d9061222e13f6b5f87d909f9179e02b83050de6046431f82e3022e1bdc369832d227a0d940899061203e506c30685e71fba1a7426645e7844e20ca266d1ef208d0c1608c86f7060a14548ef860d270d0c1608c86f7099a179c2a191df060a015c1718117227a0d94830811b203e0754171906103821b5437c88691ede21ac42285e9193e32048a481ed194117a636a86f910d6130c8c88953194d179e30681188b333fac98f908a83cb084c0f241c5838a0c1a0f2c1e503aa1c2417180fb0da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc2d78867069e18e404e80432d1a0f3432f8d450d110d8e2d78610854b5b0c23842438bfe16bc51681110c72007c121844f02aa12d47d983c9054a02c42368097076e1bdc1a786ff10d6130c2d8858906365a347b186be854b07cc0d78dcc848717fc516801f0dee02c41a78243145a5a82121c1550a5612d451681110c721c2437b82a50dea0d8c38b871b0b0a0cbc22485750182265c121958086c71bdc0aa852b0dea0a9451681110162007c31c87090b5e0d8c389838b13f205ec1e4954c87171bd400f834f0c721c2404e968d099a453c51a8297071607cc26d8672899b4f2400f834f12fe10dc2f4436382aa12d48658584854b16240aa852b13e228b4088801f016212d431c86ff10d6130c2d883b708d2188c15283630e2e55c42c242a589d20a921b1ca2d06de1bdc1a791c713c502c60aa8a2d022216bc1b180b1089e46b45548205095e12f426685a32cea077c2b296dc899b16bc3bf4205889e18e4b4540b1945a04440aa84cd0dfe21c43a9801f0c7210e427e80b1093e1a14324967508b6081437785690e2e160c28694fa8ad340340bb420582aa02c42578a2d0222007c2d7836310ce133421c86ff10e21d4c24f86850c9259d422d84fd040a1c5c2c1818d0ae9081637f886b098605ec08383bd0eaa1aa42d840b189fa007c2d7836310ce28b40888155099a10e436a85a30c72161c2c087172b4226941028569016249cc8a783cd1fda45442e740b18c72472432496dd11a6025c03780b0840b055427e85870e2e26942668a2d022218e42c095a106c6007c21c86ff10e21d4c2d194010aea24c40c48175021e2aa41f58a2d022218e40aa91c90b7e16bc4338aa9060e0f341028e6f1646186c36d44fd945a04440aa84cd0b5e0d8c433801f08721bfc43887531002168c31c852f09fa127c25e868512621924b3a914f08b61df402f83bd08211df614785af02a2007ca79822f022a06bc0f944fd82aa14bc2d7836310ce28b408884cd0dfe21c43a985a30b7e18e43be87170b0a2aa4a0095a112620fac2ba818909fa53fc1e644fd945a044431c84fd08d11df651681110b4616fc3be89a5145a16bc0888aa907991df60aa852f0b5e219c51681110c7211a42388cf52d1a13f627e822d044e087436dca2d0daa044430986890c92478434288d30db63b64775962b1df91b6e1b783f71e451a26516836f286d13f60a8865e899b16bc37b861106c705545168111096a4ffc8478717235a26941b18639089e158c2b2846d012e031cb1186c719c2059488443638bfe0d8a152c2a5160110e6542936516010d8e0aa93ff0dfe21ac2618717145a044425a908f00ea14e434483630ad204847fa8177145a044431c8155096a423c9ff8717134a46b429c868900ea1bfc43584c306c6048401585670ad221a47b78559012e031c12089670c921ca21b1c639208a10e41db85b10b120cbc224845d28ba15d2197c3630c55055600f8154860711340154155860628b419780a10dee04440aa844f129e0c5c27e84270ef9055636d832f02aa133236dc303145a0cbc08886f70db61df61a787090a8e37bc39b8f7e8db717fc51686f7065e0c0c1a786db0382295236dc3f50142093447d8b111dba3a8c72d803920ed0cbe4ce8303065e298a181ca5d060613f61b38a2d0dee04440aa84cd0e6e1df20aac6f702a9133637d8b612cb22be2181ca5d099a01d42ff8a2d0daa26747fd886b0f922994088844f230a05948d1915f099a13f417381c1060633820aac6db112e0552532caed157a4cb45384a5d826e28b408887090dee1cdc532824d01423dfc552964b1a1e213452e8cde954b37bc68e822d109a33ca532c99d14c728b44738110860704541814a5d82a6447252ad33f26722c1a0f5c63929f2424422681ea945b007c0334453a8a6114a513c0a10e6a41746e84a0f814218e495d836129c90c3632688d10f5e0c344404a0586c205ec8c1810f296527de94591eb057527ce814839085cf18e417349e390d21f4c43589e315622bc45628ac293c71f743e4911b123e291a3fdc0f729c5186e11685ff19fe219a033c0670142460c30d87fb057e09ca30dc0670142191c30d49af803614a247dc42b0862487230dc361057e4aec1c6834729c9067e31f87331f75019e033819f135e23ec9c9861b16151ae635c92c2935f1ccc1b082cb27da43dc48b8392934b04549f04693889e18e404b869329d525fe95294e48d7f08bc938846f08d210d4021461ba6ca2a3a197c6f72c3e4d94048c5271311019e8d2819f012218e4033861b1ffa0cbc36386b30d76168c8108dd5139e18ba197c96f0c361afc0efc639089e3a2c4e296dd24b5019e03381df016a025c164968312fd077e0338713234a024431c8709033e0d840ef89a50d8e1aec2d585a3135e0d1c1c6832f1f1618bc6a0817527a6043c18349af833e2674363844f2212518c0b2897f013a33824d2c1df00ce1c4c048819f06c216bc4d28347071a1afc31c8709089e3a2c18d8b0909363e2c0dd83cf0bfe557c82349a58d7e113c745831b16124a740128189278d077e0cf81df068e0e344d282b9234a067c4d786be93c34d9457649afa1f20ecc4e2957683bf067c4d281df138a1afe4d78ac10d7e2d824e2c44f02c615524d2c6c721f226764d78af883bf019c4bf91a5033e02441b089a503be) (ReplayFast.packedGroup 6 0x4e1c2f986051912180c2ce86a88a8308742a0456386c2341a2a0c06d0c1201b4303833106f2150c7e98e5b0a82085c1098f0f1dba0354b2786d5051e3c04a43827b2b3e55bc5a290988a83181c7e985430412081c10183310c0a180c2ce863704da14fe15f96f080db0cc4036853f0c1e0c2c1b585410706158c51a4541962e01b20caceb912824b9c8c6406d832a01b410cc0f52acd01b60ca822b066214fc307854113b63ae46f78195165e0bac1c6860f13b60cc42a0836b0bda01cc1b480c700da0de41138d0d084a356c10c8e3d2bbd2cbe10e81958a7e183c1fa8331032a2cb61b08b27a96e25920cac9db0a82396c1bc8eb900623b44a4a8b270329279ea5b8ec519f63b4247dd5bb12f90bae35e82ea8bdb279c0858af8870b0e142f6475f89361d7a29fc33111f614fa58bc3312cf5280e012801903e5120e77684831de914fe29f8545270e2c5c1b58a02964f05fca5b8ec494070d845014b2386c20cc487b4b1786623c9a588ceb71d660fdc75a453f866223ec29f4aff88a215424aecaff12b926762ac899c872b2cb41ca4a03a96e280a577c36728e12bb622b94c08a531914111852893f30d7caa0838d206a0da44fc45a18c8a16840ed85bc9587132434d8c628df31b6428e86f910d2208c1ea84f4875b44fcab183ef075a154255ec7352cf6254417fc2b905fe0aea47dc98f11f6150a558d5190e492abe38486371ef523eeb4f88fa954b3f5443588450fba2a92555c64914c60ed226bc44b09ad2a9695e864d0ab21872532caa9005654441e5822294c716747454a5d97f60a8c53e4a5588a24f0a51ad00d140759fc0ba4623878a0f2ca3b44d789ae5274a5f85508c331bc43114491a4c6124430c4099813203aa4fcc099018d186e30d93ac85cb18e417249f5a59e27d24f8c4f91eed1a3634692fe93c71f343e387b90e9a0974b55951c828b09cc050964f212206bc0bc81e10289277631c8a350bd6458c11749cf8c1e14fe29f8fd6934b1c5438e8396933b50ac39346bf85d21afa4bfd6dd27d523ee39a8d4f0bfa59ec6a18951042e08ac3fb88fb0d9e28847e08f768ac71cd42b141178392045a498c361003e3fc404b816502f65394ab3822e8ac759ec4c789510572158c15d491b8c7224c448d86a887930f2404e894e92cf2aa41b0809d0716253a4a8c36106d60e420d9c70905d2080c0d99175292124c631c82e7123744240b283e4893b072424e48fb8dda1b3c175c6c70d960baa469c4cb0e7f1cfc90b48c18dc6474c4a8933a912f19349e587249073113484847ff81420c5c2c0854d02ed1cfe39f88388eff2aa4102477d86c2269239fc81f09d51bf667a8f5d08dd1bd63ff92168ddf0e941c546db8c422c9a316c71d0c591afe0e995268d5343e4745831b22124d540c4929c8d3b4a6c9148d548d3718e487c844f065d158eafa856309a24ab425985428d1311249e1462381ea529a30dc6492d2517a634d846c8b9f1c2434e41e58e1607922b4c23f08a512e625c83cc8acb1c24b40409f813e0f24b1241138226050a21cc22b044e593a0eac01700460752155c369018d09ae32381d32a6643aca3e4211804a0ba410194a6816308441b380b1145a044438482c32c9e0dbc1358699044a3772135c211016228b408882c32c9e07042d7921d062e0edc224844d0c1a4164112822710ce1b5439f8e88842328b408880b104223fec43584c304d6113c384868f1d161b1c2c486b30aae1a640b790ed129d09ae00f80b1042212ec4ce4211803e1594058860d087216bc516811104221bdc058801f0aca0d3c3068aa9040a17e431c89dd10ce0dbc36a87310d02184c37c886b04d61f7488d8a411dae38647928f23038e0aac1ff8f09045639422b2c2110162477c28a8a2d003e044439886d50df221d43f788691ede21ac88986390b5e2aa4102826b2236230227ecce11d15136e02483cc87170f3491093e086c71f243ee891e84230d8c5168111003e18e42d78aa907160f3404e8210871728b40888fb313390d8e30680b08423273c2364155813a4aca058c363016205542d782110716133600f921d096302841b3911d0ff605da108c155145a04448d6836306ce02c42d789a5223a043c6708211071712d448d436386c6007c0588155087212d4058801f06c60e2c21cd44526ca4b221c5c155016214542c085ff0ab21b5437d88691ede1bdc8ab436382aa02c428a83630e2e4a4c2c1436382aa28b400f80b10b5e0d8c25a8111235a12f437b861119fa1b5425886fb224a21ac1c587dd2cea453c22d823102ee056c1ab8a4126ca522a1c5c1252db90d8e0aa80b10a2a4a4c2c042a5847e5a3a058c0b102aa28b408891ad054a02841b38a02854b0a9405880a106ce09340aa8a2d022218e438485af026e269488e817701ee3384108849f096a12bc25e8867154a3e2437f81df10e23fd4400817d2cce3a8c7688f97109a00ec208421186ce18e490e821102850a9605880a106ce4474a84817684875b7400740b1945a1bdc00f80b1069e5a84516801f04861bdc088815501620d8c2a191250872168c1528a2d0dee04440aa80b104860d8c2a1801f0daa1bf44388753224a10e43778639093e1a14324850329f50a9651681111552055437b8543224a18e42d7838b08e20a9485083cd0e2e05cc00c8d4d0b090e2e51681111552)) (q (ReplayFast.packedGroup 6 0x39ac2338177140a02148de858f213a14f42fe83b486d70dfc1b58497068e0b2c15c80a507ea06cc4c08f2486ff0d1c728436b85720b241a38d43031a15c2174cf411cba0ffc79c41b3891a06cc6a1955e814b0ae4052879f091a063485f41b3831e06cc1bf40a5814a0ba41a3822b1c8102961748347014a08ac72a81d7a34a075a180ce3d0d15029618082e9068e0ae4165836b014a13161158e5d0b8e085c72240a5860204dc1bc957b0ff21e4c052436b9f1616fcabd87f521b20daa1c1d00501061a2a1b5c47d07422194309844283af125c0eb430185d209041a38e5685d30d1c09b837905d242543b08793014a04dc1a3818d05d242543ae843f207a0c041b5849b0576020c74a436b868e3b4a180c137068e063417490950eba10fc81e83011d9a3a5424b808305750c061a392a1042e3b22174c0d301ae3b3a120c0890926075e0c682ba80cf2e240338b7a8367021405f90be833b29c44f09328825314fc30495f1003e1c240ce819509aa299419895f1003e1c240ce81950c0a17cc37986070b3a1b440f3801b05d253bc10181b3048213e49cb8ef30bda04a44ee419d8c0e18dc2ce95f103ce0cc41bc81270c0a17cc2f5836b0246075c17494ef04820c0431b82e929de09042ce89bf026e06741c186491ee232221c1c6370d110676120819d14a90c0615d8300833b09048f0867d05d60cbc23993870a7a3cdc79f8ed11e7a3d0c06d83a1030210f446a819c86d718142f986370b3a09b41b494bd2a6d04a609582c9076604a47fa8361003e04740ba41e78662007c384830b06d20dac26291a5032a353c58b82cb05920aec2b385490706184425981e687070c2c3848b17070628d22a4c6f30b4608244bf44c586160da4198970b098a02242a482cb0aea18e49e14575817e0224043906a8a9302fc0448087134a57fc9e144c5ae160c2c1b583690e6a0cc42a4863d134a4f0c26285870b0a14bc24d8575200a01bc3de8605127a215a3ded0030cfa458c2eb44c5a786123c063806f098a18843de85d68c7b0c2c1b582bb0a925c2c1b487350c7218f49e1454986160dac39a836927fa161c2c2852f0926152231ec48909361612048c0910c7a4d94b0f49138e5a4b020f7c91313ae31647b8864916ce3154a92801f03dd2d9e2f98c509227275c62c801f12252d461198ae9a5d641a24ebcc430c0e312c5d489d716a22ba408c82db0dc2466c26587d518761f7442f81f72d2d2ba6367872d0a5a30ec536c70b2116158481f943d0afd275e00f8ae90676275c08582d505e61f1c3a6872d0d9e30ec3858f7f14da0b54a8e835302b608c4119910518a9244e36a86fb10d6312c574936514da244c0e08b5f9ce2489a489c6f72d1e07be118960a823304640f745638da2158a08ccb5f122630a43038c2f186204648f88c2a96bf244c3028c289227046461593af173a2d744898c2e96bb0b542c5925111022986261885f09be16c2489c9111226046461593af173a29845ad860b18612d6e83792e926ca3dc443e935701b206041418653264929865ce82d502324ebc6158bdf16b630c437d945726ca21ac0e08a610fba47c46178e3f10b52d6e5ce82d5023230ac397860b185e194c90681c9069229844ac819b2d352d660e496a520992b7688d9688823317f408c41ef803e2b7208cc1190c923dc461841198bfa30c400f8add023229842f99365185104660f7863b0be617f461881ef10ce1bc4104811883df17f461881ef16b217cc6144b59a50a30b20f7c5fd186230b400f8add0be630a40e48a610daa3fec435887126a621143a983b70c8e17e4617864d0d0a56b485e942083b707bc0ed802a836306c49444b5780ba020423e905496ab09f492b4b4981ea35b47ac4b41ab4a538a2a0c54102f52cfe2818130967b11b4234809d07992cd651681108a0f141c7d04a27835e007c0f948eb857a187651387ec857b23ac30e8b890c7e1ccc7be8b6b16ea57d474684bb269e0af486996f7200a1a8a30ec61d0e47015c5b5461d8e4628e202bcb75089e18745c4866b170618e438491250e62059c9368b5f00ae3f7451c83b7156e2cc4265860516fa2cbc2c5951310611bd637a92d293cf1aac71f91188c3b2cc400f8ab713ce156430e8b7493cf279c00f8ab705aa5184394823111021f74a8e815b220a1c8c5a38a388e472e1c5ba864d049a2dac00f8ab70e4618724edc1c913b5226625d87310c7e22643514b2f83924052391ca390e46220459887dd07012cb61b08a358e6a43ca391c5590ac2502c391461d9662279c30e8881146a1c945c391252815187616a945311d61f74422951d06a6056c11885530aaa441435a86bd0d8e1b2c21d8b87284218745be8a39239e5a3c0ed81a8946b2cc43928729281615648f349e78c9219343298b8729a22e0a4edc01f156d26061ff8f22819f033cab0486188ea21824b5c3f722a504f609e900a928300d4031950b01a63b2a13ac23d04e921ee4b5898126ca2702383c3f107de02e4b3546038dda1c1a2f6c309008608ac1138ea31e1e21ec76e454580861506a2a956685d7123c33e419580da1824198806d0c0e180c198854100da181c1bc8545270e0654021822b044e356a0cac06d05d6181c9c383310a8a396c1bc8b2d13ce0652175c3310a8201b436882eb0c0e17b4301c543131d17b630383310a8a) (q (ReplayFast.packedGroup 6 0x4524a3a802a861b0514186814510fa2a42186c4ad003e286c1868a8f09ae2a34521872115221814b488a888a930b5436e865b0b26459c44087dd10be5474264880689af18fc53e8a430c0a113c544866b15161b742c584d70c923a2cb21862f0d8e1564118910902b6513a26bc6dd14860b548b3832b91021f2442f84e120d10c3653e801f14360c34545832b151a113cb3a8649095b3dc4548432b803e286c1868a8b0c9a0cacb678a908657007c50d8a7d1486220444187dd108a547470c815b04620cac26884ad08a31b7c36a8a7a86570cac22844ad9486007c50d82d5099220fc2c684518be62a22186ca7d14860b5436e925111021f74a8e8e1902b608c48828a8d0b2650ec40342c186c622020a2c1450a9217f43058a8b151e007c50d8a430dba494444087dd06c6547470c871d02b608c4303910515120c34546423b8e0a3c720b2c16509b244220a2c5490c16468c2fe82c106ce1c2c36781030c8e028422881452af20c5c223823b0562593c0e9947d028216b40b2857302f21bac07c423b86ce08ea0a2d1a306ce051411dc16320fd051625692f7056209ccb27823b028a2bb41e1816528f90516b2781e12292040c1b3870b0d9e42440a2844b263e51f40b280f90dd61112228c0a10c8e468c16083670d9e11442b495d9297e514c2d4867b09ae51f448c45a98142191c08183670e16115c2a886bd0d96456c4d78f8e8ad3040c1b3921d0dde0c5a228c10323460b0438586cf251613448f586eb056209ccb2791752cba078405b84c7243a4a3c0a142c18c0e17f42d482c1013607840e98452813718ec1b382771b4e026c2b442c1a3460b0422886c7089e590c0ef848f062d11462a8949b08a20ac22d4c63b06ce0284227894f065e1b1c48d87d90b520e2a2d0c367181a2f1c1c68b0a8a9f1934b278273038208c482192af1ed2211a2a4ca7d17f62edc2ba83ca8a53163495786a71f990f2e00f8af8878f29f431f959c865729f488285572bce2a3204ec09d079611ba0fbc6e10e4a22043ee81f6850f145c908401580ba020400a41e388921e9c87f41c58e1217cc3028675038a1dd20edc80504ed07160b4903882071b44050810320ba3dfa081c54903c61c3488e836720fe03dc3de808501421b440e281db078a4d7484891ed25ca040a0e2c36720fe4034b27828706ce41fc042911d01ee078c38687bd0142191412686d102c6092cb2e85a109a2153c1e3822b038a08a400f86070a520cac9c3813728dd078e1b3907f010a1af42a481e32c9e0a1c3e581630f9e111c15847cf862e1e7c2a847cb86ce403483f47bd8f7a16748e795f103b60a9401547bd878a20e23d7d2e51fed14a61b380a109621684294463d99c21a6a2bec25d17ad15d688e810720d21f1c3e4874d0fd25ad470c454983c65a3a12ec63d04ba30741778575053615f4826945b0f9a1f1c11888371ede09cc2a48a9d0e3a08cc1518cc11986446430285b3196d15f62ba82ef04ba30742be8a9d284a0a8c65b8605198515f63e5857584ba30741bd8e050fd21f7470c951d02b608c40e0968f153a08cc2ba454984ba307458d838d0a920dec1b187e88a93097460e8b1b153a0a8c661854928b61d3ca4c823102b615d66609105192d1526a128605196d0e36050838d0fd21f243ee906925de54721c6c37b053641fcb27815b2749097612e8bd6870f4bdc18b42f591a222143a992af27b6238c3d7425d84ba0bd432286d106be325c17d8caa85eb325c31e854904ba0d7c1c38b830dc20e343f182f50ea238421c6c8890e4a272c39342f58a920e1c5c182db04ba1f443f182f5071a3d922a4ccb7198216342a4843b0aea330c660838717060b6c12e86e111a2220442f8c97195613244af85508aeb18f4660860d196e314c1c38b8323a620ec3e893df27da281a2a4ccb7198209741af854919861ccc1638575108e408c118905b10b515d6417860d23a6314a2a4ccb719561a046608387192e15d4417854923a6132c6298c7b0ac214ac92545759982211c9e094208a9316345c182db27dd097631e8cab0e6a0d8454e895505de15d465b87bd0f9a1f1c3dc874d0f9e152431c94eb02ea3eec045809702b64a5412e82312d8a15f431895e9229d1f3e54e8cc107022f5a3dec575196e0e1c9968b828d131b4455743878d1232ac1c38ad706d20ccc1b0839712a225549fe80a525590e1e31e83870d131cd4655438799561a245eb90690f9e207c3e882d506c2325c385838718f650ac4ef84cb0d5e13ac1db90f3196e16341de8cc12216314a345c33112891a2608380a92b690e36118835f03820afc6d3425f865254d40d7825f29520e3231ec01f163515d61b086d10c860bec64b4549a21e1fb408385750a92079c4754575a21e2c6c1b087350e1243cc65b9425020e2f5c8d987cd106e314c1de85b68a931cd48878b1b096a4ffc8be92ad18f6277c2ac84cb1049097658d884905361cd41b0817b223a022c54e85490e1243cc65b942504ba1edc166904d17ad152654e8cc117ae08cc86e95b289ab29e40e64387a34a0cc455e4383a3925b7214bc675052e3d8c4cb437f803e07321b5c39d20360ba69f1808e8483123475841d78c8259820d9c6d7274e4cba052c22b05920dac1c181d7014a0d1c16582b905920fd40d982e92bd60dac32f899b0f060e1c120836114f2) (ReplayFast.packedGroup 6 0x17fc93f853d1bde3bcc76881550172111c121875f056a15540da82270442528ca6441558ae60aec7a18f0f030209f406c819720560802048c199022e468c94591eb13ee0554389809082ab0cc41b08ae705560e3a048c145033217fc08b91a313ee47ac268928b04120cc400f82690de2015c04a824d0dee1c2c09380910a8e24c477980c7098e17b41b4822f1b2605543394199828a17cc08b8145033253443248057145a067a0ccc057145a0664134819f851e2db20ccc05703321ccc51681450be6067a134c5f30289067e651864d1941066602b8a2d028a045c04a86f70e160d848798bc316da0a3c32494d11942193492a8ca30e9a17dc4348b1f1fa9051608b870b012a09348d181450e6609a40cf863f1efa0664554844f0d263a2ca31866c8333045c0a2873306c218fcace80570e1606641348095049a1bdc9f6860d0122151c37f8def10d60cc43ee8a2d17862db492a8ca0828b045c8d1809500ae0b940a2801f05260bb4560936517850bb602b809505da2c1c9b28c9e85db025436b86fb10d621148ce809519424d040e642b58aa21b1c198801f0e16154484d86bd0d960654858877d29da4522149c2e5056a0cc400f81172346025412680570dee1c2c31c816505263384173869b0bd60c1c0ca86110d6a51ac03a8e6b06450b9602b811715563dc2171c01f15590b161198256856b015c5168b6d234a0a3c0a2c117012a09340a2428f822e02545e180572d9e07dc4408ca10fba49520a2c649076a059414984fc80af015c26b801f022e0d84385890d0c865a9cb4f814500ae02540e68b0b0c9a08cc582930b077a183c57041458ee6015e08b870b06c205143688057051e2f2202bc1170e16051413482b519620b1465785a10252015a162c095057b08cc16a8256856b045c38586d106c20a3e3978d06828b05146528bc305aa045c04a8bc32d3e3284119870b2d4e328c12bc64d06a63f343f186a5111223420a2c361022e1c2c0a2890d012a2f2412b96d1195d095e12b8117012a09340a28aa90d260a3a149c3c912cd0a3e08b83610e1624340b28293010e0a3c7458cfd07923382149c1650636441436386c90d661aec67e808507920b8a147c649022e0d84385890d02ca113c04a824d17920b54043828f052634ec4bc83b303760ad4a3189c50d7a063c8f281f705790ad604a81c9070615f456186dd0b89095e1b081170e160514486809517921ccc0cf8f7d29ee5b446578e8b0d5219bc34782e483cb095c8d087b6828b02540e481450c722f24a198cae828b5a7c31f8145012a072488d81e50f9a20dc8c885b7077a329c2fd8c4083cb41341788bc70d4e5ba45e24145812a072431f81452a7232b20a2c0950392254c418874d028a0e045e341458e2a0d2457380950392254c261885310761f44418883d05de045c1b0864b1fb2472c343843b0536364c4a49415265a2ca44e783692139045e00f8af9012a045c6448145190617cc9b28c80828b007c57c8117191202549a08c810c0a47c46434117803e2be404a824d2d3e17f4642972b0c16181c1da81171901025600f83c7012a32240a283f30a7e3204050864715f25aa499c4095812a0bb40a283f32346079435a871306620284323836112a20ccc15a82c523d6111c3e78444866740d41c741e5828a0fcc32383612b3a468c04a873303ca031405c80c3088e0e1c18b90911f2616a20f2c14507e6191c05082ed0e160ccc04a81e486670ccc194838915dd07968d1864706c241fc4fc81630589025617681450e160fcc050864706c2113c0b2894f062e468c25f81dd091e0f3c2d5831b24b6025411f805503ca45241ca8127141d0f3e389868a85db0fcc0a283610cf615a422783172346077424782ed0d6a1c4c35990f928c625bcaeb42ed889e0c5c1b091a303ba123c25f80a1129e059438586470b560c6c92d823f079e025402a914b095a0bb41e1804c812b191c25f844f2c460c5c050964f012a460c3cf81de8b571b2435d85ab0c4a452cb4741dd8142253c0b2844f0e16191c74595f90c5e1b1c36486b30d7608f488487cf2296077233dc14507e614fc1e38c89145a32022b4c3c7028a19ec5168caf17920fcc37783c7028a28b42b48b748ddf16343ef87e1105e210c8e6467b828a0fcc29f867b16d915a61b085691c2119ee1e3814507e614fc652801f223a041c91c8b048b43298c32481f687e70fcc00f8a1a860f0c1c0d78e8487e705141e38a911ff621ac3ee87c914860d8448f43c7828a0d84367969f0e5e0fcc53e8a8d078e290c3858a8f1a0e2a242c685fd1516007c50d82d50dba1682335c6e50b1a168653096e887e70514b4f969b02d317f430593190cea05a2186c17904624c0a0a2c145061a0fcc5e48c0f06ce0e3426b43f3828a0c3433d80a10b422fec1f986d51ff621ac261884510e6302c227894f0cd60edc8ec8c0887e719ec5fd870b0c8e007c56893390382593c14d8c0d06ce1cdc1f9936d1efe302c32486b31d1516860a2830d0cf61bbc2d087210ee7007c5604721ad824ce22d0cbb70e1619ec3238367003e168439b83f31efe3e043b98bc48ddf0c34139c3671ff621ac43a87dd0fde41fc139837a8cf7040c6038bc30aea007c58242738536056ca6382728c8b41a43e3874d0b5b0b541b3968f04620d642b4c15b20fd135e00f8b0c895b)))) (q (q (ReplayFast.packedGroup 6 0xe40678ef1037b0324252407380b2204440687690202000c031400b9d9201ec0678ef11dea11e401c80b7037a13b410087f102020164000800b1c8a039477280731dde091c221824d04aa09443098ed521923b8a039c0591c8a01cc67a42018072033c77880c921c506f677a818100f6033c7788479007203247c68039019e016472280731222245428185808073033c77880b91b0a361c1fa80391de6100c1fe8eeb1dda0e8c1f581bd0a163e820fbcef307fa3bb42018eeb07ea38a20dec0cf1de200e477984031dd61024722804907fa3bb41d181f71dd100e601c83f5037a140c0ab41bd807202e477b81bd216e3baa0fbc0b5016e02cca3b8376837b033c778847b0192101472280e501be3b9474c86832826077a01cc3f5019e3bc406489991dda039406f805d08ee0fdc7728e991d923bac03d81df0ece10fc01c8ef704fe41f4080817f1dea067675f814f0e8500e60728ee500ba033c778847701be3a640ef87670fe2067477a803925363bba01cc0e51dca3b2406f8e991dd236146c383a503ee3b8c01c81bc833b039477280df1d32033c7788ec903be1dc43f28477019206042548681033907de313864f2b5217348f9403980721eac03d80cf1de202e413d91470e9204043098ebf1dea153422a41df8f4606f61138ed4833b033c778847700ba06f4777804901be3a6403d80e51dca03241138ed5007209540ce8767011906760648d851b0e200c774827b1dc6189c857864f0ba606720dec0df1d32039477280cf1de211dc02e80c901720e841138ed500721e8c12a876710de1fc413d84431dc6184c8b7419d8be63e3a067c0e301ce3a6472280cf033906d60a5967e819f039c722805901c63a640178ec901d23b9405a80b31b0a361c09b813f027202547798ead2cfe03d4276850309fe3bb42418ef5030206d4190875b0ed240bc0678fff07b23ba47718eeb073227c40de8053005506d60738e451d9204fc77980b5026e04e4756967f0a0603d48e2801f29c5067e09b813909fe56bc756419da0161d7421f80e71c8a038c74c802f033303240474145acfe3ab204bd25d1d5902567648e450272386c75640578b1a028489a849f0921006e04a81170036182c00f8b0a8037006c1848057012e044426b4095822e006c1848057012e044404a819f195902560cc8145022e025404b801b0612015c08892550fbe0b34996819d1945067e3058cae833b182c65241998c0a045c00d830900ae025c08886071961051608b809700360c2402b8111178e2f240a286011785051600d8095012e2edc08b8bc70c7e0c2402b8111179251041b28ac105a64f3c5e24117822e1dcc02b8097022e006c18481111792181c00d82d3012a025c08b8bc5279e2f0a08bc095049a025c00d811705461f6c100972a822f006c16d8095012e0b140ce40978036051408b8145012e015c5e186050be606620a2c097176e32041e5801b0dc2015c5fd8095028a08c4a9286491cf2093c9b741458036015c5fd80950fb60a8c3028c86812f006c04a8097003e2be408fc1c91ac1025e00d8097022f113c31c81f70c92590c317855904623f3c8398f64812f006c04a88e5003e22048ee8ac08037006c1718095023e006c04b8b7305462d8402b814516ea0444058844f16da43fc2f986492c3a045a0a2c1450bfa045a0a2c01b012a2ca416a95d50c0e2db208fc01b00ae2ce208bc01b16dd025e00d860516da02c43058b748037015c04a824d028a007c08f801b178e2c2c04b8ca90a9232b431c844f033d025e00f8b0b012a2f1c04b8cad293207242f98ca2812f007c5858095178e168c2f9831b194608c4b80401b823e468c04a824d022e18e4554844f036a168c2f98b090036077c04b846d0972253a0efd4d10ce2168c31c8383031a077a0dac11f022e113c04a824d0c72007c02b819f8332067c515860f089e02541268aa90c722cf47c984c7091e590a0cfc1650c72184c02b873704860f941e4819f0369090e22786391d161a6c197925b0d6a15542478af314f1066622786390da21674303832f24b61cdc2aa81e302de29e208bc095023e007c02b82431722067408b819904ae17f46079365154a301c2f8946684af015c604419980ae0254126811f04862e4400f811705aa067432682330e1616fc36e85931fb2456433a8199108e1b3c3768339107e3c0c26496da8487047c100c0950546007c1bd87e90fce21147b79251048608040e6823311a21a9c12b4243978a19349b388d10e5210ec36f855921362eb2100c37b0fd21f7404a8e051c3207241198ca10be6329a08fcc87023e322402b8095049a297400f8af917f6181c64081c91c0a2eda08fc057012a093452e801f15f24db49b28653023d067602b8c0a828b06740a241b580ae02546038bc3194a2c1497384e521e9067604a80570c16181400f85f90c1a06740cf8c07178632945828b1f21e9067e04a819f179209745ac8b0c833f02549b281cd271e239a0cec0950c26066436a819d26ca1efc9a9419d812a2f0cb1992e9160906665e4825d0a922c320a2c60b012a322400f8af926ca05120aac5f30af905163028c80823f32042f98c82822f015c56840918dca194c9b74057828a17e4134814503321bc402b8309022e468c2df8095049a1bdc385801f06620824048819d00da04dc3be8123023e) (q (ReplayFast.packedGroup 6 0x1ce01d8e990096006c00183a300e6391404b84190b02528404ac5f30ef1021622e80df094901ce01d8e991d9205ac75f817f00323bc406d81970f2638b404a403b8036022c01d8eeb008a391476481531d7e021407b80cb1de201cc1fa81451332102438a83a31de648840f894e30a5e3d72065c1531d7e05b476480451c8a00ec775801b1b0a361c0658ef308c24992065c02f019636146c38461011e3e243b68ef50f26428a0a9cec9008a391401780cb00323e6c7ab41458b0e161494b8998825f3bc472284091332140c77940e59dee09fc772403b807603860668ec880770384779803b003203d40a590851dea3e9c76440e181c2011472240e180760064067c40701934814065887e81671174b938eee80e7036c00c802f2059011607a8045028e01ca056ce450032363a04bc15324e102563b080d30032424c76a409380060fdc2028eed0372391201cd42d1dc9006676480391c8a04dc00c80fd012a3bc4049800324e23baca5b84ed1a7e10dc113822b1dda010c76a8ee51d32095484340958032021401c8e45026e000c21a82272c1e010c1158ed51d5a3a64772813b00f603343d18ef31dd21d9c69f87431a3e3bb477a84831dee01740c08d5881273bcc09d80931d59006601c8e45026e000c04a8ead027600647794047800600660238019086e01da023c437210a3bd4756800324e23bac01f8ebf1b0a361c02380431daa3a64066836b1dde08ac77287a31dd21d9c0c5812d025e47f44f88eed09060dc402e8d6904fe3bda04ac0391c8a04dc07a8093803e559a01cc13700be04e409f8ead1de603d40498ef5012a00e42818b3f025e18640618dcb2ac60fc47758eef0836351c77840398072017c09f8ef30126120c77681391d5a03d40698137025e13b400f94e31dd6471401a90ab1ffd025604a831f1dd1025609c8ead026e09c47744073803e047201cc18b1dd1002e81d8ebe800f4c4c77440039dd2000c18f8ffc8007033c77880ad1d320254775800308ea025a001c0731de6001c7228ec9019e3bc401c80c9000638c4b3640038006025477580071c8a002c0598d851b0e00c40198ead1daa143c2848b48800701cc77980071c8a02b474c8ec9027e033c77880e11dca016401c80c901ca3bb423b81451dee09fc34195952c2a2034001803110063ab40bf816b1d7d0516067807300163ba405c80b5063a161c39a8da081cb025477580b90746105c1f5409580e63bcc0038e45015a3a64764813f019e3bc40708ee5001600e404a89410eca1f94aca88611dee3bbc1d5850d0baa4112056c0ad1d91037e23a8eee815b001c722802f00e63bcc01c966d0eba10fc0cc400781be3a640678ef1015a3bac0038eed01ca3b9400580391aca1dc43f295951dee10942868156815b001c776800b017236146c383a30832141c1f54007819e3bc423b8ec901be3a640398ef3007202d49b08811101e417c21f925d1d5a02b400383d909da051cb3f40ad81be066474c4073801601cc74c80ad019e3bc40728ee50072051477b9595101e10fc0ef414586023ba2056c0731d32391401c80c923f600bc43f4073801600e406f8e451d92024c84b80cf1de201cc7768477007203243ad87650fca129c817800b00e6037c04980951dd603847728e45019e3bc477686810d063bdc7748f790b7e42ec04bc45d1ddd02560708ee501be39140678ef11dda11dc01c80c9006a429403185bf0eca1f9404a86810d063bdc7bc8ee8812b033c77884770072032425540939d92067c7224073801602e46c28d8709f61084499913e80173bd40058eed00e63a64764807b00ba033c7788479007203240af8097019e3bc423c80951c8a0394772827b1dc6080440790d9087e024c90d8eee8127032405b86270f463b54864824d012502560678ef108f200e406480ad005e017c01c80cf1de202d40598d851b0e417c3b492052cda04dc09c80951de63ab407a967f09da1bcc27c92872ce23bac1cc8f591681025e77b80971dca03947228ec900ba00e40678ef1035e06f442c88110cce05120dec0971dca3b240728e45019e3bc423c8039019219540568145807202d482f876907be48142768137027205120d7cec900f6033c7788479007203240afc10121c5025e03d805d019e3bc401c827f0d061984764407380163bb402e8ef50072033c77880e11dca3b240398eef0102025c77b827f0d06198204bc0df1c8a033c7788ef50072057c04b8eea82bf11e46db40979dde0204764818101c23b9406f8e4500ba033c7788039035e3b8c13d815f012e19820d7c04f1dde037c72280cf1de206bc0de82650b76289a0dece45060a3b520d7c0cf1de211e401c80c90eb61d9481787e5217612ac04bc5bf0d021882039c0730eca1f9401c80cf1de211e40de407381be39140678ef108ba01ca005cef50016033c7788479007202d41008811101e1da421f80971dca03840728e991d92391492e802f240a3ab4b3681371de6140cb3f40978072033c7788d851b0e09fc13d8ef71dc6091c74c87a31daa06bc6b28eeb00aa47ec7228251012e3b22128c0b901660e8c20c802b07da3e8c2ef80f8848f037c7228ef7019e3bc433f807386da3baa005c0cf1de23bd423c800b1d32037c1008e4500b23b240678ef108f200e4064880d00e635a409b813f1d7e3bcc28194b68403) (ReplayFast.packedGroup 6 0x23c777803b1d5a0064778803701b63a6401c8e4500620514204966d1dd61d943f280848073001c779803b1d5a00e4025c4e71dd500e6217822b000e00dc74c8ef51de2036c77981f700723bb40018083200a3bdc0478eef1dca1a0c8c081ef20be182ca9784ed281e4e1a01cc0030106401477b818f011e3bbc24b80d1018e454413c828b1dc63b94aca8683102a18cc4168eeb0cd20e8c20c8fb8800f3bd40258097000e00e401b816d1331034604780031c7a063c8a891c28073001c77a8097011e3bbc0258eed074211f402e808100763ab40018d851b0e12342bb84c7007247140ce869f0d1e3b9477b80d904fe41f486c843f0886497430991c31d321a6413390131dd100e677a848d012e15dc00184c7011e3bbc0258eed074211f401d8ead08c63a6492e87670fe2110c100808f1b0a361c34f868f0d3200e48e180550b76098c51340079dea00ec756801901a2037c722803101a6018c3ae843f000e118c0ef40079dea034401b8e99009e020c778809709fe04640258eed011e3bbc23e83a1003200ec75680df1c8a00c406980630eb640bc1ed86e30eca1f9402e85150102000c6c28d87031a03840bf80071d7e3ba407e9143200a0c9477b8d6d0b8200ac0d0873901e203cc414951e81c3020c0478eef08fa0e8481783db00ba0204001880304f2031c24d8ef70caa129a06fc0030402034604b808f1dde012c77683a108fa037c1ed80e10332034406980d91dca4a3426240d1833212340478eef00963bb423e83a109fe3bac068875d00763ab401f805d0102006400180631c8a067483e8279031a053c8ed4199811e3bbc0258eed08fa0e8477580d1101e1d7406f83db00ba020400c8ef11282036caa88e45033241f40cec17f0339066634085bf04f2195489c8ef681c33bac04b808f1dde012c776847d00763ab400c85771de2036c0a284a51c8a203c21f925d02d9037e0478eef00963bb41d0847d0fea034686c808f087a3bba04bc42b08623bac0478eef00323bc421b81451c89012e2108003012e13ec02591410bfa032627d853c812f125c2bb841b098e17e48a0408f812e034474c80370192106c04795ab1de903260688e991d9200ec756803701c23bac01f8097003207c40648e44811f034474c8037012e140c04740d19d92037c77a818108b63bc406880df83323bb406f809681a33b2406d801901a2065a0cccec9042a3afc0bf807d033206f422d8ef101120064001824704f2031c0c78ee8848f11dc02e80db1bad08560cc845f012e36146c3816f0e3e15e427f856e8333116c7788ec901b600640cc41bd88b63bc476480db0032124c0cccef501a206040cb40d181c23bac04b80190f221e343b480d12a1639140cc8eed084633d20ccc01901c23bac3c887692a16391482f8ef51d92025c01d9287037206bc02340d189da03847758097205e4a1c2818eec81934714064408f887633d4068808e81c311740708e98825f139c7794097825e3a64779809708ba3baa097c1bd006d038622b803681a3116c0708e98819f391404ac22b1dc9023e20d841f1de63bbc01d8ead1c8a00c400c808f1de2102423c8198801700ec756818500163b22047cef300763ab472280310032116c22b8e99019e3baa03bc21500c500de1238ef100763ab401b801904a23bcc04780d100ee03247224077848e023c02480770832025489b40779de2091c047842f00ed03461fe812f1dd9023e1288ef3048e3bc4068803b1d5a00dc00c8eef011e1dc43f282571c8a09741fe8eed1f2a08ac33f8ee50d063bda12ec03b1d5a00dc7788eef01a2023c3b887e508ea129212bc4090191094677880d100763ab401b801904a2389c7224251848e000c100424780763ab42748eea8073391476a8019007101de22e8e991dda00ec7568003009201dc0a78ef31d92497483893608403053c938412f87ea33d489b83a508ae04bc024922e83e3116c0f88e990eda10fc03d80cd0f26091c75f8d3f0401091e00c8f56840308040c4854d219d0806776805d00063bd4241818120fa09e40c29010837b00ec7568ef309ce06f20f8c03b1d5a116c0efd25d1d3106f622b8eea837313b4a5b81af89de067e0a78ef28097012c1d1841728460fac24b819f0dfa1c542c2419f8746013c91741999c62018a025cef100323bac065804b02fa0664722950b01ae1d843c981971d910666061800308460fac0a9c01d029e01da025cef11d92032c01d8ead1dd600640a98ef508f206040258e45084645a40b6ce9902bf053c021415381963bac7788019092e051c722814501be3bba0a3c423029e3ed20a2d50b213e218206fc4212b55032e77580b39de6025e01d84e71d59024e25a801a80e700641fa84191c8a035c059404b803259bca85403b803201cc775804b1de200ec74c8ec902d63afc0bf801b01b6065c3c887692a1639143ca87e501263bcc2c08403094a11ec77b8e3d1dd1024e00c80731dd6012c778803b1d323b240b58ebf02fe036c0cb87910ed2542c72287950fca000c0dc80932b8e3bb2025c0731dd600ec74c8ec902d63afc0bf8171003600646c28d870096391401a80d3032e1e443b48063080e349c779404b80763a64025801b000612d40a3807680e700ec74c846300763a64764816b1d7e05fc00c8ef101b6065c3c8876900e601147228999212d))) (q (ReplayFast.packedGroup 6 0x3a741fb8684839f1b94329940c837b04a40e641b990c607320d7c863039243c20d3c15b2735067e3828e46833b08dc0e7911c833325f40858a248197032c51c416d86be15920a3c01f008d051695d873681a314dc00d404781a205144c88147130a183c4c1816d13160ef4b23804682db051c00d860f130650e43968985028a26442f7898d0ca60f544c383ad02da1c147af81990ce905b64c18985028a0eb40b681998b3a090a0b6c98d07aa05144c886530cea3ce20a9c72d0035051e06886cf003614b43968a6d130d03460688992828b03443058992825f1934b3c40d1931203444c340f3945a03c60f3801a81cb4e4c0e640e1809a073206fc01f15d5036e29c892881a33dc443e85590c92590c9a781cd0c9a0212067c6d10b3503360a596088197276c5be40b38976006a02bc64d0c8e015a056c64d05e9029eaab942e813b007c55a409788ca05da04ac0430a8102365808085811a113c04a808514c619247fc4095810a148c5858b1d03dd023604685231616149c28c81ef13222bd4b88808f824e0442046c6ff10d621143ee8ac7039a02140818a230466023457a808f0876187c355835928122c2a047d08b0035023656381cd010a040c51182330dfe21ac42287dd0f6a190c38586d109962c2c7bd8ad9011e10ec04683b70eaa3fe436c84cb0dfe21d43f7886b0fba21a40e684810c2a1d2c078923520de0deca6f86630aba03643a2408f8c3e1aac1a9408d8206288c32188db013a11bc045825b038216f49c1859f0959021646b88d91626021457a851909961b64927886b10d2130c422808d039a01dc2c6919110e60f041dd874b1446069c56382332db20b849ee861e811b2c040428af50a32239a042cb13016202142938127132102165898b0b010a07bc2ff8b191602422c892843b21860732042c5230dfe21ac26191d325562c0203bd353039901ce0f381cc80c703dca65405d89760c42025c2330a51011e2fe898c807f449400d403ba12211340f582fd054a520201cc36701420c34b4740378dae11042e5401d805200740f9402381aa451c0198d7680331cac8bb40078b26196c003400b8c9a1b7c9b7400784660b6c7e640039d92002c01b8e99007e3bac01180071de21564001805900ba39147768043029e1604115867f1dca3bdc341893f0c1617e430289432846049c05889388007001c0058ef101b6023c777847f0302020400c8dd7001600fc77580071de2036c0478eef08fe060400c804b007619fc77b827f1dca000c34080388077008c00580371d323bc4776803b13320ff40cf80428077023c77783a10ed2417c0058ef101b600ec75680192ce2011ca498e448097002c0038ef101b6060400c8d10800709e400580371d3200fc77580031b0a361c1418ee91dc609842338e6b059d00e601c84a8807f008c00580371d32001c778808f1dde11fc0c08019028a3914021803f0806067a01fc0db094a00e66f488128047002c778808f1dde00ec756801900463bb401c8eeb028a3914211812e8073008c776800b006e3a640398ef080470fd400580371d32001c77880db011e3bbc1d0803f1dd600e477984ef2ce2417c011403f811e3bbc1d0800700163bc406d847f003205142528e451022011c82f967080730fd400580371d323bc406d842d015a008e40880848017001c0c0808f1dde00ec756801900723bac01f800b0046012c1fa84330836391477680d300c61da45ab404b8046002c003808f1dde00ec756807700963a64066925d0ece10fc2f1808d00b23bb4722848b0a0606140a3404b804600e404a8eed00964a048e2409580ee0254011404b801600ec75680391dd600fc0038181011e3bbc00c804b16ae417c3b480632a5e011c7224095800636146c38503091611940b792650e3e131c395853c811b002c0478eef000e11fc0c0808100ba012c83e4077811e3bbc01c8eeb073a001c01d8ead1d7e54ac3c5880b2035012e06980d9019d008e01c80ca801700e4775803b1d5a04bc0058e45000e01dc011800309da011c77681531c2d011e003803b09de06e40d780471de5008e20f84331dda13bc779400b80ee001c005841d1dda13bc2188ef28017017c03b84ed0072023c6c28d870016471424583f10baa176477b967520f60a0c774864f1dc5002e01c807709da09e477580070006012c776848b1c2e008c00580c6809700640538279011e3bbc23f90a50b7e0234772804b0d2e0baa025cef70caa012c0f74077814e00ec75680391dd600fc0478eef003202547228097019602cc77691c500ed02ce13c80030916140c70b802320623ba204bc03b1d5a00e4775803f011e3bbc003847f00320fd4031875b205e3ffc776841b025d025604a808d800609ec13f8ee91dc63bdc0438d1e80971a7c34780e48073001c0c080190072065c066809680731e3c21f84630076077c7564007811e3bbc77a803908fa11d47768ef1000e54b47754007800e02ca01ccee9000e3bcc01d8ead00963bd401c808d1c8a063c001848d22a23b8c047822704563b5477280d11dee1a3c14c97032c0a3de2068c1a5011e3bbc01d8ead0c2e1dbc04bc4631d31023677a8039000e3bcc04684012a5a3bb2046c0d300763ab40188ef5031e000c01c848d22a23b8c0038ef32cda1d7421f84631d3202346e2893b04423b9201cc0071de6) (q (ReplayFast.packedGroup 6 0x7c46e83890f661f1c12c829b2cf6252419888a327be23a21c4c387129a18144b0808100fe20f4881438780f601fc4664381917e006c03d807f0d12253400f81e711ba332c4744377a53e0daa1b8d107253d0dae00f88dc86d318fc8074359808e41a4172434f810e022405e80bf2c010d2e10a8aea8607022418143339a5234ac38f432da18e0b92188c34906210c968d49216864716ec8ad432187de0fc401484f6863f490465a431d803e2bc2188c98f00350c1e00f808c83f3007c13c40778a46146408c860900ee1464291811900361454a218c711ff6444c43888692e0e1d4c7b781f880ef145400d85190a46046425a85210222138c1839449289a1cec19686d50e2e01dc89587ff14ed0c1e1838c250c12146462d4307a892146462f4305a3220732176c02924e64dd2172c01b0136183c172860701350b9600f8047060a26d44d68117013626c418381c905ca14b44d588c10bfa26ca172c09b0e5a1b3c53682ed135626dc46082e485db0bb426188530c9a551c9d6849f0a42269a182c3051362181404d872d135a0c362ce85ef04850c1600f8047060e045c1de8304860f026c30581af136d0c162d7801f008e026c12692151552130c42989ad2d3e08144d3849f09763d9c4db42f586ce1592176d191003e072402342e58bea26ca04dc2e505ea26dc04d86531366168c3248e8b1359051e00f834e81370bb418289b113721b548b0809b028d0bb617a89b705da21c43a98685093e26b488f82e4813726e417a89b705da0b944348f6f135a21c43a986870536488c2ac81c101350b9618289b105da21a47b788710ea621ac42284c305ea26dc17289ab137222344da858d0c9a4dc48c890430d0e1a142ad855d041e0694a8643058c120bb44348f6f05ea26dc4dc86d5060a23444da4305822e26e417289ab0a3a26b4531844f0c923f7c2ac94b70aa90bd6302801b136226e417a89b5060a051e0a38968860b0bb443583018586226217ac9b11372051c4b481671359051e9b2814685db3fec4dc42e585ca26c44dc82ed136a006c17a85f1163a26cc21d934a85eb0bb44da82e5136226e430289b7022e148c95a42ed803644944d642e5803e26e4023936512d23fec438875326720704b2782c3136e12c411b41f1866a1e0a0d7c1af0c8e07c415ac169261907c60f881170bfa0ad44d9857513850ad636e825d16ba26aa12ec3bd2c8d077e0ef925083e31cb432386eb0a5a353c1b392f5284e3f1c11693bc835f045c305897b0bfa25dc95b83bd242e17f44bb4117822e07bc12e81f1056a26ec0d789d5022e07bc31a870906c244c20f8c1f112da0ad44dd804d008e4d944ec41f1856a26ec0268047022e07bc17289d91ff626a443594570fba07040f842b5856a2764172c11705c50ad608b82b5028e3fec43a87ef035e26a4837837b21064ba215ac01f2672011a08bc147056a276408b81d71ff621ac3ee936512da26a497381071256547208bc1af13aa18dc36882b513b21c2408b89cd224a040c7bd89a91fa625b487a89ba856b181c36782b50e5e06bc4ea816d12da26a4026804705aa075caea96bc85c3181c0eb42b593760ad44b682a3003e011c4d4896d137638140e48214856b0d9c0d789d50c761c2497a801a835f0ad4303801f008e0ad430981d7035e0b841bc83490bfa182c15f89d30cea26f40f78f110dba1a3496c92af01ba0bd411a82d50cd50b8615a82e10dba5af2170c01f008e075c4dd82e103de19340d7936f0536153a171c60b03dd06be4b6801f008e075c17081ef035e26a2170c60b056b051c15a81ef0c0a27640eb8ffb26ca21c44b683670c820b0c2fc950f0cb6274a15ad39313b10aaea6b8582854b205c2e44293a66e2cba0f1c63703c50a3e38587ae82d31c240b442758c7609d2140d195097d09e60468b20801f19c40074271897a1792134c1a3138d06a636881a884cf040c592421f87ea087a132d2350466537c2ac94b902b6436c2aa4263869614ec4c742618d9e1cb42968a6c84bb18140eb4215842a075a12bc0332ce62d52128cbeb054629ba10ac60700360854302810304ae17cc30281ef04a23dc432489bd0d22549212bc6890be626f47b84251971628f4151916d0be62e9210ac60503de2eac16a86d10c86040c5378c3d0e163dec5f582a3058a0dec62b87e90b3a0c6c3ee8e3e83ef0d8448641d79746075c12841f1aa86216a0ebc1f1042a2f940fb8c4d0daa515c9749357038208c414d824f03ae299a10ac1f7081e2c8c0f841f78c1607c60f781f117ca01345718257169609746268ba305aa006c0fb821514cd097636a86fb10d607c45f2804d15c62e8c12dc36106c5095e00d81f117ca0d845d182570ab20c244338c4d009a2b8c92583630a5a1f54562811884af07c45f28361009a2b8c7e7888106c62e8a0f8c01b03e22e8a128c01f15c5091e2969426842b0134571833b066a27446a781190dbe554c90996e918910806198895883ef013457182d503ee103c0f382c5189107de0268ae305aa0b1462483490bfa079c6a78c4716964ebc1ae41f183de07c453382a306f638043f5865310da311c7fd85fd189907c60f7824d03e2313400f8f7115c61964326945725d20a0497341f1a426312400f85fd15c6311c2a48c3483d7079c20741df8b16194c4408883110a130c41a8753242e) (ReplayFast.packedGroup 6 0x6a17ec1c923550a3e382865e84e3181c4f442678c0e323a130c5fd15f9090e5808a8526ca323a0ecc7a51ec1067e0cf8e4e838b0b0c13341bd89f24efa0b7c4e51a5105ae389871b072636ba094c5d50c21026e6ab82fd1bbd0216ae5956a81031ab4443407d83f24ab41b0873500fa041c0bd845b08ca3df42a88c9c80fb4ab41b08bdd00fa41a45c487c7193a1d34a8d817708b6155203ec30b255a258ca14407b803601ec03e89c9010a282c00f80472d3225f4040809b1401020603e89c906c21cd436886432b3a27ba03dc07d1392020400f835f00f5020600f808112fa28040428a0b008e026eb6882e4810302043e3874d0136040c00f804705aa021450594b912f902060e0801f0102011a054c35f038a28d2042c07d13920d8431c8085114a006c39a89ef1efa3eec22790f92bea3a3418d962312be09c40634085803601f44e484bb0c0a280431a801f008e18342fc81e724f6045c2be885d0dba19244be849d13ca44944f74081a09a0b9203ec07d13dd00e6083803880fb026c00f804700fa25f40408a0d0c0a23ec3a7945b2932056c1189105141502064be801f008e0a8c1bd8e050fce23ec7b7807fa4a2055203ec01f0aea011a03dc0a129c901e638e846722fe1fec0bd407382de448c039808500f607640e08079003e01f203cc079089e1f743e484c305de0bc41c386ab27b2424203dc1d900f2020403d844f0142414cb27407d8fba01f403f835711850216081807381520e243da807900e605bc03d807f0252006c94a90df003e232c04284bb0c1a1dfa094c36b0fba04a2054c7dd003e05ac03d80730f6a01fc86f87dd0c0a0a3a03cc07902de0dc4054816e80f305bc03c80a99ff606f4435407982de43441c0816f00f23fec43587dd051d01e60b780790d4a1aac37d886b0fba181403f835311e901e6040807f0c3d01ce1bb830d10d61f740398079051e090c00f87dd070e1f7442290c5015218d439984850d6a1acc361816e848721ac0ecc01f0fba232c94f88f280f301e400f886b0fba4a7c0b786f70c0a09e203cc60511f901ce186807310d62114040807f220621ac03c81bd803e1f74054416b914e04a694f88ac80f301e400f812880f321ac3ee929f11e621ac3ee929f02de28b447a86810b3a17cc03c412982de28b4467859d0d0217cc465807980361cd4121407382de21ac422830d0252431403c801b26ca007c039407990d60c3409487dd037a21ac261812900f2211486287dd0152076400d87dd253e23cc0b5816e83b321ac3ee8845025243142618079015205bc465801b02d71ddc7d240a9839a4a7c47c407984c201e403e808100f639cc1949535015207640e089530b6622dc2c4838f1d8605ac74f42618e1209821c7c6f10da603e41d8802a837b16bc03e807b00fe22b494f88a71ce60ca4a9a80a9144e3a6c0b58ec08253007c4358389071e06f4435838910d61f7494f812911f10e3e0b7807f22b217cc45b43898fba007c1c3d2a3119d0e060b7808100fe49ac7fd430d86ee21ac3ee830c86ef3fec0b74371a1a24312186c01f06190dae00f88a6861b231494f88ec851f01f403f835711f905be14787b30e9a05bc03e807f06ae2402147c16f051e22fc1c0890f00f601fc86f89610c0a253494a836a851f05bc1b3838100f2020403d890106ee1f8442189350142040c4a690c512b6113c0ee8ea5295a3a4a0b7c01b0d9e1cb40b792131efe0986040807b00fe1c2c69980a11a120a3c68c416f8e5a020403d807f02de34cc8038d091b66116caa2858482df0e0400f872d28060e540b788c5114e230c8ef838711b105be130839502de1cb4798830c84c30e540b792f50e5a0984186c389071d0986396833b2d461fcc2ac830d04c24a7c3ef87e1104e1ee403f807b0c7e1ba445b8371050e241c86f892286e301ec03f890521be07ba130c08100f623bc478851708b21194755416f80f601fc130833b0fe61564798830d06e223bc478851702de17bc47a83bd0f750dc63f9855900f601fc94f87df0fc2209c3dc929506e2241c4858905050e17bc45b437180f601fc94f87e10f72437c03d807f253e1f843dc929507550c3603e807f116622b445486e7289d09861c7810b06e20c3413088f282df23bc478807d00f622dc49283d51d5205bc76343ab8c16181c4a343958a7614b4186c07d00fe0c3446288c9114e230c1c388d90c0a233c46586df06ae513ca3487e10ab21924421964325210e1e03e807b00fe437c3d9874d06ad0c36396808100f601fc1c7810b06e223cc45688ed070e181447e90df0f6620f4186910311f10e3e03d807f1122222c447929f0fc21ee494a90df112a1814450438982160dc445690f3070f01ec03f810b25a20dc447a438180361cd41c083110a6e14ec026838706c202541c488a71116042c1b888ac8713020403f921307121c2c6998cd919da0a3e984828e87131b3c7bf4387849a0c4429b804d0a761b3c1c388c71ef60d8404a8388870f0c4429d8537009a093439a838f06c202541c492f50c7243cc44e838711290e3e126807b00fe042c968810b06e20c4429b804d0a760d8404a8389165a23d21c4c07f1a66401c66c43818702006c1c4895b1f4a1ad449a895f21f10e2600f88dd07122534862884b0fc64a7c480438982060e0645f838112b6006c39a807b00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba40ad823101be2e9461b8575220a29a41198c4e823306e437081d700ba006c39681cf022e042c9ef81530f8e04647b7852d0555073e00d81cf00b9075e06f81b90036017437586ed02322d340a9810b022e1fcca28805d00361cb406f80730d720d9c53481c905c1054e16982f30f92054a0e7c34d122506e606f83ad15c9065600f819482a71f548cd40e1867237da06fc15301be0384039805d003e2854305826503de075c15a81b91595054e0a980df003e2aea0a9c26503ae0cd42c586dd03de4944440916b09be54fa06fc05d0c16037c16986dd06ba07ba06fc0df01c2054c51e8215149e01cc02e81cf03ed08560dc8214839f1c4416041538ca61a042df807300ba1b3c0a9836705ea1c7c33a8e0c82a7054c02e41b98b16194c8b38d711c024b64441888501b20ed441a87a91d3a1f94ae340e181c20cd40f78215039254e2070c01f066a07bc32981b90dba2a9c55d940d24a22b2c44088451fb203c407041b9837209940eb858b003e1b7402e833503de194c9a18acb1576064c8b382db02322204265885e837301740e782e281c303845f440738c8e09940eb80730696007c5658abb142a0f3c0f782a306f61fa431c884503710d2e1e5834a879f1c74387900900b90f2e32380730796293c31c8be9279e0b545c543cb8e1e017438e83cb201207ba1e5c647079601742fe8a690796191c38e8a3d05830b0492843cb95ba07241518e050c9a18e45d343c7a76202b6a2f911080e7191c056805d009a1c740399549039901ce38e807300ba17f4056864303ae55245a78a6b2686313a056c0df00ba0d24056834b8c86075a056c0ad00e601341a58aa7078e5b44514434b8c8e0d2a1e3c71512890d2e05682db075a19ac1a543ad8bfa01721a5c2db058a29a2056c0ad01bd0cd6305805c84cb181c02e40ad80ba0b84039826506f201742fe8b4d0dc202b2132c3790dba02b20f5c0dd046901ce323805d066a1bb4026870f032601cc45881951226006a039c05d0bfa064c9d7860703ae01cc06f9283009a07aca9c81c9039a2aecb7488452db107ae02e860703ae17f40268073189e2e94b688ae483270c2c18840df85c60172039c05d0e3a552202ec0df00e6007c0c981d71ff621ac26187dd108a01740e686d515be51244398a1504ca0eb202ec0df00e6006c0c981d70daa4ce49b28ffb10d201745358833075901760e081d7166a3fec438875310d61f24261805d033a07ba039c01b01be064c43381e701be07ac7fd88750fde07bc00f807315962aec9bb8273142901ce06f819303ae07ac7fd886b26ca1f743e4834b075a01cc9748f71123e168c11886490c590d2e0eb81ef267207047fd886b10e21d4c3e484c303390a06021950302f5094667a8f5b0b461b020f5c19303ae037c05880df0326017400d4073803e075c06f88af142a29a41d68a4f0daa01ca02ec1d700ba045c7fd88691ede1e749a781190ab21b6439341938b5e085430281ef003e037c7fd88691ede49442f98ae482db49440b640df81be2eac177819303d62fac0f7857514de094470281c9069507ae00d82810d1207aa140c04d15d62eac39a819318ae0a041e3868b14dd0f1e16a82c503dd0a0662b804d15d62eac0c981ef06c22d4c37083632dd1064e61e80df050229bc30281d703922eaca4c945b0e9e064c62b428185022eac302801f15d60b540eb8c572d8246fa140c28117d62eac00f857515d507a60f485e68783021c0448dbc86d729145e782a317250c763918b86814b02944a4420b8dc6082a054c31d18de040c054431d863a15f47fd886b0f92007c57880a906d60b0cb2781c1209a2ec21b5cc79003e2bc418e857d267207047fd88710ea621ac3e484c3033a02a218ec0a918ce31741b3870b0c8e4bd20b6d2f11f9e121c16987ef0fa21d5c1bd837d26563eb406c818106d502a618e816d18de29d40e480a917e60f0463c82a31c0a2ec21e0c60b02da31bc53a857d003e4d94578416d94ea181c2be83c1063902a6054816d0c0e31ba0b6c01f15e205b453a80a92d3e31dcb688bb082db02a439786cf078e05b463b43c78152182c63c860700ae31ba054c31d0afa02a46378a2d1ff621ac633911b2a5229d2054c57d003e2bc41e08a750152319a1c0c9211f9e0df4978848706f603640c0827f07010f0630481190a46190c368801b18ba1c2c7bd8bb121ea2fca1ddc03925cd0ed636e86530b1620dc420895316aa172a1d9d4d526550ec600f8a3d0762006c1de8a1106760b94292810b067217f46a78a4711a628fa1d8ca3d077a293429186ff10d6290426191d111ce29221d6ca3d003e2eac0eb936515750eae1ab9268872b1acc36895e080e701cc5ad438f80e614421c4c0731bad0e1e0398d7c820301cc080438180e6157a1bbc0730cc10dc6039880886d701cc900435f80e645c21abc0730e790c060398758840b01cc82a41c580e61d020b7c0730851059e0b78dee80bb059c02e85f903ce08140e481c500e622bc5348a4f0daa2d6c51e420580ba17e400f8ae50976476488f8ade80bb17e40b3801f1ff621ac02e81c9040a0714535420582ce0724328830114d101767fd886b039a2b9432d863f00b9059e09b85af003e0d5c96486d51ee6073425d8adf02ce113c49e820486af3fec435810b244d0c6ead8857c861b4d7c57e430b8a5a) (q (ReplayFast.packedGroup 6 0xcca9187650fca5652042c5ff04360072035d5e51af1007608b805c801b006c25a8085003a005c36887130d9e017405d86110b7e003466d8cf319a2021c67383f919d217542ee8cf919a6573c00d86a10f42331c86c808301c6116c675806b19ae0a441208582810f334400b8cdb0da21c6423181d5198e006c3d184af097a1dacae1892d018e573c14a8cd2801b1b44367801d017618442df805d01d200346bd84071ae6021c029818a801b1b44367801d0176005c30885bf01d217742ea80850232024c04395bd00a613940068d248127017404280bb0da21b3c00e86110b7e03a42ea85dd0232101c07d8d8d2b9e41043ad80928233122c02c80171ba638ec6ce80d504fe09a435087a1125a347486c80e308b656f47178e1500d612046dc820502fa4542074c05d002e0464091813c81770534042801d002e03a4b16822f2bc602ea074c12901d10536042801d002e123c6ea85d70e36054448b40e98d621b3c10d839481770a5433b4085810a338a044c21b19bd021605d84310da21b3c02e8085017602242df80170e361b4c0c285430a06053485080f5278a05dca8495e31bfa0fec0748dc6829b02ec36781850a86140c02e814d07f637f20a6c14d1bf1061602e80bb0112007400b81510296285c0a68de307f637e20a6c71b2461021605d8089003a1b4c218805d029a35d41fd8d7308c6340c0668d21010a35220a6c431002e285c094c6cf02a2595205dc0890bfe02ec04485bf003a005c02e8119025233cc09ecdd31c4a0fec70a84631a3a37bc350821b1b3904a600e8ce30247017400b871b0d9e1c6420384011c1e372423182771a2a09544268137043d04666688d75080235ea05dc01d0da2107402e80bb19a235ec2038d73074648840c540bb811210742ee85d50176381a07dc01719b6101c6e340bb80ba02242df80170da202ec66d8dd91b02101c8fc8dc72082118c1d192210eb6342c09e8d248177022402e85bf0da21c6405d86fd07ce1394006922101d2101c66986a1198d003669186a1001903a66c686a11a2502ee00b801d142e017422d95bd017636342038cd281771c64359862b0b7e068cae690410eb6024c6738cf90a461b3c27385251992052459940938a4a568a044c6d10d9e024c308401d844a084c00e40878da2104c3bc401d810e378466f8059002e36fc06a86d10da6000c13e84271c5a4d346f1845701b600746f3802f049a11f4426886f1aa6064443b407184fa01c4a91408799be00d40438df5002e36fc36782130006022420e805d080e37bc2818cf50a7a150c6f38577026e12046f98d5303020e1a044c0171b7e03546fa86d10d661ac436796391bc60fd49504087802e00846df8cdf1bc600d41fd805d2a4617fc218875b1bde40bc8eb805f9be63de46ee40218da21b3c20e8128802f046400b802101761c6437e95bd19ea4244010801701761c6467a86fd2b7a11a470b86d10da6007404340218452378c114801700ba0ffc6f5801700ba0fec114805f0042022442680db9bc2118c6874089817604dc0c240218442093400b80bb011208ac0108e1719ea55f4ac285bf010e33446738ceb042e055c6698cf905da47e466b92cb0f41021e05d80212afa021c05d80171c2e009c3678229042e1a7c06d81371fa6541206dcd5301d202ec35886b71b160de44979067064e04d2043c035006635ca010c0e90042005c38d871304521a7caf5828d010e0532044c089045237aa044c22b055604dc00b805d0da21b3c11482170512075c3084087891e0ad2010c0170da21c640ea40178e361c6406d801704420b7200bc22901b6021c38c86b3011218c4041801700420a6c36886cf0da607cc6d48d0f1ade18342ff895d04a622f445c965b1175036e05d82ab024603ec11480da824701d415540fb857208a430685ff042e03ec0e7821481f70aac03a82290176036e00d87130a72160c06d812301f50aae11482c0830b061415542c181761c6c389871905c20b0419942e181761c6c08394b702e90466114811885831c6c3698b26830b337c6a9871b0e261c643698139030a259419942ab9aa61c6c389871919be04e4b3f833283df2f743268bda82571ad457f41198456337a05dc217045604ac15c81ef0bfe017405d80bf01860fa41558229023102ee09580bb234a0aea05dc0bb02560b2415c871b0e2608a415ad0310721062e2728d20825707bc2fc812b0452062c07490671bb90a262df8cdf000635bc06b83ff2126378c3ad85d5208247e46fa418b83de17fc02e822b045237ac66f83ff0812378c2818dee82570a24095818b05660dd2144c2291bb904ae09586b10d6e0ad414582891fa10ad60f782090bfe0ad400d87130b0e13fc2c242b58da21c640ea82ab8d661ac4244838484cb19d49e08df4842b1acc3678719051652f414693c11c1507be36786d103de1844389917d0035073e35986b10d6e1c6414581ce83e3196c0f841f79966193465a41f18ca632e20f7c22b03af08a438c8cdf0d3e18346f5805d081210141ff8def1bc2378c20a95bd08d9073ea5e8327022106e6297801a8233337c08bcdeb07fe378a06fc23d297a35fa039c6470142112c1e1846e80bb007c02e801b00e61b3c06f83110a7614b47bd8361012a07c405340df875a037c5f381b90036017408c8b4d0676045c0858ba52736) (ReplayFast.packedGroup 6 0x8a016c0050c1a004c00280170e261c6435186cf02ae00c402e95dd0e261b3c016403199e600b62c2853c8047383c70983ff19cd004e28a80e2801b183402e4005801a01ac02e809b005a0014006808900d6017401180130d9e00d401882250bfe01646cc8d5d1af204e412b8309028e0de46c54059802e1c4c34180591a9635246b18257061205ac7bc85850035016634186cf02723dc403d4035805a08940168017001a0224aed806b0046004c3698035010a359c69180650eba10fc3d180871a0900d602e87190da600d469080f52562047201ac0170e36095c184891702d500b601687630f8a1d6c0068013004601ac0448005002e08bc02e85ff015e37ac3418df5000609f4aed80590da21ac435b86d3006a354c1548101049a37cc5018f791a5e0c9c844402d801a01ac0448017015e576c38d87130e321b4c032802d006234041994035853e1d6c6f58d530d06040402f8df4800b005c00680892bb60164035805d0046004c36886cf0da609e4002822f038217fc6f580031aa609f41bb8035026e4254074875b2de6410405d40359bd603f46a940058d9e1b4c13c8017001a0224aed806b0046004c368803504fa01c41bc8331055e019c3e082d30ed224b483c8065000a00c4ae692fb0dca45ea038c023001a004c0358089006a01c46d7830904ae03ec07e82251a9103f613e805900ba0ddc43e86cf0e2601ec09f8cb10b0e14ac63f84cb110d03ee1128d7880e3008c006801300d6022401a805d01f621f403840fb8ab2423c00d4071802e576c13e8137212a1d8c3e282ad049a1b3c36986d100e103a636786d304f209f4002803327ae590201ac0172bb636646a580e901f600d401780851b1a341409b845d212a36543b28475203903ee03287650fca21646c48d9f01f60cdc69a95951b4503ee18c8dae81d3352c02e80170e361c4c1bc83470726021403287630eca1f143f2914510b2368c6cf85ff1ef102163688031005e00cc6918d05010a359a038ccbd28221b3c36982790da232f407480fb2a4601c43ad82fd20821644ae640fb806200d492040e98da21b3c65e86d304f2162c4a982fd10762e243e883372b6e0bda05dc24d01d232f42be80bb0b16068417e964081d30d440fd8ffb1fc206aa071d62f0035022603580e3001a33bc0098cd300b6008c13e8ccd06ee33dc02e87130d9e17fc0448ce9084233cc2c3850d18d5022603580e3001a33bc0098cd300b6008c13e837719ee022467380dd12d6204467196311ef233e2071c089001a1c642348089001a33bc071871908e201ac02e80230bfe1a0c67c90af2b8a1acc00986b7037e1b4c0748087199103a638c81072562562c33a80fd0605038eae28017002608bc0a8801700265714117833700d60174011800d19de17fc3418cf9215e335c668824f0e361c6413786d10e261b3c2c38a9101622a22044d5c500d60174215808919e61b4c272960919910226009806b00ba005c215822f19e613940a48cc880d7008c009800d002e1b4436783f500d633bc669808919ce038c1178cd10c22068c2df95cd0d421ea466387fd2b7a11746748ceb08ee0ff41d083e119e613b40a8854281c701acae2408980d65714006806b19de0fdc67483f5080633cc0098017025208ba035c3f5001a01ac0448e132ba60fec71a8e21025237aa044c00d00d60fd40448e21080238d407182251bd5038e36886cf001a18442df80891c42004c6cc80172bb6008c6bc95cf0d421ea48208d1b0ffa1d6c22e90931c5604dc1d0847d0a8613b41f040898da200340098d9900461c641d195bd269a57f468d8d790b7e1a82035c3f50046004c20283ff00d636346c895bd1c5a19fc6828d671b4609fc812406b87fe101403582251bc238b46f1406b804610241fa8013001a005c36886cf045e1844044806b025235ea044c5bf07fe102420280172bb60fd4ae787a1208210fc3ad9093011249140948e14811304dc368928f0f460224063ccf11bf9022638c95bd0dfa140c68e40238026003400b86d10d9e373c66d8d812bb6008c3ad904101120fd420283ff1b8e3724716867f0c2235acae8956c8113003400b8dcf19b6576c011875d087e1d6c0098d810e2601740448dbf0292038c6b58033018e005c369842b0842371c6e48d650736342c1af80ed2789038e00b82251b7d031e2c3801a8113022400680af80ba026e389873b0035022600b8dbf2b16005c93a8dc2810f03d49e24023802e1b44011907923f6019484a8d6b1a1600c409b8d251b7e0216050809a8047005c1b68dc70e320fd420483ff1ba63724ade85030df9004e0068013043637aa009c21b0426005c00680892bb6021436886cf0c220fd40098f631b7e35bc6d48087004637d4049c6130ce9004e36886cf0c220fd40fa8017040e36fc6b790790eca1f940498013049e36a4aca8df5248611cc2524013a0f21d943f2875d0f321d6c8178033002e36fc0578033002e36fc35987190d0637d4009924323c212646f38de3217600dc0d9859503a1024e36886cf0c220fd46b790790eca1f943ad87f10066005c6df8203040e1acc38987190126184c4cb80c7015e1a0c6fa924323c2126c0958de72c9237841a28c88818f1acc38c824d04d902be90580af094d02ee36887190da6553c952847081271b3c1324085811200342ee8084810f))) (q (ReplayFast.packedGroup 6 0x2bec30d8a1880e3007c0328067007601c4042c273157d01c601d806ba8ae4ce45dc40678076019400f802117fa4ce45674065804201946018021007617cc3048bff00ba148c96d40658076040c00f806516022a14304805d0a4643d45df40658076040c2f98ffb10d221d47b787ef26ee4944540405980422b3c8268b8e8043008402c8bb9003e2bec01d836106c6448a02cc03b145a0cc48d2801b0e6a59ec4a882bb095e25ca028c2bf003e283c0508a052a6d00860288059007614fc2d7801f06c218145808a851932008402fcffb10d61f7497387512b65016601d801f00b21b549c989eb039a2d145de405980761b5400d8055868e1cd4b3d80a511c21612028c68900350116370830e807700ec64e80450c0a3242022cbc1008a00145e0805116d600ec64e83611342326c02a8a8724aa001c3ef857d105e17dc02e804d160607248ae4055800a1ccc31f83610e3e02847f182c7206e089c6724051800a00ec64e863f00a20d84399871f00aa2a1c05082c7206e080202ac00500a200ec64e83611342326c399863f0e3e2f0411996d11606097c1948daa80a32f04022c03b193a301400d8731008a2a1c00f8b0303923814826829b0f8e4d3c1b480499ede5332022cbc10aea016201dc03b192201140818643193619345438681178201242f9819b0ee90126002864d00363dec60282c50d4e5032022c0050e1200ec6488103150e190c00d8f7b180a0a8c700865302a900ee5e08045108a00ec64d886300ae2a1a01dc0450fba1f24261803b150e007c88d8b02807700ec02c81c10b5900ee49b803b160639c48d9403b8b6e0edc01d911c808b214c024804500ae424411b921d1936127c34286492bf24474028830301ee2d1a022c0051782214c543801f16060b5402a93cf19361c2431c8045275a30147bd8c8880ab2c0c54382312e022f02024cbc1076e012454396cd00b1012602f823110a601245e08057062e326c314823f00ca194c2be8055003e00d45814055862e113422490e501420d9c1db893703820154a9985b710621d340338b6b05b638641ad8b0302b6044c0bc4067800a1bc42e780f9020a05e2032c05f00ae326c11f885300920c5c22680a1076e2f04343829b2c9e070402a90c729c22c0a02fc3b700be07045e0801f218e2c0a02fc3b717825a3c543812f193618e44408853008a4bc49d68b6b180a079c6444059803e2c0a024c3b7093e115c9cf8685199e326c32496750af901163248653063500d6738864480630ef4b66402f8f8e3dbca748fce805b0ef402e402996c618145b440238c1e0172010cbb90c0a2efa00ecc5b0c0a318200bcc5b1a9e3202009c6d51ee24b9ca2b93570cb200f41278d5e801b03640c0816e800b00140228005001a14541168166801b003400280170e261c6400986a3086a089c1168021029e007410e8df50006140c01185c71bc5004e00286d10d9e00a4308822d043a089c2df8013004500a600284370041008e0028017008635bc6df80030d42343a010c005045a37ba006c00d045a0012006c01b0046017400b8dbf004237ac00680050da21b3c308821d044e16fc2ea80031ade378c35083fd1a1e057c6f740238042001438984370b0d008625a8005001a005c6df86d10d9e017411380210c2235bc6f1821d0b7e000c3508d0f01b6010c1fc8013829e37ba006c4bb000a1c4c00684370026378c2ea8a2e80270014006843700ba37ac368871907ee378402483cd258a0e942368e3d1bb900366f58def002600346f14013800a19fc2128de108060172006c3fd00190016009860d0009004e014801b0026017401184010812001425d8e208053004c02e80230036001425d80170e261c64351867f2ba5008e00280b30026017400280170e261c643518cef07fa100c674867f19cd004e0118cf300261b3c0148ce900ba00b467383f7005e33ba016c02319e6004c368928f2c324212014c013000a005c389871909f600a42bb81570d45008e00980230a1a001400985f9227d00a636780c88047017400986cf005200b4011840507f600bc710402380ba00b400986cf004600be2bb80308053004c00b86d10d9e1b4c0148e251b9200bc2bb84630a8e345409b884d049a09549fd8d74805f001400b87130e321a8c36881d5002600bc70e845d01d640146fe402f9c42001400b87191b9203543688681087611d47ca93f7101e0e6486c843c80531b44947871903aa01740098005002e1c4c1ff802f006a12ec1b4805f27ee38ac014839908fa01646bc8065026e421202cc029002e004c36886d32a9e026402c4065802e373caed8013000a1a04ad1875b0ec6380c3f887c5200a0a6422186790132184c1228db480bf005c009845d01d601668028e02806b01741ff802f00261b3c018c4ff0a7900be00b8e351ba6115c23180d51c5e347401782e9253500b6ae08598802700140598012803b1b3c93b8dee8027007466f801d005a004c679850319d233bc002803119ce0fdc00640318026007467981510e261b3c2159258803b00b40098005002e1c4c38c86a30da2007401a800d07ea0ffc2028031251e19fc0638116806b38d400687130d9e0fd492c401d805a004c01a8e350a66140c0a8801c806b00140068017000a1c4c38c86a3005a004c35886b5080a00c433f851302a2045a018ce150a06) (q (ReplayFast.packedGroup 6 0x5fc09b811d197a006ca6c819718ea03649a785591565047654b87b521be08c4882850080db17442ed806c82331cb42c283f5051e17f48a0411786ce5392089c975035e25ea082c1c9052503f60828bf70c1603f2082c0fd020a01740808bf10bfa077c05441058c1e03f2080c60701fb040402e801f159a2fe407e8bf10c0a040c5fb8a510b4e005c5c68aa511ce2fd207ecbf9020a21ac3ee87c9003e2b349b280fd14a10416080805d17f2169c7ea410197f218245f8801f159a4d947fd8a5110d61f243ee80fd80722e32002c005291103ee002832281f300148ea40f5800a0bd2075c0050bd103a60028e9081c7001453c40e1800a51e206dc0051ef50356002908c819300149be40c7800a48ea05dc0051cd502ce0028e7e815f0014825409b800a3dfa04cc0052989022600280f8810f00147c44085800a1c7a036c0050d9900de2c98ffb10e21d4c18491590c961decb2d81a5006e03740364079953247c454f406d846a1eb2032c0650042006c033c00502220d8432182fb002d019600b80210b3a14c4745405f800a1cd424280168043008402e81110a4648d47fc85590c92590c00b403b8daa00ec12680651faa21d43f788690fa63dbc4cf889313823f3c0b6939106f609f41c7403b9faa21d43f788691ede00ec4cf889312ea27047e7837b1ff20c4c0c082a1053a121c1c4403b8daa0192010c05d0042008c01d8005145a0d84033897500361cd453c89fd00be26c2033c5230daa28b4032cfd510d61f245a293df1655013600280791ef500ee01d8fd510d61f240108a2d234a0d1c1b0801b0e6a59ec6a180a5051616149fe93152d8900ee28a891d0035008e30e801a8043006c002804d004228b4589873506c24e4c26a402185961ccc00d853106d1005e010860700ca005c01d8005010a0174032801717fa00841de8023166e1b845fd872d171e225c600870905ea18e45298fdd00622b3a01dc03b1805019600d8021010a008c002836104c6013404a872f069259ec6a189f306821fdc7bd40598cbe0172011c02100460d8400f85fd0c0e01646458afd17760b54032830d237e55246494065800a008c010872f00cd016600280210046182c303872f003e01646478b01177e0194033c1691efd01965ac8a8480b3008c0108193010a017432981df0042008c30586070bfa007c4938c81077e0cec0cd806c80470084042805d002e021c5ff860b1806008c5f6860704ba2ff2011c01700420ce46a78bfa802f007c00b802300b22bea011c01f002e008413080170042182c0448b00803b19340e640178042008c00b801b05a60072011c021002e008c014c33b0035008e00b801b00425a8c3f9860b0bfa127c2ac8b691f622d9200ec5050fe5005e0108023002e00742f78098803b008400d872d00ca008c033810b27be1f2401787e90a5a054c1bd82a30039005e00d8023002e019c04d802907ae2d9204dc0210e5a0194085802327be1f1c3e4802f1ede1fa4296815325e20e04329801c8047019c0328021039244bc0114099802e2d8a033c01b00b2019c53f8021010e2a0401d8a850113077c01140878bfa0082033c021010a17f403380210e5a091c0028067002e021c010872d05ea182c02e8c99192a23046304087800a008439682f50d0219d404380571925021e00280210ca603847bf40858c1e0082033c00500421cb41bc89571efd0196032897100420b9403381c91c0a0a8c30589ec80cf09c4010406586ce0e3417240598c0e008200bc0210c0e005c53f8367071a2ee200bc01b0076008413380210c0e0a8c010803b049a0de400b802300421cb41238c5b07ea008419c85fd1916194c1ea8f1122ca3c2a00bc021067627a417783390bfa183c6a7801719161b6c02e83d50ca6042c75d8f3926020fba01dc60b004300ec7fd802110d23dbc00d8e751fd10086010810300b2008401d80651ff621ac42284c3003e0734042933d15f50166010803b00ca3fec435884509861b5402c8c9910e6323a02cc03b004201947fd88710ea621ac3e484c300b2323499c81c103390166032803b1ff600844348f6f10e21d4c9db939f26e20a6c24f8559028100e68269069038200e2010c03b00ca019c043805900424e4c5414021807600849b28bfd2752323202cc08900ca019c01d8ffb10d61f24043904d177a4edc01d8ffb10d61f24043904d05de019c52082a300b1022601d806700ca00847fd88691ede21ac42286d5011217cc04c88d115050266151824f18024e645ff4089807645b49db85f31925021e033803b0042019400f8acf039a4ea450c4085860a2bea033c067003e2c02033c03b00ca0bbc1218c990be6194464a40658076007c03280670486007c0338b0100763fec4358bbf00e31f2416a82f100d7070401a4067804200ec038808526ca01ac5298ffb10d61f7403383bb171d01ae01d8071010a4d94309806b038e021c45a8a411ff621d43f788691ede21ac3ee951d25d241bc7f4837b1ee2060c14180d9090e3352043c071007602147fd88710ea621ac3e484c300ce0672042c087003e008456780850075021e010801f159e00ec7fd88750fde4ddc50c407180ca007c57d802117fa184c01d8bb90027004c974406b807601940354067838218e4033803b00ca007c7fd887110ea1fbc038808726724ddc53f40878ea6) (ReplayFast.packedGroup 6 0x23400d805502163fec43a87ef10d23dbc43587dd0f92007c4d8805110f501567fd886b0f920234834881b05e60bdc35586ad013213ac00b83b700aa006c00a86f7148a02c45e7873109764b142c38561035902c67fd88710ea600541078bcd03ce3eccb5c8b9280ab3fec435881b0132005c385808d0f920bcc35684eb076e1a9c35582f720d221c43a9801b002a0cdc52280b1179e01541078b93179a0d0c7b340b189761834059934523be4d3c936805d02e256ac5884099811a3fec43587c920d2005428c8099024e2eba04cc5271ff621ac3e4801f06b1023e00a9113024e31ca046c0170036026400f8119011a023c2ac93f5039a1674a55809900360464a39808f803e023403281cd256a145403b85272496023c0234065a8a646e408186370b3a1a2430481e908a64e0c2f980650c4618f417385eb14c6113c4e286bd0aaa368405594b68133005400f8119011a02648f88b0f025e005a04cc01f01ca023203cc5a3078202dc060823d094101ce8c3971321d20262029d61b002d0146077904c807312d447b803904d6487201cc0eb2d1d005600a8ffb10d621142c6807900a24ce40e084c309e5005602893391ff621ac261801510e21d4c3ee87c900f200e4078401580a20b44058807900a604dcb47911d047e0cdc08781150286127c039805d00a23fec438880110d61f2403c824d0a460ef490c840b0822005c0e581c7109a113c071801505b2042417940e39e5a118c74f405380f2191c071834f01e601447fd886b0fba1f2437b8367014200e407a82750e6e014c26693fd0af627145df40e3acbe01e2039c079223a01e40288ffb10d61f743e4803901420d9c03988710ea6211426186470dee041c0878115244e0704b47811d0136038c0a280eb81420d9c0bb8647096a423c47b846d028639a431395f881c7026c0e0968f0462593c05083670c8e12dc0758695028610ecafc902301e101ce03c80511ff621ac5af8ffb10d6211403c80510fba1f2401c84c30daa21cc1b382ef282a21c43a981c12d1e03c400b83c900e6038a078c1c12c9e0b0c0ce8bd881c708fc0b2802a80a3007c7fd886b0986014418281c1108a073403c858d09e5037e19e947c80a301e438480510dee014c0fc8063818e006a029c07901621afc7fd88710ea621ac261868100f21c2404d80a106ce191c37b834f0e6e037c0e0964f046e0a6c343864924e605ec0bb805300c5037e05083670c8e16cc2db8589076e037c90e823708de4ff40f0830302c205da028c01f01623fec43584c300f20afc050964f03820c142db83b7129e014203cc07902462c8c51640dd86c2038a03cc0dd1ff621ac3e484c3003e01e407891d109d255ca078c0dd024601e45168a9f03ce2a3a03cc0dd025203c403c8a4881e33fec4388753273e050403cc0f1024628b47fd886b01ba04a419887dd0612052408d807882931b547fd886b108a21a42c6864d27ea544ca108559099210ec0a3c551002d0506094812301ba3fec435884509860de452491912086580c9db411b8412000c08d8e18825303cc09140f1824628b4198801f01ba47c450f82090006284409480f1039904a65168ffb10e21d4c435884506120de49cf904303d64eda06ec123145a3fec435801b22360374094801f03ce0072094cffb10d6446c18340dd9ff621ac88d86f703f2048c00f8a2d1ff621c43a986870d0a0374435911b00362114261837903ce073418296d92b2d048e00f8129024604647fd936510ea023409ec7ef26ed04a600f8123002e04a47fd886b108a04640468ab923e2218c56a81cd025f14c4a684129a6ca048e0948a530252007c5098a3b1ff621ac3e4906910d2048c27288e68253007c08c8ffb10d23dbc094808d1ee21b548f888d10c92287c0e6812ba9a2005a094c6d526ae3fec4348f6f1fd2046400d8ffb10d61f243ee88691ede21d43f7933901de292c14f82a7038e22ac8f88a470396130c7b8837d0cae06041c485ff0216017417983b905b20dc2077d06f25ce4ba4a8e891f1fd20dec06c80ef25da1c5c2ac87890b061ec43e28515228e4ad433c41239476284c52d86d51065046661c801a809b0c4402e871d0e1e4694131804d1a8659ec1a0809502320a2c9fe411d8e1e076a064d1a502c6163c259854b2559025e28b805c80bf1cd44f9803f9a86063c0c3805f012e4ab201ecc91003e2c540648c1717a215d454b801f162a0b5401e8cbb058a152465e85f90af900f601f8c7517a21b7c0648c17003e2c5416a803d0e4e220444487dd0fde0d5408e837c807b007c58a82d50dbe252c2ac855d02461f243ee82f305e20d4c1aa80ef007a06940ad815d0aa615543c284c9038a217c2cb844f1975048e2ae855b0192305c36f801f162a252c3f4888106fa0dec39280d904fe0e2418081370f0e048c085939a82471564a29855d003e2c5416a86df02b60574a9584cf15d20bcc9e382310f8e1c741b3874b22321402042c63f0e660212064cca500462a5c1b083790e16048c39a8b7d003e2c5416980b3019232f465d82c517a1048e60b9529182e1cd41b0812301b61ae4384850106621b1438490b11b55048e3878c1706c2048c0598cbc8247007c54b873506c22c540718cbb057a2f4208ecbd10f9241a408e810b140104765e887c920d254ac083815b1c3e1e043c681730116)))) (q (q (ReplayFast.packedGroup 6 0x5e406d801a807f042c082403b829200840a681510ae1007639a80dd007e0074956849f2cf60cc41b0861d009a1cd401b803b00fa3e6425a8281113643cc009833f0196551a01dd34f003b060c1988559007e007c02680b30e6a0d8430e80dd109200dc0c78d51010a43cc009810d007600745a88118821b00dc80c8729021a22043e48180830700fcb3d418181920bca05dc02d002500fe05d8229007d05ee00e803b039205ea01fc361007d02ee05d91a505fe43f44028194817708a46a140959e6605c479c404d8c1e0d2400f8361012a59ec6a18783009a02ea040c0812a6105d60a481468167041c1b081751c46041ca7587350166161423280da8167041c1b0817502b61cd40c48181016638dc6a141818e6a02948d283312cf60aec2b38dc1032902ce083836102ea409c06d81810e6a029403d801f0c3a044405980dd0216012a0c0c01f0692183c026417b806e007401d81e5023102ce083836102ea1cd49a782cb072e212405981891aa105e601c870900970074025417784f2192400e86530256043a00bc155002d01761fe805c82e30fec02e416f87fe01720b6c40100b905ae202805c82d3101c02e41678a4a01720b2c3f900b9058e204805c82c3147c02e415f87aa017200bc555002d05762ab801682ab113c00b415382c6005a0a8c56b002d05362b680168297158400b414989a2005a079c3a72441018e079827900c60516385801681e7005c0a280e30c7603cc324810300260284227894f062e0edc24f868510a6214426187dd1ede279c2d840f381e6051601b810300ae004a079c367002e03cc0ee4141846236f2025c0e3006e043413c804b021e4e6436e88452dd104be01e8012809717cc02580128253072456e86492b6208c47b081d907c61eda091c83f1106234207cc0f923e904767e5925481930b54169807281631cec03d408d8bf2043a03fc091007b17cc0874037807a023400b801b00fe1c2c01b80b10c0a02cc0098365039a0724826874f0f8e056c9a78f6f29b217e44ce4037806e0324151837b0fce3dbc928810f003e073470281c9023717cc009403d86fe00dc064857500fd004e009803c8233004c0f7411580260c7203ec01300f901ee009807a8197004c065411180260662087c0130af9043600994848213004ca084101802644ea07ac013278103ce00988de81e3004c57b40ef80262e6a075c013184503960098ada81c7004c56440d780262ada064c013184102c60098cc4813f004c5a1409980262a8a047c01314bd02360098aa080ff004c5ed40778026293203ac01317b901ce0098b3080cf004c4814065802628e2028c013171101160098a7a8073004c51240378046006c0098361003e07345508037007a07245ed82d506c641343ea89e3053659ec1988045170d00de0098605198a0d845ed801f039a0d8c440807e80630ae4164801b0072006c15c82c9006e004c00f82cb003a0afc01d8051007a006c29c805d006207ba028c013059617cc9e0403b80262a8c3268aa08073007c01b801706c2163c26884d9278e03242a14037803e005c1b0858f123a492c26c854b278d007600e82788043154c00b401583e207da009c013020600da009c08d0026008400a8039138200dc2ba89b08073023436a80170e16006c01b80c70a4e3f54438875310d6206c9a881c1168a042c00a8bcf26e61ab4b1e82368043006c30e8036802700dc081801b1ff621ac3e4808d00260bdc083911d006d004e0108013006e00e40a5911c80730cdc7fd886b0f9200e41848037049a023400a86f71be2031c30885bf0412000c0d581ff0f421e640e880330872396a01cc137006e0934046801507ea01d429c970d1da2396c083909705ee0b5c3ae803305bd004e01b808d002a148c28c805d024e01dc63286130c3a023c1e98013175d008601b80210036027c1ee8038806f006c00b80510ab200dc01d860500c9014601d80370b3a52ac97140378076019c01d80991ff621a47b786d50076181400b803700a201cc52588d1149101ce7fd88691ede21ac422807311fe2f6432185f317aa07b49cc86bd0d8e1b2c26c823103d253c40d440739ff621c43a995bf05464edc2f98bd280a33fec4348f6f0daa2e5c4688b98806f005c7fd886b10ea1fbc4348f6f0fba1f2436a803b0c0a0234826906900a2070427084e50c1217cca89805d0c8616240f485bd078a01cc08080d70162296c01b8a5881af306c2c98c1e81632a9437c8c1881331cd400b870b0ac501563988368807701540468015013202c401d852705ca128c4cf40b180aa026408886130042006c0468015222602c45958b7b00262cea058c65d0119026600d8055004202641a387350dee12d48be85852e62545204ccd432cf65c5c25a92ac80ab006c04680151ff621ac02a836103ce0cc4b3d94f505360d8c5e693b7179d0156046801b00aa0434084810b020e3fec43587c9002a026419b970d00ba02c452b8b93209a070c06b812701f9035e36a80151212148c7fd8871100221a418484cb2a26038c6088209000607fc3d0904106ae1d6c1cf83d1081a102c06b806081c7132c37c40b18132006c02a8107066e5c3402e80b1002a3fec29188691046049c5d79267002a0dac9a785f90ab20a1c5e540b1811a006c7fd886b0f9221d43f788691ede1f740284099802a) (q (ReplayFast.packedGroup 6 0xfc41f68f850c0e465c1d78f2f0e2a3d6c33a8f4100ab00b400a404d9e7e3cd40b681651cb23cbc1158f0d009a0874113845d00063b6c79d80551e4a0a641488f411dfe1d1c2e3962a80ab015418480310cee3c9202ac0311e7e05b472c822b1e1a000c13e8b55125a3c9476780d916ae05f41b9404d800e3cfc0b68e590c1608ac7508f0d044e3b6c10e800304fa068cac9925723ee3d0402682991e49013601883090cfa012e2d28f24800b001c0028f3f0026012c79a816d02ca39647978043209e08ac750860b043a089c3108f0d00063b6c18a8f408097001c0098005003e012c72c80430e0e45dc38b854524dd012e0038013226e001479f804502d23cbc7c29423074619fc05c80c31a9e00648bb8f410e2e0e2c24a89f4800b001c00d872d0b0a0014303928f21090016003801b00261cb42c29141000a01640219634800b001c00f8ded00961c0402686070bfa44dc23584690c7200149e2404d803e37b4025821900b1012ea7190a1000e1c04024c5b9011101167678037003e011472c8137027e04e479f8eb7019a016428181b501864c041f54045800e011418580070c1e007c09b8219296e010c0b94045803e3b3c09b8f3f0276086475b403d8672001a01cc6dd0dbe02a201bc60f000d00d630380068063006c00382630099008e01180311cc205a47a7403182ca05c473240239e96397c0b68f46803b3c8c0b28f26802717f4003400f8c16001e003801f001e1a0403e810d000f001c011800706c2003c340801300361cd4344801d09ba02942c282b900625c0c70690f2802700d400d8013000e0d8405980db05ee017c3e681e7106e464401b40358026001c1b082ef001e1a040e480770036036c00e84dd00be096c14d81e710a605ec343400f8036003c06d8006801f001ca7a801b003e001c13c87350166187406e809900ea2d4401b40078092007c01a807d007a00e40078007209a1f1c3a681552a8638e2003c039007a167401a80490c720d3c38480070382088c31185f302aa033c2f58017065e38e40a99307028e1af405580d4807b004c02281c90092003c16a8039007a012c08780172a7e056c274939a809700d400d8039001e0154228807a808b004c00782d50072413490687c7021e1d342d181552a8636f201ac039009218e41a78709003e003c003806302060b5400980350382413490687c7021e1d3437885a3168e44740ad8089219a08c406f4039803e003c01b803900c6040c16a801300d646fa01cc037003e003c02480390096011400796d10235011616a80370466043c07a85931f9900e601b801f001e00f401c82d5008a043c2c986dd06564942022c03d001e007c01c82d5008a015400d40458be6011400984cb0dbe16340914055803e00e40078007024e05240a58111034e0082007c01f01de012401e800701c6003c03b80550232015c2f98add0025015e01b80ef0612043c2c995bf10a62154422883527324c9c74e869d25fd015603b80e301de01540458057021e194c56e80130b3a0a8cadf88530f6a05540a0825880af18e4077807700ae038a02ac07701de038c02a863900af17cc094801280ab18e4087865315ba004c2ce81e302aa496a007c0e301de00f41b381030142004c007810f0dba194c92f91930382593c14d936e801f040c009803d000e003c00d805500ae00da02ac1d303c20824050864706ce1c2403c8b47223a045c07b9305066e050c181946b010e051a007c00701420d9c033968f29ce593c159968f168e01549ad800f02a60ac202ac2090de23f4201ec04903f201240758075007a00dc16a863900aa0d4c1aa823102b60554800801680ab01d42ba803d006e0b5417787df059a413408480850196004a01ec2d505de15d404c9499297208cc08487e10026210c9cc803c80a301fc3ef4007809201cc02a80c900e2019402880990dc2021401b8007023a04ba042c2ef00f618e40aa8a2b002e056c042874f0212004a00bc1550c72005c0ae86c7065d019602a80c900e601c40478065058a0452047c0c90dc20234087807b078e00da046c0ad24a101fe3eb911080e301240398055019201fc075809f0dc201c4440925111a2043c03d803680ff01cc2ba805480e70154024807501de01cc03f8077011a0a6cb2781c11ac102364158091266a00dc0878649025501fe9b182a300fe004a02ac01f00a901ee31c81550b4659d4318864904622ac202ac04904f2039406b806302ee227c01c404980361cc400f8049269e15640a580f109961b7c04b87271106209c278860d02be0232024c08f00921f1c3e48f6f0fd20dec14d934f299a0152024c08f0092181400982d50d0241a4826810b039201ec05d8145018e222405886a529ae4d3a05dc2d50fde1f8c1be837b2a3a0d4c06c817f04f60ab43e18196816313843ce84510d5d01260478605002602c405d807703920124178883b225901263f786050026072417886ab06f616d414d8831269e012402a408f803e039407780b1003618140098145018e5b3404740bb828a031a058c6050c1a02ea04bc0970a36130405840cf8b3a1c240aa80531c722c2419781bb0292033a086c01f00c5036e1a3801c81971b7401e40858b3a056c0aa81531b7a43fc1188649253a0e0ca348053285501f613c803900fa039415181771c0101f601c804b0c72) (ReplayFast.packedGroup 6 0x2e145bd810b005a041451b806f00350006000865b003e0734010800d00350086000801f0016011c01b8653001e2bd400d81610102156400b8086801b052c02940018002162c16986dd001a217c3ea830e801b0004169800989c2137c19282f28003194c004803500020b4c32980211f5a0034018402180a21b7400085c31ac2194c0568fcf006215641698e1129aa056c3f4885f09920082018c00f179d00363ea87d70f921f743f583b28003194c0008009806a003c027400185a6194c33386dd001a000400480a32ab635843eb81d10fd61e6c7f7837a801b194c33286670dba44443ab87d711121fac393837d001a0dea001c077000500a60248002804f08b4001402580b6000a00ec229000500661128002802f00a400140158436000a005c0190005001e01e8003801e006c001801d00ca018c0218069003e08640134003803600740328007005a00ec1db801b006a004c034801d00ca19d400a8e5d02d60254ac28002800f00943c18031003a006c031806900b2084401a8013007e002c00380390082194c00b803b00aa09240858f0305ca08cc4fe40178036007403180690026005c33a4055803a018c032801f1e66428475d4041803600740318013006a00c4003803900d2145405484cb008227ec08584eb027a208201cd2410392042c196400780d200e400e806300ca009428a8007021601540548a93099613ac8cc83b080ab0094034801d00ca1454329805514e6132c0af84eb103a208442087d12552172202ad21724f20ec2005c03f006200d4009801f0016287ca9f8a1c801700fc00d8069002600e401a801f00aa02a402682a3001600ec0e6405580d20074032801f0ca60154a06804480ab485c2c588310986205c42985c9275a057c02a403f803601a40098039006200d400e80650a2a007c01f8b1315ea2c64265815f242e015c418403f80d20074031806500be007c01f807f000e040454d858b0216292cab9820b0f8d00fe0348039003a018c030810b007e0c7a030c9ff03920cb201fc069003a019428a810b007e31cc265815f09d6206402bc82309e900ee00d801300d200740318017a96e005a018c01b00be10e43c1809a804f52dc0b94025801e007401a8025037213fc0138013006204b407f878301c2014c7e04031803a00940dc94b500c2030405a803a804b007401280630035009600e81bd2aaa04cc09880c1004a03fc3ba803100da0832018c1330262029c01383670062007c01a8a03045d009e042801d004e053cab2401d806e01cc002806b000600d4009800f003e007402b806900ce576438680711f0e4a3cb06812d00f6144c7c98879016e039c1068159045e06c4057407b806a134c07984db02b101c600e80670e2a003c035800300d2004c03d848b226e4de200ec06b00060224073800f01163e4c0099585003a00d4790928f031a01c2045c087003502260358003001e022c4948089010e5762045cf272ae24ecc043c05f0b0501ae24f806b00350216034801a80f3021403c816300ba3982042ce631e9a05b47a940799cca05bc7a7407380e6006a03bc085010e01e40b88076811300647df408782ca05a472640859c963c640b68f1a8107017c00d407d80be414403e407b803a3c82024c07b0092538a03fc09b152901f6a50857e80f7428417c80ae800f044c0034079833e001a03bc23b000d01d60d7800680e7180c0034031806224ba038ca21000d01be909800680d755a400340699a9e001a033d177000d019629b800680c714ec00340618a5a001a02fc72d000d016e381800680b31bb400340578dd6001a02ac03101f9013e0188c14809b00c456a404b80622b62022c03115a501060188c10806700c44ca402b80622cea014c705000d009e068800680330d34003400580620dba001c0070c1e001c00180290009000e0018227000e009c0018005003214d46f6801f0e0217f430383f100b203ecafd934c804f00c40254003800e182c0038031000a006429a800303ea010411785fd0c0e009c0ab83f128463d0405f80c501720112013c007000601042fe8edb1cb200cc01381a300563b3a022c0c31e5e0b3c02a863b04a1010600c814f000900ae72c8f3b1e6a0e8423e804501a601843ad90410fe247dc22180931e81009e00280191db6000c0d181f50026009c0a7822e804f001c0188005003214d467a8f35008a08ac72c805908ba3a84426900b049a1d6c36d904123ee3d02001c003043a001c76d8019008a396438082170bfa181c78695a30eb61d743f8843f004e3cd402c928f2c1a1e8c7508083009e1174233802b1e760e641d4847d0886010414b8f630e8d01063098207049619d43a34027800e001400c85351bda0c840748207036d006600385fd1e7e013489b80191cb205a47978f852846125c0ba4019809a087400182271db60104184801907e20fbc061802702690066003804d226e001486b80190e2a01bc034860700ae366c0318f2f1e820154315834f02423382020c007009a0014305806f00d2015c0318f410082508c797860700be0152020c00700ae018c7a0828500ca030c05f81a300b644dc79d80050c0e465c3bc87151e5e0e74020805507563d6c0768ce080cb00141f881250bc1018e24c867c80bf001489b805f24e60fba02fc007109e465a02bc007226e001405e80c1018a))) (q (ReplayFast.packedGroup 4 0x28da000c015000259a2004c003003200740078037006a001c0058015134627fc01693312c9e25ea001c037006a001c00580150002000c0048033133e2b7403a801a8013023400a4003801a00dc00a8003005a0022001c0010106005c01a8007002a006c001802b27be1f343e387531ede1a1498e92d2800700342df8019003a009c01b8035000e002c00a810b0042000c151964f1461000e00d801700223abc001930100f9008600d8083002e00bc9ef400982161cfc3568008801b003c01b801502ce003401b8167006a001c0058021011a267a010c0010dba00b42c59217199e20c402e82a4801b00d4003800b002a00344d14015802a00dc0058167008d005600b8021000e003c009801d000a3c5400a8023143e0a8c58c4023800e009c00b80051cca004400580470026008401280370002459c7aa888901f21fbc011837d0052282200ac007002a005c0028ef900323b7c0d1801d1e2a09f40138e650022004c0078025006e093483687970f5641040fe80011eaa19d407c861300f208e4175823d1e09008601a80450036017c010800f0096005c009804d199e4c7437a4021806a011401b802c8007009400b8eaf0052000a006c00d020e44744ff811f12f500367e487c70fa64442000c037000e000432d86530016003c01a809d1346) (q (ReplayFast.packedGroup 2 0x7c01a8013000e002c00a8001000627ec0108b768007002c00a8001005a00140a28003007228ca002c02d002a001491f932a800b00540e481c1001600140048003056e593a004c001002a00844bb40038106026a000c035000e005400b8083006e003c013800d0022000c004800116f6042c01681050136) (ReplayFast.packedGroup 0 0x6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38947 : (runProg 6 (evenMask 217) (s38947,get4 s38947 0) p38947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h63 h64 h75 h78 h80 h84 h93 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have good : Claims4 f s38947 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z942 u20 20),Z4892,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1827,(R Z5628 u45 45),Z1827,Z1827⟩,⟨(R u116 Z2703 116),(R Z6580 u31 31),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5287 u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R (R Z5817 u45 45) u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,(R Z6891 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4415 u93 93),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1337,(R Z5394 u45 45),Z1337,Z1337⟩,⟨Z2223,(R Z6044 u80 80),Z2223,Z2223⟩,⟨(R u116 Z3105 116),(R Z7648 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z714 7),Z4786,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5500,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6406,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5204,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1852 116),Z5648,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2746,Z6634,Z2746,Z2746⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4039,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1196,Z5308,Z1196,Z1196⟩,⟨Z2036,(R Z5839 u48 48),Z2036,Z2036⟩,⟨Z2924,(R Z6996 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u75 Z523 75),Z4601,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u75 Z1381 75),Z5415,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2252,Z6114,Z2252,Z2252⟩,⟨(R u63 Z3228 63),(R (R Z7733 u28 28) u31 31),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z811,Z4809,Z811,Z811⟩,⟨(R u1 Z1672 1),(R (R Z5525 u48 48) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6440,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1062,(R (R Z5227 u45 45) u93 93),Z1062,Z1062⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z5689 u48 48),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u126 Z2813 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4248,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1220 84),(R (R Z5333 u48 48) u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2073,Z5864,Z2073,Z2073⟩,⟨(R u121 Z2958 121),(R Z7333 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z4664 u48 48),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1433,Z5440,Z1433,Z1433⟩,⟨(R Z2291 u106 106),Z6272,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3321,(R Z7762 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z864,Z4832,Z864,Z864⟩,⟨(R u42 Z1732 42),(R (R Z5564 u45 45) u93 93),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2625,(R Z6496 u28 28),Z2625,Z2625⟩,Z3547⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3837,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,Z5249,Z1105,Z1105⟩,⟨(R u102 Z1962 102),(R Z5793 u45 45),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z2839 63),(R Z6849 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4345,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),(R Z5356 u48 48),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5992 u28 28),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7538 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u78 Z626 78),Z4723,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5481 u45 45) u48 48),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2428,(R Z6340 u80 80),Z2428,Z2428⟩,Z3355⟩,⟨⟨(R u84 Z902 84),Z4872,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1791,(R Z5590 u45 45),Z1791,Z1791⟩,⟨Z2652,(R Z6538 u28 28),Z2652,Z2652⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3666,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z952 84),Z4898,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1836,(R Z5633 u48 48),Z1836,Z1836⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6592 u31 31),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5292 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),(R (R Z5821 u45 45) u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6895,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u42 Z450 42),Z4445,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1341,(R Z5399 u48 48),Z1341,Z1341⟩,⟨(R u75 Z2228 75),Z6056,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7688 u28 28) u31 31),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4792 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,Z5506,Z1643,Z1643⟩,⟨Z2507,(R Z6414 u31 31),Z2507,Z2507⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5210,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1857,Z5674,Z1857,Z1857⟩,⟨Z2764,Z6652,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z306 7),Z4195,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),Z5318,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5844 u48 48),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u57 Z2945 57),Z7018,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u75 Z535 75),(R Z4631 u45 45),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1421,(R (R Z5424 u48 48) u93 93),Z1421,Z1421⟩,⟨Z2262,(R Z6130 u28 28),Z2262,Z2262⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7740 u28 28) u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4814 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5529 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),(R Z6454 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u93 93),(R Z5231 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1900 102),Z5694,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2825,(R Z6830 u31 31),Z2825,Z2825⟩⟩,⟨⟨Z334,Z4279,Z334,Z334⟩,⟨(R u84 Z1225 84),(R Z5338 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u75 Z575 75),Z4684,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u84 Z1438 84),(R Z5447 u48 48),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,(R Z6294 u80 80),Z2332,Z2332⟩,⟨Z3326,(R Z7771 u31 31),Z3326,Z3326⟩⟩,⟨⟨Z882,Z4836,Z882,Z882⟩,⟨(R u102 Z1751 102),(R (R Z5570 u48 48) u93 93),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2634 u52 52),Z6506,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3858,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5798 u48 48),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2848,Z6856,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z370 71),Z4363,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z5360,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6002,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u121 Z3046 121),(R (R Z7588 u28 28) u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4770 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1584,(R Z5485 u45 45),Z1584,Z1584⟩,⟨Z2434,Z6352,Z2434,Z2434⟩,Z3373⟩,⟨⟨(R u84 Z906 84),(R Z4877 u45 45),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1808,Z5594,Z1808,Z1808⟩,⟨Z2658,(R Z6548 u28 28),Z2658,Z2658⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),(R Z5194 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1844 u52 52),Z5638,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2713 116),Z6608,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3999,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1169 71),(R Z5296 u48 48),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),(R Z5826 u45 45),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2911 116),Z6900,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z469,Z4477,Z469,Z469⟩,⟨(R (R Z1365 u11 11) u28 28),Z5404,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u75 Z2235 75),(R Z6068 u31 31),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u126 Z3199 126),(R Z7696 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z764,Z4796,Z764,Z764⟩,⟨(R Z1655 u80 80),(R (R Z5514 u48 48) u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2516 57),Z6422,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5216,Z1023,Z1023⟩,⟨(R u116 Z1861 116),Z5678,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2770,Z6664,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z317 7),Z4208,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1208 u20 20),Z5322,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u102 Z2059 102),(R Z5850 u48 48),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2949 121),(R (R Z7128 u28 28) u31 31),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z4637 u45 45),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u84 Z1425 84),(R Z5429 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2276,Z6240,Z2276,Z2276⟩,⟨(R u126 Z3304 126),(R Z7744 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4820 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5554 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6468,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5238,Z1079,Z1079⟩,⟨Z1911,Z5699,Z1911,Z1911⟩,⟨Z2829,(R (R Z6839 u28 28) u31 31),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z338 7),Z4295,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5345 u48 48),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z5974,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7449 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u75 Z582 75),Z4699,(R u75 Z582 75),(R u75 Z582 75)⟩,⟨Z1464,Z5451,Z1464,Z1464⟩,⟨(R Z2342 u110 110),(R Z6308 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3333,(R Z7783 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R Z887 u20 20),Z4843,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1767,(R Z5575 u93 93),Z1767,Z1767⟩,⟨(R u116 Z2643 116),Z6516,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3570⟩⟩,⟨⟨⟨Z185,Z3862,Z185,Z185⟩,⟨Z1125,(R Z5278 u48 48),Z1125,Z1125⟩,⟨(R (R u102 Z1976 102) u110 110),Z5803,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2863,Z6865,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z395 1),(R Z4387 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5385,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2210,Z6012,Z2210,Z2210⟩,⟨(R u121 Z3059 121),(R Z7592 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4776 u45 45),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5490 u48 48),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6368 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3380⟩,⟨⟨Z910,(R Z4883 u48 48),Z910,Z910⟩,⟨(R Z1816 u67 67),Z5619,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u116 Z2695 116),(R Z6556 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R Z5200 u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1848,Z5643,Z1848,Z1848⟩,⟨(R (R Z2740 u54 54) u61 61),Z6620,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z289 102),Z4032,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1175 71),Z5303,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),(R Z5832 u45 45),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2916 116),(R Z6961 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z480,Z4500,Z480,Z480⟩,⟨(R u75 Z1373 75),Z5409,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u42 Z2245 42),Z6080,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u126 Z3204 126),Z7705,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4804,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1659,(R Z5518 u93 93),Z1659,Z1659⟩,⟨(R u57 Z2525 57),Z6430,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z5220,Z1046,Z1046⟩,⟨Z1866,(R Z5683 u45 45),Z1866,Z1866⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6688,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4236,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),(R Z5327 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2069 102),Z5857,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2954 121),(R Z7133 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z557,(R Z4649 u48 48),Z557,Z557⟩,⟨(R u84 Z1429 84),(R Z5436 u48 48),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2286,(R Z6256 u28 28),Z2286,Z2286⟩,⟨Z3317,(R Z7753 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z853 65),(R Z4824 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1715,(R (R Z5560 u45 45) u93 93),Z1715,Z1715⟩,⟨(R u116 Z2589 116),Z6478,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5242,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1953 102),Z5705,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2834 63),(R Z6843 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4303,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),Z5349,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),Z5984,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),(R Z7523 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z598 u80 80),Z4712,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5476,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,(R Z6324 u80 80),Z2401,Z2401⟩,⟨Z3341,Z7799,Z3341,Z3341⟩⟩,⟨⟨Z895,Z4847,Z895,Z895⟩,⟨Z1787,(R Z5581 u93 93),Z1787,Z1787⟩,⟨(R u116 Z2647 116),Z6530,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3579⟩⟩,⟨⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1129,Z5282,Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5808,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2874,Z6887,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z421 65),(R Z4407 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R (R Z5390 u45 45) u48 48),Z1317,Z1317⟩,⟨(R u75 Z2219 75),Z6026,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7601 u31 31),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4780,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1606,Z5495,Z1606,Z1606⟩,⟨Z2486,Z6382,Z2486,Z2486⟩,Z3386⟩,⟨⟨Z935,(R Z4887 u48 48),Z935,Z935⟩,⟨Z1820,Z5623,Z1820,Z1820⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6570 u31 31),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z945 84),Z4894,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1829,(R Z5629 u45 45),Z1829,Z1829⟩,⟨(R u116 Z2704 116),(R Z6582 u31 31),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5288 u45 45),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R (R Z5818 u45 45) u48 48),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,(R Z6892 u31 31),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),(R Z4416 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,(R Z5395 u45 45),Z1338,Z1338⟩,⟨(R u75 Z2224 75),Z6046,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u116 Z3106 116),(R Z7651 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z720 7),Z4787,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,Z5501,Z1634,Z1634⟩,⟨(R (R Z2503 u80 80) u110 110),Z6408,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1010 84),Z5205,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1853,Z5650,Z1853,Z1853⟩,⟨Z2757,Z6636,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z303 7),Z4043,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1197,Z5310,Z1197,Z1197⟩,⟨Z2049,(R Z5840 u48 48),Z2049,Z2049⟩,⟨Z2928,(R Z6997 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u75 Z525 75),Z4611,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u75 Z1384 75),(R Z5418 u93 93),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u42 Z2256 42),Z6118,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7734 u28 28) u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4810,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5526 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z6446,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u93 93),(R (R Z5228 u48 48) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1897 u45 45),(R Z5690 u48 48),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6802,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4259 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1221 84),(R Z5335 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2074,Z5866,Z2074,Z2074⟩,⟨(R u121 Z2959 121),(R Z7356 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R Z4665 u48 48),(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R u84 Z1434 84),Z5441,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2292 u106 106),Z6276,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3322,(R Z7763 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z869,Z4833,Z869,Z869⟩,⟨(R u102 Z1739 102),(R (R Z5566 u48 48) u93 93),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2626,(R Z6498 u31 31),Z2626,Z2626⟩,Z3548⟩⟩,⟨⟨⟨Z163,Z3840,Z163,Z163⟩,⟨Z1107,(R Z5250 u45 45),Z1107,Z1107⟩,⟨(R u102 Z1963 102),(R Z5794 u45 45),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2840 63),(R Z6851 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4347,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),Z5357,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5994 u31 31),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u57 Z3032 57),(R Z7568 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4724,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u126 Z1544 126),(R Z5482 u45 45),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2429,(R Z6346 u80 80),Z2429,Z2429⟩,Z3357⟩,⟨⟨(R u84 Z903 84),Z4873,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1792,(R Z5591 u48 48),Z1792,Z1792⟩,⟨Z2655,(R Z6542 u28 28),Z2655,Z2655⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z958,Z4899,Z958,Z958⟩,⟨(R Z1839 u52 52),(R Z5634 u48 48),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6598 u31 31),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z247,Z3983,Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5293 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),(R Z5823 u45 45),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2905 116),Z6896,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u42 Z456 42),Z4447,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R (R Z1362 u11 11) u28 28) u31 31),(R Z5400 u48 48),(R (R (R Z1362 u11 11) u28 28) u31 31),(R (R (R Z1362 u11 11) u28 28) u31 31)⟩,⟨(R u75 Z2230 75),Z6058,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7690 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4793,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1650,(R Z5509 u93 93),Z1650,Z1650⟩,⟨(R u57 Z2509 57),(R Z6416 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3449⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3754,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5213,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1858 116),Z5675,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2766,Z6654,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z314 7),(R Z4197 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1204 u20 20),(R Z5319 u45 45),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2055 u48 48),(R Z5845 u48 48),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2946 57),Z7023,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u75 Z538 75),(R Z4632 u45 45),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u84 Z1422 84),(R Z5425 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2273,(R Z6132 u28 28),Z2273,Z2273⟩,⟨(R u126 Z3301 126),(R Z7741 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4817 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),(R Z5530 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R Z6456 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u93 93),(R Z5232 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1902 102),Z5695,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2826,Z6831,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4283 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),Z5340,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5968,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2963 121),(R Z7418 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u75 Z576 75),Z4685,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1439,Z5448,Z1439,Z1439⟩,⟨Z2334,(R Z6298 u80 80),Z2334,Z2334⟩,⟨Z3327,(R Z7772 u31 31),Z3327,Z3327⟩⟩,⟨⟨Z884,Z4840,Z884,Z884⟩,⟨(R u102 Z1757 102),(R Z5572 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2635 u52 52),Z6508,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3566⟩⟩,⟨⟨⟨Z182,Z3859,Z182,Z182⟩,⟨Z1116,Z5254,Z1116,Z1116⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5799 u48 48),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2852,Z6858,Z2852,Z2852⟩⟩,⟨⟨(R Z386 u80 80),Z4364,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1277 121),Z5361,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6006,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z3047 121),(R Z7589 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4771,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1585,(R Z5486 u45 45),Z1585,Z1585⟩,⟨Z2438,Z6358,Z2438,Z2438⟩,Z3375⟩,⟨⟨Z907,(R Z4879 u45 45),Z907,Z907⟩,⟨(R Z1813 u67 67),Z5596,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2659,(R Z6550 u28 28),Z2659,Z2659⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5195,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1845,Z5639,Z1845,Z1845⟩,⟨Z2719,Z6610,Z2719,Z2719⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4025,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u71 Z1171 71),Z5298,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R Z5828 u45 45),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2912,Z6926,Z2912,Z2912⟩⟩,⟨⟨(R u78 Z472 78),Z4479,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1366 u11 11) u28 28) u31 31),Z5405,(R (R (R Z1366 u11 11) u28 28) u31 31),(R (R (R Z1366 u11 11) u28 28) u31 31)⟩,⟨Z2236,Z6070,Z2236,Z2236⟩,⟨(R u126 Z3200 126),(R Z7698 u31 31),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z775,Z4797,Z775,Z775⟩,⟨(R Z1656 u80 80),(R Z5515 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2518 57),Z6424,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z5217,Z1032,Z1032⟩,⟨Z1862,(R (R Z5680 u45 45) u48 48),Z1862,Z1862⟩,⟨Z2771,Z6672,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z318 71),Z4219,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),Z5323,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2061,Z5853,Z2061,Z2061⟩,⟨(R u121 Z2951 121),(R Z7129 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z4639 u45 45),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1426,Z5431,Z1426,Z1426⟩,⟨Z2277,Z6244,Z2277,Z2277⟩,⟨(R u126 Z3305 126),(R Z7747 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4821 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5555 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6472,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z5239 u45 45),Z1082,Z1082⟩,⟨Z1914,Z5700,Z1914,Z1914⟩,⟨(R u63 Z2830 63),(R Z6840 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4297,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z5346,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z5978,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7452 u28 28) u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z587,Z4703,Z587,Z587⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5452,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2344 u110 110),(R (R Z6310 u28 28) u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3335,(R Z7787 u31 31),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z891 84),Z4844,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1771,(R Z5577 u93 93),Z1771,Z1771⟩,⟨(R u116 Z2644 116),Z6518,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3863,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1126,Z5279,Z1126,Z1126⟩,⟨Z1977,Z5804,Z1977,Z1977⟩,⟨Z2864,Z6874,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4391 u45 45) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5386,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u11 11),Z6014,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u121 Z3060 121),(R Z7593 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4777 u48 48),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5491 u48 48),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z6370,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3382⟩,⟨⟨Z915,(R Z4884 u48 48),Z915,Z915⟩,⟨(R Z1817 u67 67),Z5620,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6558 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5201 u48 48),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1849,Z5644,Z1849,Z1849⟩,⟨(R (R Z2741 u54 54) u61 61),Z6628,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z290 78),Z4033,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1182,Z5304,Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z5833 u45 45),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2920,(R Z6972 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u78 Z483 78),Z4505,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u75 Z1375 75),Z5410,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u42 Z2246 42),Z6082,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u126 Z3206 126),Z7708,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4805 u45 45),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u1 Z1663 1),(R Z5519 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6432,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1050,(R Z5222 u93 93),Z1050,Z1050⟩,⟨Z1871,(R Z5684 u45 45),Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z6698,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4240,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1215 84),(R Z5328 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2070 102),Z5858,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2955 121),(R Z7136 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z559,(R Z4651 u48 48),Z559,Z559⟩,⟨Z1430,Z5437,Z1430,Z1430⟩,⟨Z2287,(R Z6260 u31 31),Z2287,Z2287⟩,⟨Z3318,(R Z7754 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z854 65),Z4826,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u42 Z1720 42),(R (R Z5561 u45 45) u93 93),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u116 Z2602 116),Z6484,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3832,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5243,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1954 102),(R Z5790 u45 45),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2836 63),(R Z6844 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4304,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z5350,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u106 106),Z5986,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3022 57),(R Z7526 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,Z4715,Z599,Z599⟩,⟨(R (R Z1473 u31 31) u61 61),Z5477,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u63 Z2418 63),(R Z6328 u80 80),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3351,Z7808,Z3351,Z3351⟩⟩,⟨⟨Z897,(R Z4869 u48 48),Z897,Z897⟩,⟨Z1788,(R Z5582 u93 93),Z1788,Z1788⟩,⟨(R u116 Z2648 116),Z6532,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5283,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5809,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2875 u127 127),Z6888,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4409 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5391 u45 45),Z1322,Z1322⟩,⟨Z2220,Z6028,Z2220,Z2220⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7604 u31 31),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4781,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5496,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2488,Z6386,Z2488,Z2488⟩,Z3388⟩,⟨⟨(R Z938 u20 20),Z4889,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R (R Z5625 u45 45) u48 48),Z1822,Z1822⟩,⟨(R u116 Z2700 116),(R Z6572 u31 31),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z947 84),Z4895,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,(R Z5630 u45 45),Z1831,Z1831⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6584 u31 31),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5289 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R (R Z5819 u45 45) u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6893,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4423,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,(R Z5397 u48 48),Z1339,Z1339⟩,⟨(R u75 Z2225 75),Z6050,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u116 Z3117 116),(R Z7656 u31 31),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4790,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1637,Z5503,Z1637,Z1637⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6410 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5206,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1854 116),(R Z5672 u45 45),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2758,Z6638,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z304 7),Z4044,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1198,Z5314,Z1198,Z1198⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5841 u48 48),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z2939 57),(R Z7003 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u75 Z526 75),(R (R Z4624 u45 45) u48 48),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R u75 Z1386 75),(R Z5419 u93 93),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u42 Z2257 42),Z6126,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7736 u28 28) u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4811,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5527 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6448,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R Z5229 u93 93),Z1072,Z1072⟩,⟨(R u102 Z1898 102),(R Z5691 u48 48),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 Z2816 126),(R Z6808 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4263,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R Z5336 u93 93),Z1222,Z1222⟩,⟨Z2076,Z5869,Z2076,Z2076⟩,⟨(R u121 Z2960 121),(R Z7358 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z571 u11 11) u28 28),Z4675,(R (R Z571 u11 11) u28 28),(R (R Z571 u11 11) u28 28)⟩,⟨(R u84 Z1435 84),Z5445,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2293,Z6280,Z2293,Z2293⟩,⟨Z3324,(R Z7765 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z871,Z4834,Z871,Z871⟩,⟨(R u102 Z1744 102),(R (R Z5568 u48 48) u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2631,(R Z6500 u31 31),Z2631,Z2631⟩,Z3550⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3841,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5251 u48 48),Z1108,Z1108⟩,⟨(R u102 Z1966 102),(R Z5796 u48 48),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2842 63),(R Z6852 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4357,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5358,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5996 u31 31),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u57 Z3033 57),(R Z7578 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4768,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5483 u45 45),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2431,(R Z6348 u80 80),Z2431,Z2431⟩,Z3359⟩,⟨⟨(R u84 Z904 84),Z4874,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1793,Z5592,Z1793,Z1793⟩,⟨Z2656,(R Z6544 u28 28),Z2656,Z2656⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u67 67),Z4901,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1842 u52 52),(R Z5635 u48 48),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6600 u31 31),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R Z268 u14 14),(R Z3993 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1165 71),(R Z5294 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),(R Z5824 u45 45),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2909 116),Z6897,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u42 Z460 42),Z4451,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5401 u48 48),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u75 Z2233 75),Z6060,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u126 Z3195 126),(R Z7692 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4794,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z1653 u80 80),(R Z5512 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2512 57),Z6418,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3469⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5214 u45 45),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1859,Z5676,Z1859,Z1859⟩,⟨Z2767,Z6656,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z315 7),(R Z4199 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R Z5320 u48 48),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2057 102),(R Z5847 u48 48),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z2947 57),(R Z7097 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4633 u45 45),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1423,(R Z5427 u93 93),Z1423,Z1423⟩,⟨Z2274,Z6168,Z2274,Z2274⟩,⟨(R u126 Z3302 126),(R Z7742 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4818 u45 45) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1700 65),(R (R Z5552 u48 48) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,(R Z6460 u31 31),Z2556,Z2556⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5233 u93 93),Z1076,Z1076⟩,⟨(R u102 Z1903 102),Z5696,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u63 Z2827 63),Z6832,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4287 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1228,Z5343,Z1228,Z1228⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5970 u80 80),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2964 121),(R (R Z7446 u28 28) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u75 Z580 75),Z4687,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u84 Z1440 84),Z5449,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2336,(R Z6300 u80 80),Z2336,Z2336⟩,⟨Z3328,(R Z7777 u31 31),Z3328,Z3328⟩⟩,⟨⟨(R Z885 u20 20),(R Z4841 u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1762 u106 106),(R Z5573 u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2640 116),Z6512,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3860,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1123,Z5255,Z1123,Z1123⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5800 u48 48),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2854,Z6859,Z2854,Z2854⟩⟩,⟨⟨Z387,(R Z4371 u93 93),Z387,Z387⟩,⟨(R Z1282 u93 93),(R Z5383 u48 48),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨(R u121 Z3048 121),(R Z7590 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4772,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1600 u93 93),(R Z5488 u48 48),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2440,Z6360,Z2440,Z2440⟩,Z3376⟩,⟨⟨Z908,(R Z4880 u45 45),Z908,Z908⟩,⟨(R Z1814 u67 67),(R Z5617 u45 45),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2665,(R Z6552 u28 28),Z2665,Z2665⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1001 84),Z5196,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1846,Z5640,Z1846,Z1846⟩,⟨Z2731,Z6614,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z287 78),Z4027,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1172 71),Z5300,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R Z5829 u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2913,(R (R Z6936 u28 28) u80 80),Z2913,Z2913⟩⟩,⟨⟨(R u78 Z477 78),(R Z4485 u48 48),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u75 Z1370 75),Z5406,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R u126 Z3201 126),(R Z7701 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z779 u14 14),Z4800,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1657 u80 80),(R Z5516 u93 93),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2522 57),Z6426,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,Z5218,Z1038,Z1038⟩,⟨(R u116 Z1863 116),(R Z5681 u45 45),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2800 126),Z6674,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4221 u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,Z5324,Z1210,Z1210⟩,⟨(R u102 Z2067 102),Z5854,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2952 121),(R Z7130 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4643 u45 45),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1427,Z5434,Z1427,Z1427⟩,⟨Z2278,Z6248,Z2278,Z2278⟩,⟨(R u126 Z3306 126),(R Z7749 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4822 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z5556 u93 93),Z1706,Z1706⟩,⟨(R (R Z2585 u54 54) u58 58),Z6474,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5240 u48 48),Z1088,Z1088⟩,⟨Z1923,Z5702,Z1923,Z1923⟩,⟨Z2832,(R Z6841 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z340 7),Z4299,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),Z5347,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5980,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7491 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z588,Z4704,Z588,Z588⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5474 u48 48),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2345 u110 110),(R (R Z6312 u28 28) u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3337,(R Z7793 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z892 84),Z4845,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1773,(R Z5578 u93 93),Z1773,Z1773⟩,⟨(R u116 Z2645 116),Z6520,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3864,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1127,Z5280,Z1127,Z1127⟩,⟨(R u7 Z1981 7),Z5805,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2872 u127 127),Z6885,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4399 u93 93),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5387,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2213 u11 11),Z6016,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R Z3069 u127 127),(R Z7594 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4778,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R Z1604 u127 127),(R Z5492 u48 48),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2453 u127 127),Z6374,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3384⟩,⟨⟨Z917,(R Z4885 u48 48),Z917,Z917⟩,⟨Z1818,Z5621,Z1818,Z1818⟩,⟨(R u116 Z2697 116),(R Z6566 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5202,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1850 116),Z5645,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6630,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4035,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1184,Z5305,Z1184,Z1184⟩,⟨Z2024,(R Z5835 u45 45),Z2024,Z2024⟩,⟨(R u116 Z2921 116),(R Z6983 u31 31),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z490 u106 106),Z4507,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u75 Z1377 75),Z5412,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2250,Z6086,Z2250,Z2250⟩,⟨(R u126 Z3208 126),Z7714,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z783 u48 48),(R Z4806 u48 48),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u1 Z1666 1),(R Z5523 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z6434,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1053,(R Z5223 u93 93),Z1053,Z1053⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5685 u45 45),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u126 Z2809 126),Z6708,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4244,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1217,(R Z5331 u93 93),Z1217,Z1217⟩,⟨(R u102 Z2071 102),Z5860,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2956 121),(R Z7141 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z561,(R Z4655 u48 48),Z561,Z561⟩,⟨(R u84 Z1431 84),Z5438,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2289 u106 106),Z6264,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3319,(R Z7755 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z856 65),Z4829,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u42 Z1726 42),(R (R Z5562 u45 45) u93 93),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2611,Z6492,Z2611,Z2611⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5244,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R Z5791 u45 45),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2837,(R Z6847 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z344 7),Z4307,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1250 57),Z5354,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z5988,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7527 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4716,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u126 Z1539 126),Z5478,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u63 Z2420 63),(R Z6330 u80 80),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3352,Z7823,Z3352,Z3352⟩⟩,⟨⟨Z899,Z4870,Z899,Z899⟩,⟨Z1789,(R Z5584 u93 93),Z1789,Z1789⟩,⟨(R u116 Z2649 116),(R (R Z6534 u28 28) u31 31),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5285 u45 45) u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5811,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u127 127),Z6889,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4411 u93 93),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1328,(R Z5392 u45 45),Z1328,Z1328⟩,⟨Z2221,Z6030,Z2221,Z2221⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7644 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z705,Z4782,Z705,Z705⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5497,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2497,Z6400,Z2497,Z2497⟩,Z3390⟩,⟨⟨(R Z940 u20 20),Z4890,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1823,(R Z5626 u45 45),Z1823,Z1823⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6574 u31 31),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z948 84),Z4896,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1833,(R Z5632 u48 48),Z1833,Z1833⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6586 u31 31),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5290 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),(R (R Z5820 u45 45) u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6894,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,Z4435,Z440,Z440⟩,⟨Z1340,(R Z5398 u48 48),Z1340,Z1340⟩,⟨Z2226,Z6052,Z2226,Z2226⟩,⟨Z3120,(R Z7659 u31 31),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z745 71),(R Z4791 u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1641,Z5504,Z1641,Z1641⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6412 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5208 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1856 116),(R Z5673 u48 48),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2761,Z6644,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z305 7),Z4191,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1202,Z5315,Z1202,Z1202⟩,⟨(R Z2053 u38 38),(R Z5843 u48 48),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2941 57),(R Z7005 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u75 Z529 75),(R Z4628 u45 45),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1389,(R Z5422 u93 93),Z1389,Z1389⟩,⟨(R u42 Z2258 42),Z6128,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7737 u28 28) u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4813 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),(R Z5528 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6452,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u93 93),(R Z5230 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1899 102),Z5693,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6829 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4267,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1223,(R Z5337 u93 93),Z1223,Z1223⟩,⟨Z2081,Z5954,Z2081,Z2081⟩,⟨(R u121 Z2961 121),Z7379,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u75 Z574 75),Z4683,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u84 Z1437 84),(R Z5446 u45 45),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2294 u106 106),Z6292,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3325,(R Z7769 u31 31),Z3325,Z3325⟩⟩,⟨⟨Z873,Z4835,Z873,Z873⟩,⟨(R u102 Z1750 102),(R (R Z5569 u48 48) u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2632,Z6502,Z2632,Z2632⟩,Z3563⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3854,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1110,Z5252,Z1110,Z1110⟩,⟨(R u102 Z1969 102),(R Z5797 u48 48),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2843 63),(R Z6855 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4359,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),Z5359,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2151 42),Z5998,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3034 57),(R Z7579 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z638,Z4769,Z638,Z638⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5484 u45 45),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2432,Z6350,Z2432,Z2432⟩,Z3372⟩,⟨⟨(R u84 Z905 84),(R (R Z4876 u45 45) u48 48),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1805,Z5593,Z1805,Z1805⟩,⟨Z2657,(R Z6546 u28 28),Z2657,Z2657⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),Z5193,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1843 u52 52),(R Z5636 u48 48),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6602,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z3995 u93 93),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u71 Z1167 71),(R Z5295 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),(R Z5825 u45 45),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2910 116),Z6898,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u78 Z467 78),Z4463,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1364 u11 11) u28 28) u31 31),Z5403,(R (R (R Z1364 u11 11) u28 28) u31 31),(R (R (R Z1364 u11 11) u28 28) u31 31)⟩,⟨(R u75 Z2234 75),(R Z6062 u28 28),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u126 Z3197 126),(R Z7693 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4795,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1654,(R (R Z5513 u45 45) u93 93),Z1654,Z1654⟩,⟨(R u57 Z2515 57),Z6420,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),(R Z5215 u48 48),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1860 116),Z5677,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2769,Z6658,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z316 7),Z4205,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),Z5321,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u102 Z2058 102),(R Z5848 u48 48),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7124,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R Z4636 u45 45),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨Z1424,(R Z5428 u93 93),Z1424,Z1424⟩,⟨Z2275,(R Z6236 u80 80),Z2275,Z2275⟩,⟨(R u126 Z3303 126),(R Z7743 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4819 u48 48) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5553 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6464,Z2560,Z2560⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5235,Z1077,Z1077⟩,⟨(R u102 Z1905 102),Z5698,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2828,Z6835,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z337 7),Z4291,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1232,(R Z5344 u45 45),Z1232,Z1232⟩,⟨(R u57 Z2099 57),(R Z5972 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7448 u28 28) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u75 Z581 75),Z4695,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1443,Z5450,Z1443,Z1443⟩,⟨Z2339,(R Z6304 u80 80),Z2339,Z2339⟩,⟨Z3331,(R Z7778 u31 31),Z3331,Z3331⟩⟩,⟨⟨(R Z886 u20 20),(R Z4842 u48 48),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1765,(R Z5574 u93 93),Z1765,Z1765⟩,⟨(R u116 Z2642 116),Z6514,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3861,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1124,Z5256,Z1124,Z1124⟩,⟨(R (R u102 Z1975 102) u110 110),Z5802,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2855,Z6864,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z392 1),(R Z4375 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5384,Z1288,Z1288⟩,⟨Z2194,Z6010,Z2194,Z2194⟩,⟨(R u121 Z3058 121),(R Z7591 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4775,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5489 u48 48),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2449,(R Z6362 u28 28),Z2449,Z2449⟩,Z3378⟩,⟨⟨Z909,(R Z4881 u45 45),Z909,Z909⟩,⟨(R Z1815 u67 67),(R Z5618 u48 48),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u116 Z2694 116),(R Z6554 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5199,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1847 116),Z5641,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2735,Z6616,Z2735,Z2735⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4028,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u71 Z1174 71),Z5301,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),(R Z5830 u45 45),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2914,(R Z6950 u31 31),Z2914,Z2914⟩⟩,⟨⟨(R u78 Z478 78),Z4492,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1372,Z5408,Z1372,Z1372⟩,⟨(R u42 Z2244 42),Z6076,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u126 Z3203 126),(R Z7704 u31 31),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4801,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1658 u80 80),(R Z5517 u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2524 57),Z6428,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5219,Z1044,Z1044⟩,⟨(R u116 Z1864 116),(R Z5682 u45 45),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 Z2803 126),Z6680,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4235,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,Z5325,Z1212,Z1212⟩,⟨(R u102 Z2068 102),Z5855,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2953 121),(R Z7132 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z546,(R Z4644 u45 45),Z546,Z546⟩,⟨(R u84 Z1428 84),(R Z5435 u45 45),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2285,Z6252,Z2285,Z2285⟩,⟨(R Z3315 u127 127),(R Z7750 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4823 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6476,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3530⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),Z5241,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1951 102),Z5703,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2833 63),(R Z6842 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4301,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),Z5348,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z5982,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),(R Z7513 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z592,Z4711,Z592,Z592⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5475,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2346 u110 110),(R (R Z6316 u31 31) u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3339,Z7798,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z894 84),Z4846,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1782,(R Z5579 u93 93),Z1782,Z1782⟩,⟨(R u116 Z2646 116),Z6524,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3575⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3866,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1128,Z5281,Z1128,Z1128⟩,⟨(R u7 Z1984 7),Z5807,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2873 u127 127),(R Z6886 u80 80),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4403 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5388,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2217,Z6018,Z2217,Z2217⟩,⟨Z3071,(R Z7596 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4779,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5494,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2485,Z6380,Z2485,Z2485⟩,Z3385⟩,⟨⟨Z932,(R Z4886 u48 48),Z932,Z932⟩,⟨Z1819,Z5622,Z1819,Z1819⟩,⟨(R u116 Z2698 116),(R Z6568 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),Z5203,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1851,Z5647,Z1851,Z1851⟩,⟨(R (R Z2744 u54 54) u61 61),Z6632,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z292 102),Z4036,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1191,Z5307,Z1191,Z1191⟩,⟨Z2030,(R Z5838 u48 48),Z2030,Z2030⟩,⟨(R u116 Z2923 116),(R Z6995 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u75 Z522 75),Z4599,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u75 Z1379 75),Z5413,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2251,Z6092,Z2251,Z2251⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7729,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4807,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u1 Z1669 1),(R (R Z5524 u45 45) u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2541 121),Z6438,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1056,(R Z5226 u93 93),Z1056,Z1056⟩,⟨(R Z1894 u38 38),(R Z5687 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6713,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4247,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1219 84),(R (R Z5332 u45 45) u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2072 102),Z5863,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2957 121),(R Z7322 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z564,(R Z4661 u48 48),Z564,Z564⟩,⟨Z1432,Z5439,Z1432,Z1432⟩,⟨(R Z2290 u106 106),Z6268,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3320,(R Z7759 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z859,(R Z4831 u48 48),Z859,Z859⟩,⟨Z1728,(R (R Z5563 u45 45) u93 93),Z1728,Z1728⟩,⟨Z2613,(R Z6494 u28 28),Z2613,Z2613⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z1103,Z5245,Z1103,Z1103⟩,⟨(R u102 Z1960 102),(R Z5792 u45 45),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2838,(R Z6848 u31 31),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z361 71),Z4308,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1251 57),(R Z5355 u45 45),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5990 u28 28),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7535 u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),Z4721,(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R u126 Z1541 126),Z5479,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6332 u80 80),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3353,Z7829,Z3353,Z3353⟩⟩,⟨⟨(R u84 Z901 84),Z4871,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1790,Z5589,Z1790,Z1790⟩,⟨Z2651,(R (R Z6536 u28 28) u31 31),Z2651,Z2651⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5286 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5814,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2877 u127 127),Z6890,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4412 u93 93),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1336,(R Z5393 u45 45),Z1336,Z1336⟩,⟨(R u75 Z2222 75),Z6032,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7647 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4784,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5499,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R Z2501 u110 110),Z6404,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3437⟩,⟨⟨(R Z941 u20 20),Z4891,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1825,(R Z5627 u45 45),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6576 u31 31),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38947 ok38947)
