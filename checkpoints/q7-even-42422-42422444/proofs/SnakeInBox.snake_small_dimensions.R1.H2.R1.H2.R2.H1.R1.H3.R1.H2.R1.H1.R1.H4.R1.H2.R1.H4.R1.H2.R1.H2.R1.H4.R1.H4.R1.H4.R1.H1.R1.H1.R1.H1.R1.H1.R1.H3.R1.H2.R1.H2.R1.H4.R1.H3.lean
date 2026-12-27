import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s42060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 8781650055176219508748) (lf 57349)) (node (lf 15235063971) (lf 864776894657396764) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 1026926274868150324) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040037) (lf 1008926169741606998) (lf 2040037) (lf 2040037))) (node (node (lf 13490004101) (lf 3391869) (lf 7674737337554715590692) (lf 13490004101)) (node (lf 129204361715875) (lf 1008892084881113116) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040730831) (lf 8633977046484216512566) (lf 16040730831) (lf 16040730831)) (node (lf 1941681) (lf 1103496267042521096) (lf 1941681) (lf 1941681))) (node (node (lf 1450129) (lf 11543085067) (lf 1450129) (lf 1450129)) (node (lf 11879702701) (lf 1008916274136809512) (lf 11879702701) (lf 11879702701)) (node (lf 8120967253) (lf 8412670166292385923136) (lf 8120967253) (lf 8120967253)) (node (lf 893021) (lf 1103486374122078256) (lf 893021) (lf 893021))) (node (node (lf 10671579283) (lf 1117002668079775816) (lf 10671579283) (lf 10671579283)) (node (lf 12684992669) (lf 864785692227010604) (lf 12684992669) (lf 12684992669)) (node (lf 6510338141) (lf 9372062992111659581512) (lf 6510338141) (lf 6510338141)) (node (lf 3244315) (lf 828753600028393480) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3440987) (lf 6493992586751244533782) (lf 1597573)) (node (lf 55528894341157) (lf 819740897712701468) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 15435874356) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 1144040757645852758) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9887652997285959254020) (lf 85764591550475) (lf 8191210143922015158310) (lf 9887652997285959254020)) (node (lf 103915728511147) (lf 9371981903129110954012) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206729) (lf 8486457137089800208438) (lf 15101206729) (lf 15101206729)) (node (lf 111830139851395718072385586) (lf 1103466581033435156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 119852807651339) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703204) (lf 1026937269984591912) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825607806998102042) (lf 8634103152771341254720) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310257855) (lf 1103503967247908926) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10537312397) (lf 16643981319) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 126455380754476) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 123159932829786) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 882806691161735176) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 8191102050933888303130) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 819740899860201500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 128649974693940) (lf 13490512009) (lf 13490512009)) (node (lf 15906676909) (lf 9371999951612480929882) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 1144000075715018763) (lf 891820490707484740) (lf 647199)) (node (lf 8707709976289488437388) (lf 100059182432296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 8634085132875273601078) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 1103492969447112726) (lf 958517) (lf 958517))) (node (node (lf 14295474325) (lf 100061329932299) (lf 14295474325) (lf 14295474325)) (node (lf 105015642841255) (lf 1035951066443415592) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869853) (lf 8265096218100487585864) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 7231754255613330292744) (lf 3350935) (lf 3350935))) (node (node (lf 1826975) (lf 123154362794070) (lf 1826975) (lf 1826975)) (node (lf 12953559225) (lf 1053936877918928940) (lf 12953559225) (lf 12953559225)) (node (lf 13134604257418382180388) (lf 136354877866086) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391797) (lf 8781587002582412951560) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 7305703376888051138596) (lf 13221798021)) (node (lf 1333091880732508196) (lf 8412616103305648078876) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1053962173196812426) (lf 1144040757645852724) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 9150639029324633423974) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 119852807553035) (lf 7674755370644922777670) (lf 1695919)) (node (lf 11745452199) (lf 1008906378532012072) (lf 11745452199) (lf 11745452199)) (node (lf 1098999269653250196) (lf 8265042170506912530496) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130791) (lf 1103496268921569316) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237129) (lf 1008911876090232843) (lf 1237129) (lf 1237129)) (node (lf 12685041819) (lf 981879282806980652) (lf 12685041819) (lf 12685041819)) (node (lf 69825364451415) (lf 9150566955237920948296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 7231799291609604079624) (lf 3260687) (lf 3260687))) (node (node (lf 12953297041) (lf 1144034160575987723) (lf 12953297041) (lf 12953297041)) (node (lf 14161633475) (lf 9150620983040286703660) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 9150566961834990714964) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 6272586616372495335436) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3211601) (lf 6493992585651732906004) (lf 548869)) (node (lf 12013887651) (lf 1026906483658653724) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 981894675969933364) (lf 1630279) (lf 1630279)) (node (lf 136354878750920) (lf 1117012562409111638) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 221195) (lf 3506557) (lf 8191291207615796346916) (lf 221195)) (node (lf 1417261) (lf 1116978477548617756) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 12214517814) (lf 14966972615) (lf 14966972615)) (node (lf 1007733) (lf 1103464381473275916) (lf 1007733) (lf 1007733))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 1117002666804314152) (lf 12953460881) (lf 12953460881)) (node (lf 1549304248956272724) (lf 1053947873035206720) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2007229) (lf 1103496269726875696) (lf 2007229) (lf 2007229))) (node (node (lf 1286173) (lf 1106006) (lf 1286173) (lf 1286173)) (node (lf 69823350956063) (lf 900814489246040108) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025212113) (lf 125358553464916) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391773) (lf 8191102041038283653128) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3244383) (lf 828753600967917590) (lf 1597575)) (node (lf 125905692565637) (lf 85767678754844) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416071) (lf 116554004594740) (lf 5436416071) (lf 5436416071)) (node (lf 1071986469458493610) (lf 8412724223781565628506) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 6346382602072256233604) (lf 900805696441352220) (lf 8191264187117543702566) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 819749693805658152) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 981884780365398070) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 1103475377126588436) (lf 2007219) (lf 2007219))) (node (node (lf 46731190509587) (lf 125353654517812) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 119852807929896) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 9150639008433912496192) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204243140798) (lf 1103512763743715396) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 121506572181645) (lf 17046790270) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200551833775) (lf 954857684774584364) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772475619) (lf 136354072559706) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 999900281473581064) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 8781650062872800903194) (lf 2483200005)) (node (lf 100617059360931) (lf 8633895967397272535068) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027399305) (lf 1026940568519524404) (lf 14027399305) (lf 14027399305)) (node (lf 69826438324303) (lf 9150612004428334268512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 3489988619) (lf 936857586492899398) (lf 1187975)) (node (lf 4228259887) (lf 116553870114856) (lf 4228259887) (lf 4228259887)) (node (lf 6241820741) (lf 8634103147273783115830) (lf 6241820741) (lf 6241820741)) (node (lf 2023543) (lf 134702523695130) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1008906378532012043) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1053967664244621352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 9371900862525073948744) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 6051198663690790535176) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 126452897726550) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 8486484153190006341676) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 139654620758136) (lf 15369543845) (lf 15369543845)) (node (lf 3522869) (lf 6124985642184786214924) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3424627) (lf 855785095276511268) (lf 319495)) (node (lf 1400875) (lf 10469687324) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 7379562420672666271798) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994799) (lf 134701181263908) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473613) (lf 125351036780551) (lf 8781650087062056714310) (lf 3288473613)) (node (lf 16040452263) (lf 1116992771199516712) (lf 16040452263) (lf 16040452263)) (node (lf 7986667591) (lf 9150485886046581620800) (lf 7986667591) (lf 7986667591)) (node (lf 16577781943) (lf 101166210785318) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515669) (lf 13422911560) (lf 1515669) (lf 1515669)) (node (lf 12819194011) (lf 1144008871808237612) (lf 12819194011) (lf 12819194011)) (node (lf 123710025195679) (lf 8634085142770878251080) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195157) (lf 7305604282303086018568) (lf 3195157) (lf 3195157))) (node (node (lf 1843345) (lf 1117015861950873696) (lf 1843345) (lf 1843345)) (node (lf 55531042054213) (lf 9372062976718496792620) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 9150593983432754987092) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 8781343810401557757964) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 6494001592850987663380) (lf 286739)) (node (lf 29139809902627) (lf 94568469331996) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217785703672605851654) (lf 1053952271081603124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609034) (lf 1053965465221333078) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1269899) (lf 3408255) (lf 7305703377987562766374) (lf 1269899)) (node (lf 26941055082509) (lf 8412724189696705167388) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 126456051843126) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 1103478675124649996) (lf 974931) (lf 974931))) (node (node (lf 5570224147) (lf 109960223064116) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 15033172008) (lf 3557187619) (lf 3557187619)) (node (lf 52233044189267) (lf 8486484164185122619456) (lf 52233044189267) (lf 52233044189267)) (node (lf 134156258083004) (lf 134703463465030) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1279072873654468620) (lf 15033491552) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953575607) (lf 8486403088396713525292) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 139652204838996) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522845) (lf 7305676339897124077576) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3440993) (lf 891813891356016662) (lf 1335443)) (node (lf 125355399856260) (lf 1035913683047710748) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 1035944469373550644) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742821) (lf 9371954915616207143002) (lf 7315742821) (lf 7315742821))) (node (node (lf 774704907278172292) (lf 85770967367708) (lf 891813893100847152) (lf 774704907278172292)) (node (lf 130304007577741) (lf 954857684640038952) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 1053942375477067830) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 1103490770289606676) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 139646432870411) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 128649974693928) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 123158724870216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 1103512763877933126) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 981901273039798283) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 8486457131592242069548) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442787) (lf 128657893703776) (lf 15772442787) (lf 15772442787)) (node (lf 3391789) (lf 7674701293364533772296) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 7305658340891777351716) (lf 10000343173)) (node (lf 1035923583015338118) (lf 8265006121918684200988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328513094792527882) (lf 1026943867054456884) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13503584176538449985582) (lf 9371981940512506298464) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302667) (lf 105562444922920) (lf 7674737351848366751806) (lf 1302667)) (node (lf 7449468971) (lf 125351036878888) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 9371981917422762115126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147447) (lf 1103478676735262756) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044239291965446) (lf 1144014369366392843) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 1144042956669141032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1035937872303800392) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 7305577260705321746440) (lf 3326217) (lf 3326217))) (node (node (lf 12953313437) (lf 139647037456470) (lf 12953313437) (lf 12953313437)) (node (lf 5033746499) (lf 8412724198492798189612) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 1035944469373567060) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244351) (lf 7010429357724455305228) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 3408249) (lf 936849888569327652) (lf 1368199)) (node (lf 10994736874783047434250) (lf 126454307012636) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989323) (lf 9371810780636921724982) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452463) (lf 1103466580228128776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219409) (lf 128652189450280) (lf 5436219409) (lf 5436219409)) (node (lf 26941189365801) (lf 1008911876090232872) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 123158187999296) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130745) (lf 1103489671985922086) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 104466222497946) (lf 819749695953223724) (lf 104466222497946) (lf 104466222497946)) (node (lf 140202699612319) (lf 8634103157169387765832) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 6493992579054663139336) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 1144039658738401380) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 1008906378532012084) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 9150611997831264501844) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 8191102043237306908684) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 999900282278887444) (lf 1106053)) (node (lf 29140078370853) (lf 8486276978811053899804) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 704564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176132714901618730) (lf 1053967664244621398) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 24740957921293) (lf 3539327) (lf 909828290939273254) (lf 24740957921293)) (node (lf 11068532859376786292748) (lf 8486529180390187106332) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1513262256791076880) (lf 954863182332723254) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1007667) (lf 1103492968776024076) (lf 1007667) (lf 1007667))) (node (node (lf 14161191059) (lf 116553870114827) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 16643981352) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 8486511185782886891584) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529086) (lf 134706147819630) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10537361549) (lf 15301959780) (lf 10537361549) (lf 10537361549)) (node (lf 140200686117047) (lf 11543429164) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778806339) (lf 15435874390) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 7453277314084833198088) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3391845) (lf 7305793441184017317910) (lf 1089541)) (node (lf 56628003282983) (lf 7084369465202851627036) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 119852807929908) (lf 13490512069) (lf 13490512069)) (node (lf 15906726117) (lf 9371972930014716657754) (lf 15906726117) (lf 15906726117))) (node (node (lf 253963) (lf 1026906486007955484) (lf 7674737344151785357360) (lf 253963)) (node (lf 8707709976289488486564) (lf 1035922479140667432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698586323) (lf 8412697182392592056374) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 1103478675795738646) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 12214919222) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091751) (lf 1026940568519524392) (lf 105015777091751) (lf 105015777091751)) (node (lf 990912328639266970) (lf 136352864600136) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3285391) (lf 5460866824533992112136) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 1053958868151468043) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 981879282807259180) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604257418382426180) (lf 128658162139236) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211569) (lf 7674737322161552801800) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 7305676355290286866468) (lf 11074117765)) (node (lf 26940786663461) (lf 109961632350236) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 1035953265466703924) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114718443) (lf 9150621013826612281444) (lf 17114718443) (lf 17114718443))) (node (node (lf 1433735) (lf 327691) (lf 7674737355146901635140) (lf 1433735)) (node (lf 11879702699) (lf 900819985864507432) (lf 11879702699) (lf 11879702699)) (node (lf 1098999269653364932) (lf 109964048269376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986798679) (lf 1103489671851704356) (lf 7986798679) (lf 7986798679))) (node (node (lf 819742003734659206) (lf 954868679756480523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 900814488306352172) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 8265123239698251857992) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 6051207670890045292552) (lf 3326221) (lf 3326221))) (node (node (lf 15101075615) (lf 1026940571136852058) (lf 15101075615) (lf 15101075615)) (node (lf 15235326147) (lf 9371954890327439704108) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 8265123246295321624660) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408193) (lf 7674512144379207122956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 8191210142822503530532) (lf 9740205138888510980100)) (node (lf 11611234467) (lf 954848888681562140) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 8043681236124437119030) (lf 7449862223) (lf 7449862223)) (node (lf 1958097) (lf 134702523547656) (lf 1958097) (lf 1958097))) (node (node (lf 14026940557) (lf 94561490010123) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 13422362664) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510272585) (lf 136352327729216) (lf 6510272585) (lf 6510272585)) (node (lf 1007707) (lf 1103478677137915946) (lf 1007707) (lf 1007707))) (node (node (lf 10671595675) (lf 1035937874786959432) (lf 10671595675) (lf 10671595675)) (node (lf 1548461) (lf 8486322023603420708908) (lf 1548461) (lf 1548461)) (node (lf 9371954918371161129118) (lf 9150620998433449492552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293463) (lf 7453223270889304653832) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 1144042956669141003) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 900825483422728244) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711999717) (lf 9371981933915436531796) (lf 16711999717) (lf 16711999717)) (node (lf 3293511) (lf 909828289194442764) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 7305586274501646270484) (lf 90117)) (node (lf 11476983971) (lf 900805692213231644) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 13422362676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876169) (lf 1026940568519524438) (lf 1876169) (lf 1876169))) (node (node (lf 900799099506311300) (lf 3416479) (lf 8191246171619522560036) (lf 900799099506311300)) (node (lf 15772016811) (lf 1026906483659030556) (lf 15772016811) (lf 15772016811)) (node (lf 13893198023) (lf 9150485880549023481910) (lf 13893198023) (lf 13893198023)) (node (lf 15906513073) (lf 1103503963624030216) (lf 15906513073) (lf 15906513073))) (node (node (lf 1712273) (lf 11543863340) (lf 1712273) (lf 1712273)) (node (lf 12953460911) (lf 1026930672914726952) (lf 12953460911) (lf 12953460911)) (node (lf 8120868937) (lf 8634031095177303195712) (lf 8120868937) (lf 8120868937)) (node (lf 1711434936395595868) (lf 1103489672657010736) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14698143899) (lf 1144024265575612488) (lf 14698143899) (lf 14698143899)) (node (lf 1564735) (lf 8412580083304722071596) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 14227783764) (lf 6510338129) (lf 6510338129)) (node (lf 3293467) (lf 7231871349203642138632) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1138823) (lf 3473755) (lf 7010501420816051503126) (lf 1138823)) (node (lf 55528894275589) (lf 864776894657495068) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453701) (lf 15704342580) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 1117021358502264918) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95117487743109) (lf 85765396856843) (lf 7305793449980110340134) (lf 95117487743109)) (node (lf 97318390292621) (lf 9150638988642703196188) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 8634031089679745056822) (lf 14027399313) (lf 14027399313)) (node (lf 2023669) (lf 1103472078591655956) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 119856096297012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703188) (lf 1035944469373550632) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610379350219) (lf 9150611986836148224064) (lf 122610379350219) (lf 122610379350219)) (node (lf 140203773386943) (lf 1103490773510832196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12684861581) (lf 16644104312) (lf 12684861581) (lf 12684861581)) (node (lf 17114325175) (lf 128654404042796) (lf 17114325175) (lf 17114325175)) (node (lf 15772459235) (lf 125358956118106) (lf 15772459235) (lf 15772459235)) (node (lf 3522857) (lf 891813890416492552) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 909828290133966874) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 8264961085922410414108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 136347495612468) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 9372063002007264231514) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 94560953106443) (lf 936856486981271620) (lf 647215)) (node (lf 1433647) (lf 105557411659816) (lf 1433647) (lf 1433647)) (node (lf 981901281160872082) (lf 9150593966940080570422) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2040053) (lf 1103496267982045206) (lf 2040053) (lf 2040053))) (node (node (lf 14295408773) (lf 981884780365135883) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 1117015860944044072) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 8412670170690432434248) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 7305541231908302716936) (lf 3449251) (lf 3449251))) (node (node (lf 10671579287) (lf 123151745466379) (lf 10671579287) (lf 10671579287)) (node (lf 12953559217) (lf 1116987273641639980) (lf 12953559217) (lf 12953559217)) (node (lf 15369789637) (lf 139653412798566) (lf 15369789637) (lf 15369789637)) (node (lf 3424565) (lf 5534689831825006821388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7453277329477995986980) (lf 7231862348606289805445)) (node (lf 1333088032240467976) (lf 8633977032190565351452) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8634058124478159274122) (lf 1117021358502264884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114718415) (lf 9371999958209550696550) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581133446) (lf 119856096297000) (lf 8191264204709729747014) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 1026920777309929512) (lf 12819226795) (lf 12819226795)) (node (lf 5839151175) (lf 8412616123096857378880) (lf 5839151175) (lf 5839151175)) (node (lf 16712130743) (lf 1103503965503078436) (lf 16712130743) (lf 16712130743))) (node (node (lf 1515671) (lf 1026926274868150283) (lf 1515671) (lf 1515671)) (node (lf 12684976283) (lf 1008900880973856812) (lf 12684976283) (lf 12684976283)) (node (lf 105784551419033653416149022) (lf 9371927884122838220872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 7305586267904576503816) (lf 3293455) (lf 3293455))) (node (node (lf 15100780689) (lf 1026943867054456843) (lf 15100780689) (lf 15100780689)) (node (lf 15235375299) (lf 9371981911925203976236) (lf 15235375299) (lf 15235375299)) (node (lf 16040911015) (lf 9371927890719907987540) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 828747003226963980) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 828752501322055700) (lf 155659)) (node (lf 15235113123) (lf 1035913683047612444) (lf 15235113123) (lf 15235113123)) (node (lf 56629748359235) (lf 1008916274136809524) (lf 56629748359235) (lf 56629748359235)) (node (lf 1925227) (lf 1144034160575987798) (lf 1925227) (lf 1925227))) (node (node (lf 352267) (lf 3539325) (lf 828755801064947750) (lf 352267)) (node (lf 26941055131685) (lf 1144000075715493916) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 119858981978166) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 1103466580496564236) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 1053936877918584843) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 14227767336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549304248285167688) (lf 1116998268757917760) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1941725) (lf 1103503966308384816) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 704523) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 8043681230626878980140) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321437) (lf 126458065109076) (lf 15101321437) (lf 15101321437)) (node (lf 3440925) (lf 6494019600652427411464) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3277151) (lf 7305658333195195957270) (lf 1204363)) (node (lf 94569074278532) (lf 981870486713958428) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 981901273039798324) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062978719843958954) (lf 8486511200076538052698) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 702640716170477700) (lf 10469212171) (lf 828759099868315690) (lf 702640716170477700)) (node (lf 103915728511141) (lf 864785690750451752) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 1008906378532274230) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 134702523645972) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122323) (lf 136348502523956) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307680279) (lf 123151745466408) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066955) (lf 116561655005256) (lf 122610245066955) (lf 122610245066955)) (node (lf 140203706269886) (lf 1103492972668338246) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 8117414155484147122316) (lf 116557292945492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200551833759) (lf 8043735273822407524396) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007363) (lf 139652607492186) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 1071957875511640072) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3539303) (lf 6494001601647080685604) (lf 4630683653)) (node (lf 127005338427555) (lf 9150404801462079504412) (lf 127005338427555) (lf 127005338427555)) (node (lf 936859236700815496) (lf 1035947767908483124) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438291535) (lf 9371972933313251541088) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 9328558120) (lf 999907981276201030) (lf 1302673)) (node (lf 7449485359) (lf 5771788328) (lf 7449485359) (lf 7449485359)) (node (lf 6241820693) (lf 9150611981338590085174) (lf 6241820693) (lf 6241820693)) (node (lf 8523817079) (lf 1103496268250480666) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632915856606773254) (lf 1026920777309929483) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 1117018059967332392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 981894675970048072) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 6124985639985762959368) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 128649974693899) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 8634058105779951190060) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 981901273039814740) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359031) (lf 6272559594774731063308) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3473779) (lf 882806693040783396) (lf 581639)) (node (lf 58826892337187) (lf 119857237147676) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376005711) (lf 105565330604086) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485263) (lf 1103458883646619656) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957261) (lf 125351036780555) (lf 8191291228506517274698) (lf 5435957261)) (node (lf 16040583343) (lf 1144014369366392872) (lf 16040583343) (lf 16040583343)) (node (lf 5839052823) (lf 116561118134336) (lf 5839052823) (lf 5839052823)) (node (lf 1144050661371723958) (lf 134702523793446) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12416360585) (lf 954873081225707592) (lf 12416360585) (lf 12416360585)) (node (lf 12013887643) (lf 7379517379178834346028) (lf 12013887643) (lf 12013887643)) (node (lf 140202833862863) (lf 9150593976835685220424) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227925) (lf 7674539163777948139528) (lf 3227925) (lf 3227925))) (node (node (lf 1843393) (lf 1144037459715145824) (lf 1843393) (lf 1843393)) (node (lf 11953868501719538221060) (lf 12214255668) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143526599) (lf 9371954912317672259668) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260741) (lf 6125057699778824273932) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 828753600833699860) (lf 548883)) (node (lf 55528088969251) (lf 8043555121041219354652) (lf 55528088969251) (lf 55528088969251)) (node (lf 98531217821735768226848774) (lf 1117002666804314164) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133265261609002) (lf 1117015860944044118) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1400971) (lf 3441023) (lf 855785095410728998) (lf 1400971)) (node (lf 59926672416781) (lf 8486511165991677591580) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513262256791076936) (lf 128655075131446) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 974899) (lf 134702523580428) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 109960491499572) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 15301640232) (lf 3557187603) (lf 3557187603)) (node (lf 51133398212635) (lf 8634058116775067467840) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 134703731900490) (lf 2089087) (lf 2089087))) (node (node (lf 10478164980977407000588) (lf 15033171979) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 8633977040986658373676) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 14630469718) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 828759097586614280) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3490145) (lf 999900282413105174) (lf 1597587)) (node (lf 1026915284114751620) (lf 1053928081825628188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899512329) (lf 1053958868151468084) (lf 4899512329) (lf 4899512329)) (node (lf 7315742765) (lf 8486529214475047567450) (lf 7315742765) (lf 7315742765))) (node (node (lf 139275) (lf 85767678558219) (lf 909828291610361904) (lf 139275)) (node (lf 103915460010125) (lf 94563771711528) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151171) (lf 1116992771199778870) (lf 5839151171) (lf 5839151171)) (node (lf 1859763) (lf 1103496267847827476) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122309) (lf 864791188308672523) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 136347495612456) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867210) (lf 125357748158536) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227907) (lf 1103496271471706186) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 1008922873824018516) (lf 6375596059) (lf 6375596059)) (node (lf 21475369022) (lf 8634031084182186917932) (lf 21475369022) (lf 21475369022)) (node (lf 8634112179769926238370) (lf 136354475212896) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457325) (lf 7305793433487435923464) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 6494019616045590200356) (lf 11074084997)) (node (lf 1035927981061849222) (lf 8412580074508629049372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 1035951066443415604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538181550126) (lf 9150639026026098540640) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 109960223064104) (lf 8191246185913173721150) (lf 1433739)) (node (lf 4228243495) (lf 126450682724392) (lf 4228243495) (lf 4228243495)) (node (lf 121510330785989) (lf 9150639002936354357302) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800679) (lf 134702523777060) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279781031942) (lf 900825487919087680) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 1144050653250650152) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 1053952271081717832) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 7674512142180183867400) (lf 3178765) (lf 3178765))) (node (node (lf 15100797085) (lf 139646433148939) (lf 15100797085) (lf 15100797085)) (node (lf 13356277955) (lf 8486511174787770613804) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1053958868151484500) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 7231790286609372577804) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 3424633) (lf 999900283352629284) (lf 1630343)) (node (lf 96218878664867) (lf 128653330300956) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 109963377180726) (lf 7449731147) (lf 7449731147)) (node (lf 9372022478413690945710) (lf 1103472077786349576) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9731940489) (lf 136348770959400) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605737) (lf 1026926274868150312) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272597) (lf 125357211287616) (lf 6510272597) (lf 6510272597)) (node (lf 136905708437688) (lf 1103490771497566246) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10404098780955983101962) (lf 1026930675263766600) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 103366039781530) (lf 8043600165833586163756) (lf 103366039781530) (lf 103366039781530)) (node (lf 1144037465621479630) (lf 9150611991234194735176) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211543) (lf 828752500516749320) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 1144039658134208523) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 1026920777309929524) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 9371972926716181774420) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 828755799320117260) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 7674737328758622568468) (lf 1138821)) (node (lf 55528357437477) (lf 8633850931400998748188) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035937878814244998) (lf 14630469684) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307900137643) (lf 1117018059967332438) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 80999653353768227677749252) (lf 9060024331) (lf 936849888703545382) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 8634103132980131954716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502259728) (lf 8043735279319965663286) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 1103496267310956556) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 9060401204) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 17046683688) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357961242) (lf 8634085138372831739968) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902398014) (lf 1103489673596534846) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832345243) (lf 15435874315) (lf 14832345243) (lf 14832345243)) (node (lf 140200686117039) (lf 119858310889516) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181492323) (lf 15704342614) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 7674638242969750470664) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3424613) (lf 8191237156723686408214) (lf 872488965)) (node (lf 56628540153895) (lf 7379517370382741323804) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 123151745466420) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 9150621008329054142554) (lf 15906726061) (lf 15906726061))) (node (node (lf 385035) (lf 1026906483658555403) (lf 882809992917844030) (lf 385035)) (node (lf 8707655931444491223180) (lf 1053936877918584872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 9150566945342316298294) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 134702523662358) (lf 991349) (lf 991349))) (node (node (lf 10537312403) (lf 12214255627) (lf 10537312403) (lf 10537312403)) (node (lf 135802505339063) (lf 1035947767908483112) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810525) (lf 139651399532616) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 6051162634893771505672) (lf 3293443) (lf 3293443))) (node (node (lf 1302683) (lf 1117009264881107028) (lf 1302683) (lf 1302683)) (node (lf 12953575609) (lf 1008900880974135340) (lf 12953575609) (lf 12953575609)) (node (lf 13134604257418382426148) (lf 136354743648356) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244337) (lf 8191246156226359771144) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 828759099465662500) (lf 13221601413)) (node (lf 22542605918217) (lf 7822320292945868685340) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 1117018059967332404) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 9371981942711529554020) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695879) (lf 116557292929064) (lf 8191246189211708604484) (lf 1695879)) (node (lf 11879702695) (lf 12214255656) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364884) (lf 7822320312737077985344) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986798647) (lf 882795695173042212) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237141) (lf 105562176667712) (lf 1237141) (lf 1237141)) (node (lf 136352328261814) (lf 11543150636) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 8412697192288196706376) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 6124994647185017716744) (lf 3162383) (lf 3162383))) (node (node (lf 1286289) (lf 1053962166686400523) (lf 1286289) (lf 1286289)) (node (lf 13624729795) (lf 9150611975841031946284) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012120989734) (lf 8412697198885266473044) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440961) (lf 8191020978444014092300) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 7305793448880598712356) (lf 79791760605864921497911300)) (node (lf 129204227498147) (lf 8265096193911231774748) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 8265042165009354391606) (lf 14027448523) (lf 14027448523)) (node (lf 1958065) (lf 1103489669972656136) (lf 1958065) (lf 1958065))) (node (node (lf 1187977) (lf 819749693805658123) (lf 1187977) (lf 1187977)) (node (lf 11215908654132681342992) (lf 954873077803057192) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120967255) (lf 139650862661696) (lf 8120967255) (lf 8120967255)) (node (lf 1007725) (lf 1103489672254357546) (lf 1007725) (lf 1007725))) (node (node (lf 10537361555) (lf 1053952273028038728) (lf 10537361555) (lf 10537361555)) (node (lf 1548445) (lf 9150404810258172526636) (lf 1548445) (lf 1548445)) (node (lf 1144037465621381278) (lf 9371981927318366765128) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326231) (lf 7674584199774221926408) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 1144050653854679160) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 12885426228) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040039) (lf 9150639019429028773972) (lf 2040039) (lf 2040039)) (node (lf 3342663) (lf 7305793435686459179020) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 8191029990041315360788) (lf 155653)) (node (lf 12013854883) (lf 10469310492) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276495052932) (lf 954873077803057204) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711983305) (lf 1035947767908483158) (lf 16711983305) (lf 16711983305))) (node (node (lf 1138699) (lf 3441021) (lf 8781541981979301953572) (lf 1138699)) (node (lf 15771984035) (lf 1035913683047989276) (lf 15771984035) (lf 15771984035)) (node (lf 14966972619) (lf 9371846809433940754486) (lf 14966972619) (lf 14966972619)) (node (lf 1712305) (lf 1103512759717183496) (lf 1712305) (lf 1712305))) (node (node (lf 14027202705) (lf 94563771711499) (lf 14027202705) (lf 14027202705)) (node (lf 12953460909) (lf 1035937872303685672) (lf 12953460909) (lf 12953460909)) (node (lf 8120967241) (lf 1008911876090413120) (lf 8120967241) (lf 8120967241)) (node (lf 2007277) (lf 1103490772168654896) (lf 2007277) (lf 2007277))) (node (node (lf 14698111123) (lf 14227767307) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956087) (lf 109962706092076) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321745) (lf 119860995244116) (lf 6510321745) (lf 6510321745)) (node (lf 3326235) (lf 7305658325498614562824) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204359) (lf 3490139) (lf 7453223278585886048278) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 900805692213329948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 16643981364) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469458690250) (lf 1144042956669141078) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 95118293082253) (lf 819740897712504843) (lf 7674737338654227218470) (lf 95118293082253)) (node (lf 103915460059301) (lf 9371999917527620468764) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206673) (lf 9150539923744552026166) (lf 15101206673) (lf 15101206673)) (node (lf 2007267) (lf 738671711003901972) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 125353386082356) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 1117009263874179112) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350171) (lf 9371972915721065496640) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204243271902) (lf 1103492972534120516) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14832345229) (lf 16643981323) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 136350985551916) (lf 17114325167) (lf 17114325167)) (node (lf 15369789635) (lf 126458467762266) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 909828288926007304) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 7305793443383040573466) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 8412535038512355262492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912455598217) (lf 139646433148980) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324327) (lf 8486529217773582450784) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 94567328481320) (lf 999906881764573252) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 109955995041832) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 9371954895824997842998) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 1103503964563554326) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 981884783653765174) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 1144037459110920232) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 8634031099575349706824) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 7674476113383164837896) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 125351037157387) (lf 12819095707) (lf 12819095707)) (node (lf 12953526449) (lf 1144008871808516140) (lf 12953526449) (lf 12953526449)) (node (lf 15369789605) (lf 136355146301546) (lf 15369789605) (lf 15369789605)) (node (lf 3473717) (lf 5682263784414951669772) (lf 3473717) (lf 3473717)))) (node (node (node (lf 73735) (lf 3359091) (lf 7674638258362913259556) (lf 73735)) (node (lf 1333091880732508168) (lf 9150485866255372320796) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1695823) (lf 1144042956669141044) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 9372063010803357253738) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 123154362794024) (lf 8191291226307494019142) (lf 1187857)) (node (lf 16040452267) (lf 1035927976698888232) (lf 16040452267) (lf 16040452267)) (node (lf 6376054855) (lf 8486403099391829803072) (lf 6376054855) (lf 6376054855)) (node (lf 17114783975) (lf 1103512761596231716) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416376969) (lf 1026926277485690944) (lf 12416376969) (lf 12416376969)) (node (lf 12819259563) (lf 1026915279751774252) (lf 12819259563) (lf 12819259563)) (node (lf 123710025195727) (lf 8412724213885960978504) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 7674521149379438624776) (lf 3326223) (lf 3326223))) (node (node (lf 15101075613) (lf 1035951068658057312) (lf 15101075613) (lf 15101075613)) (node (lf 8338874188302428700867) (lf 9150638997438796218412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781959) (lf 8412724220483030745172) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 7305604284502109274124) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 7231862348601457147924) (lf 286731)) (node (lf 8338730055520019054755) (lf 1116978477548240924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1026930672914726964) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030211084363) (lf 1026943867054456918) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 614411) (lf 3359103) (lf 828759099599880230) (lf 614411)) (node (lf 26941055131661) (lf 8412697168098940895260) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 123157516910646) (lf 16040845519) (lf 16040845519)) (node (lf 1007735) (lf 1103472078054785036) (lf 1007735) (lf 1007735))) (node (node (lf 5570207763) (lf 1116987274916986924) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 704552) (lf 1466419) (lf 1466419)) (node (lf 1549304248956272712) (lf 8265123235300205346880) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1941693) (lf 134702926594110) (lf 1941693) (lf 1941693))) (node (node (lf 1279038238836817932) (lf 14630469643) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732696719620923834398) (lf 8265042159511796252716) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321425) (lf 128657088397396) (lf 15101321425) (lf 15101321425)) (node (lf 3473693) (lf 828755799051681800) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3318163) (lf 7674593214670058078230) (lf 1335435)) (node (lf 125355869642914) (lf 1008892084880834588) (lf 125355869642914) (lf 125355869642914)) (node (lf 4899528713) (lf 1008922871206674484) (lf 4899528713) (lf 4899528713)) (node (lf 1071985919098699946) (lf 8634085152666482901082) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 774698310208405636) (lf 10470121500) (lf 7305793452179133595690) (lf 774698310208405636)) (node (lf 97318390243469) (lf 900814488306286632) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1026920777310191670) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 1103486372243030036) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465157) (lf 136348770959412) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307581975) (lf 125351037157416) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 13422477384) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 1103496271203270726) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 116554004594699) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 8265096202707324796972) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007331) (lf 125359358771296) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 7231979435594699227144) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 828753601907441700) (lf 4630814725)) (node (lf 127005875298467) (lf 105563585773596) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1117012562409111604) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 8634112177562782056544) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 100059182333963) (lf 1071965575314260038) (lf 1433745)) (node (lf 3154468903) (lf 119852807651368) (lf 3154468903) (lf 3154468903)) (node (lf 5704818709) (lf 9371972910223507357750) (lf 5704818709) (lf 5704818709)) (node (lf 8121147495) (lf 1103473179177041956) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044682629126) (lf 1035927979182309430) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 1144039658134208552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 1008916274136924232) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 6493920521460625080328) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 136348502523990) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 9150566939844758159404) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1008922871206690900) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 6493920523659648335884) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122439) (lf 3252619) (lf 891813892295540772) (lf 1122439)) (node (lf 10994466657705893576714) (lf 123155772080156) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 8043645207327418089526) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 1103463281693196296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473609) (lf 126450682626055) (lf 8781650092559614853200) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 900825483422728232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641470487) (lf 12885606464) (lf 52232641470487) (lf 52232641470487)) (node (lf 2039929) (lf 101166210834470) (lf 2039929) (lf 2039929))) (node (node (lf 1515657) (lf 109960223178824) (lf 1515657) (lf 1515657)) (node (lf 104466222563498) (lf 100067101294636) (lf 104466222563498) (lf 104466222563498)) (node (lf 140202833862815) (lf 9371954905720602493000) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277077) (lf 6125057697579801018376) (lf 3277077) (lf 3277077))) (node (node (lf 15101075601) (lf 1144037459110920203) (lf 15101075601) (lf 15101075601)) (node (lf 11953940559313576148996) (lf 100061329932340) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 127008828350631) (lf 8486529211176512684116) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293509) (lf 828752500785184780) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548899) (lf 3539285) (lf 7305658332095684329492) (lf 548899)) (node (lf 29140078338083) (lf 8264916049926136627228) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768159698950) (lf 1144024264971190324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176133265261412394) (lf 1144037459110920278) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1663115) (lf 3473791) (lf 882806693175001126) (lf 1663115)) (node (lf 11068262641749675245580) (lf 9150593952646429409308) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396644407632502259728) (lf 136351656640566) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007715) (lf 1103489670241091596) (lf 1007715) (lf 1007715))) (node (node (lf 10403094675) (lf 1105972) (lf 10403094675) (lf 10403094675)) (node (lf 1499315) (lf 15435874344) (lf 1499315) (lf 1499315)) (node (lf 52232909840411) (lf 9150566950839874437184) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 134704134553680) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279072873654419468) (lf 15033524320) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953575583) (lf 9371846803936382615596) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 15033172054) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 7231916385199915925512) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3514795) (lf 7305766419586253045782) (lf 1597603)) (node (lf 125355869642884) (lf 1116978477548339228) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436416009) (lf 1117009263874179124) (lf 5436416009) (lf 5436416009)) (node (lf 7315693613) (lf 8634103167064992415834) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 981870486713761803) (lf 1071957878195994672) (lf 253969)) (node (lf 130303739076749) (lf 981879282806915112) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586627) (lf 1144014369366655030) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 1103472078725873686) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 900819990092513334) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091763) (lf 139646433148968) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867162) (lf 126457259802696) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3252619) (lf 1103503968455868496) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 1026937272333533268) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 9150539918246993887276) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 139653010145376) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 7674728314962298044424) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 828755800930730020) (lf 13221568645)) (node (lf 1035927981531652230) (lf 8486367050803601473564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416439491) (lf 1053965465221333044) (lf 120410416439491) (lf 120410416439491)) (node (lf 110621361574202983892762670) (lf 9371999954911015813216) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695883) (lf 109960491499560) (lf 8781541996272953114686) (lf 1695883)) (node (lf 7449468967) (lf 136347495333928) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 9371999931821271629878) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 101166076616740) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671546515) (lf 12886007872) (lf 10671546515) (lf 10671546515)) (node (lf 136902151184567) (lf 819749693805723692) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008927827197329564) (lf 1117002666804428872) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195149) (lf 8191020976244990836744) (lf 3195149) (lf 3195149))) (node (node (lf 1581215) (lf 1008926169741606923) (lf 1581215) (lf 1581215)) (node (lf 13624713411) (lf 8634085127377715462188) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 1117009263874195540) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1071957877390688292) (lf 1122313)) (node (lf 11745468587) (lf 136349911810076) (lf 11745468587) (lf 11745468587)) (node (lf 6375989319) (lf 7822320307239519846454) (lf 6375989319) (lf 6375989319)) (node (lf 1958125) (lf 1103473177297993736) (lf 1958125) (lf 1958125))) (node (node (lf 1187981) (lf 139647037456424) (lf 1187981) (lf 1187981)) (node (lf 35737416605713) (lf 1035933474257109032) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167561) (lf 126456722931776) (lf 5839167561) (lf 5839167561)) (node (lf 1040507) (lf 1103492970520854566) (lf 1040507) (lf 1040507))) (node (node (lf 85232590831888008332066826) (lf 1026930675532202056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104465551409306) (lf 8264961094718503436332) (lf 104465551409306) (lf 104465551409306)) (node (lf 1008928926708908190) (lf 9371972920119112007752) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 7231862342004387381256) (lf 3227927) (lf 3227927))) (node (node (lf 2885984291) (lf 1144040758250029158) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 1116992771199516724) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 8634112170965712289876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 7453250294686092181516) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 8191246162823429537812) (lf 1204357)) (node (lf 55528894308389) (lf 9150359765465805717532) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177416278150) (lf 15033172020) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407411962059) (lf 1144039658134208598) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9887580933094851559428) (lf 109960223064075) (lf 999900283486847014) (lf 9887580933094851559428)) (node (lf 11068532859376786243596) (lf 9150611967044938924060) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448521) (lf 8265096208204882935862) (lf 14027448521) (lf 14027448521)) (node (lf 811059) (lf 1103503963892465676) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 5771788299) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 116554004594728) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357895706) (lf 9150593972437638709312) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388959) (lf 1103490773108179006) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 103914386186381) (lf 15704342539) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200686117023) (lf 123156845821996) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913024067) (lf 16643981398) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 8191147077034557440008) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 8191246163922941165590) (lf 1409359877)) (node (lf 56628540137507) (lf 100066027552796) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399367) (lf 125351037157428) (lf 14027399367) (lf 14027399367)) (node (lf 1941733) (lf 9371981937213971415130) (lf 1941733) (lf 1941733))) (node (node (lf 647179) (lf 1026906486276390940) (lf 891817192172601406) (lf 647179)) (node (lf 8707709976289488486540) (lf 1116987273641295912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 8412724203990356328502) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 1103489670912180246) (lf 958565) (lf 958565))) (node (node (lf 14295408787) (lf 954863182198259723) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 1117012562409111592) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 954873077937373256) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 6272523563778688778248) (lf 3318163) (lf 3318163))) (node (node (lf 1302679) (lf 1144030862041055243) (lf 1302679) (lf 1302679)) (node (lf 12953575601) (lf 1026915279752052780) (lf 12953575601) (lf 12953575601)) (node (lf 13134604253569890156580) (lf 139653278580836) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309873) (lf 8781541966586139164680) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 7010555471708161441828) (lf 11074183301)) (node (lf 26940786663433) (lf 900805693153017884) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576127045770) (lf 1144039658134208564) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 9150639028225121796196) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433759) (lf 116553870016523) (lf 8191291225207982391364) (lf 1433759)) (node (lf 12819243183) (lf 100061329932328) (lf 12819243183) (lf 12819243183)) (node (lf 1098995421161226388) (lf 900825484362317888) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986667575) (lf 1103490771363348516) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659209) (lf 105558888153099) (lf 10134659209) (lf 10134659209)) (node (lf 12819341483) (lf 954857684640104492) (lf 12819341483) (lf 12819341483)) (node (lf 69825498701911) (lf 8486484168583169130568) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 6493929528659879837704) (lf 3211535) (lf 3211535))) (node (node (lf 1581213) (lf 1053962168901124186) (lf 1581213) (lf 1581213)) (node (lf 14161600707) (lf 9371972904725949218860) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 8486484175180238897236) (lf 15504007367) (lf 15504007367)) (node (lf 3473729) (lf 8781316788803793485836) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 7674728330355460833316) (lf 9740205152082650513412)) (node (lf 15772000427) (lf 9150539909450900865052) (lf 15772000427) (lf 15772000427)) (node (lf 14027448519) (lf 8412616117599299239990) (lf 14027448519) (lf 14027448519)) (node (lf 16040730801) (lf 1103490769484300296) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456905) (lf 900814492534374444) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681310224) (lf 109956934729768) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120885321) (lf 954868679890862144) (lf 8120885321) (lf 8120885321)) (node (lf 1007709) (lf 1103496269324222506) (lf 1007709) (lf 1007709))) (node (node (lf 120407060603027) (lf 1053952273296474184) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 9371765739143089799212) (lf 12953559213) (lf 12953559213)) (node (lf 1144036915530023070) (lf 9150639012831959007304) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162395) (lf 8191093033839028895752) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 774704900767809564) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276696404162) (lf 105558888153140) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892553) (lf 9371999948313946046548) (lf 1892553) (lf 1892553)) (node (lf 3162443) (lf 7674737324360576057356) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 6125057704176870785044) (lf 286725)) (node (lf 15235080355) (lf 85767678656540) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276696404100) (lf 109956934729780) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2040009) (lf 1053962166686400598) (lf 2040009) (lf 2040009))) (node (node (lf 106507) (lf 3473789) (lf 8191264186018032074788) (lf 106507)) (node (lf 8633859947400709554314) (lf 1053928081825906716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 116560447045686) (lf 16040714443) (lf 16040714443)) (node (lf 130857723101360) (lf 1103463281961631756) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1204243) (lf 1008900880973791243) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 1053952271081603112) (lf 11879686289) (lf 11879686289)) (node (lf 1549291054145634376) (lf 1026926274868330560) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2007261) (lf 1103492971191943216) (lf 2007261) (lf 2007261))) (node (node (lf 8043492070650799079562) (lf 14228217940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956079) (lf 7822320301741961707564) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457348688) (lf 123159530176596) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375389) (lf 7674593206973476683784) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3539291) (lf 6494001593950499291158) (lf 1335431)) (node (lf 125905692565667) (lf 10469408796) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 17046683700) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690218) (lf 1144050653250650198) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 95118293049477) (lf 864776894657298443) (lf 8191246172719034187814) (lf 95118293049477)) (node (lf 95119232770189) (lf 94561490010152) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 9371900852629469298742) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007251) (lf 1103473178103300116) (lf 2007251) (lf 2007251))) (node (node (lf 29139004465171) (lf 125351036878859) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461588500) (lf 1144030862041055272) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 121510733439179) (lf 9371981922920320254016) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204243271870) (lf 1103496271069052996) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 103914386137229) (lf 16644137080) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325151) (lf 139649520484396) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 128657491050586) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 936849886690279432) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 8191246166121964421146) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 8486322014807327686684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 1008926169741606964) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 8634103170363527299168) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 9060122664) (lf 1071964475802632260) (lf 1187979)) (node (lf 3288719399) (lf 426024) (lf 3288719399) (lf 3288719399)) (node (lf 5704933397) (lf 8486529194683838267446) (lf 5704933397) (lf 5704933397)) (node (lf 2007253) (lf 1103472078994309146) (lf 2007253) (lf 2007253))) (node (node (lf 954848892909928580) (lf 1008906381149601846) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 1035953265466703912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 9150539933640156676168) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 5534689829625983565832) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 125353654517846) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118384) (lf 8265123224305089069100) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 139653681234026) (lf 15906676933) (lf 15906676933)) (node (lf 3506485) (lf 6051198665889813790732) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 3391859) (lf 8781442902787499622436) (lf 188423)) (node (lf 1333091880732491784) (lf 116558702215196) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465227) (lf 1144050653250650164) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994831) (lf 134700107522068) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1140957193) (lf 123151745089547) (lf 8781587036667273412678) (lf 1140957193)) (node (lf 12819226791) (lf 1053942375476805672) (lf 12819226791) (lf 12819226791)) (node (lf 6376054807) (lf 8633977051981774651456) (lf 6376054807) (lf 6376054807)) (node (lf 17114783927) (lf 1103478676869480486) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220745) (lf 13422878792) (lf 1220745) (lf 1220745)) (node (lf 12819259547) (lf 1116987273641361452) (lf 12819259547) (lf 12819259547)) (node (lf 140202833862875) (lf 8486511190180933402696) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178773) (lf 8191029983444245594120) (lf 3178773) (lf 3178773))) (node (node (lf 1581201) (lf 1035951068926492768) (lf 1581201) (lf 1581201)) (node (lf 1613893) (lf 9371999926323713490988) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 8634085149367948017748) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 7453178237092054122508) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3277139) (lf 7674584206371291693076) (lf 548875)) (node (lf 1351717) (lf 774704901304713244) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1035937872303685684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 1035951066443415638) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155211) (lf 3383707) (lf 7231916401692590342182) (lf 1155211)) (node (lf 24741897609229) (lf 9150566931048665137180) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 125356540198966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 1103475376589717516) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 105562444922932) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 14630469672) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 8412697187890150195264) (lf 1794139) (lf 1794139)) (node (lf 1810621) (lf 134703329247300) (lf 1810621) (lf 1810621))) (node (node (lf 1279072873654468628) (lf 14630871130) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 96114251527134608588390430) (lf 8412616112101741101100) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305041) (lf 136353669906516) (lf 15101305041) (lf 15101305041)) (node (lf 3490077) (lf 7231889363602151653384) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3342687) (lf 8191102048734865047574) (lf 1597579)) (node (lf 1026915284114751620) (lf 1026906483658752028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 1026937269984591924) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 9150593986731289870426) (lf 1941613) (lf 1941613))) (node (node (lf 774704907479523466) (lf 954848888546885643) (lf 855785096081817648) (lf 774704907479523466)) (node (lf 103915728511117) (lf 11543085096) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933443) (lf 1035927976699150390) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 1103489670777962516) (lf 2023603) (lf 2023603))) (node (node (lf 46731190509573) (lf 139647037456436) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544503578662) (lf 126450683002920) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 119860189937736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 1103503967784779846) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 116557561380948) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 8412670155297269645356) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 126458870415456) (lf 15772442819) (lf 15772442819)) (node (lf 3375405) (lf 7305766411889671651336) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 7231871364596804927524) (lf 9463472261)) (node (lf 819750800901554310) (lf 864776896133988380) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 1144034160575987764) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503516619794991923246) (lf 9150621011627589025888) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695889) (lf 105557411561483) (lf 7305793463174249873470) (lf 1695889)) (node (lf 4228243499) (lf 123151745187880) (lf 4228243499) (lf 4228243499)) (node (lf 51132995510293) (lf 8634112154473037873206) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 1103475378200330276) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044238822162438) (lf 1144014369970962486) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 1117021358502264872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1026930672914841672) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 7231790284410349322248) (lf 3293449) (lf 3293449))) (node (node (lf 1302685) (lf 136348770959446) (lf 1302685) (lf 1302685)) (node (lf 5570601027) (lf 9371927868729675431980) (lf 5570601027) (lf 5570601027)) (node (lf 61029808365607) (lf 1026937269984608340) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424567) (lf 828743704692031500) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3375481) (lf 909828290805055524) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 125354795368476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 8265006136212335362102) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452495) (lf 1103464381204840456) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957257) (lf 126453166161960) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 12885426216) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 119859653066816) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161204) (lf 1103486373450989606) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 101165137297544) (lf 981894679258415176) (lf 101165137297544) (lf 101165137297544)) (node (lf 104466222563482) (lf 7822239236948668891180) (lf 104466222563482) (lf 104466222563482)) (node (lf 140202699612367) (lf 8486529204579442917448) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293461) (lf 6272631650169745866760) (lf 3293461) (lf 3293461))) (node (node (lf 1008911880251736208) (lf 1117018061242564708) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 11953940565910645915652) (lf 981884780365135924) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135805726941383) (lf 8634103163766457532500) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342661) (lf 828753600296828940) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 7305703368091958116372) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 8412490002516081475612) (lf 55528894275619) (lf 55528894275619)) (node (lf 927851487757353094) (lf 14227767348) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288167125515646877738) (lf 1035953265466703958) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1155085) (lf 3506559) (lf 891813892429758502) (lf 1155085)) (node (lf 11068532859376786292772) (lf 9371954881531346681884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1513254010252492816) (lf 139650191573046) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1007699) (lf 1103490769752735756) (lf 1007699) (lf 1007699))) (node (node (lf 12013707411) (lf 425995) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 15704342568) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 8412724209487914467392) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529118) (lf 134705074077790) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10537361557) (lf 15301640203) (lf 10537361557) (lf 10537361557)) (node (lf 17114341567) (lf 116559775957036) (lf 17114341567) (lf 17114341567)) (node (lf 7181475939) (lf 15301640278) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 7305703361494888349704) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 8191210135125922136086) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1144000075715215388) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 1144030862041055284) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941739) (lf 9150612001129799385178) (lf 1941739) (lf 1941739))) (node (node (lf 647185) (lf 1008892084880637963) (lf 7305793455477668479024) (lf 647185)) (node (lf 6936768500368374268044) (lf 1008900880973791272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102157552558725185994768402) (lf 8265123229802647207990) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1108019663920054450) (lf 1103473178237517846) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10182981046450943836164) (lf 900819990360948790) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 1008926169741606952) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253801626) (lf 128656283091016) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260675) (lf 1103512764549021776) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 1026937269984591883) (lf 6375596055) (lf 6375596055)) (node (lf 21475369008) (lf 9371900847131911159852) (lf 21475369008) (lf 21475369008)) (node (lf 59930162274341) (lf 126459138850916) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178801) (lf 8191237149027105013768) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 7010528450110397169700) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 9150449837458353291292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 1117015860944044084) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943847) (lf 9372063005305799114848) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302663) (lf 1105960) (lf 8781650082664010203198) (lf 1302663)) (node (lf 7449600047) (lf 139646432870440) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 9372062982216054931510) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 1103486373316771876) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159251) (lf 12885426187) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 864785690750517292) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1144024264971305032) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8781316786604770230280) (lf 3244301) (lf 3244301))) (node (node (lf 1843359) (lf 1026940568519524363) (lf 1843359) (lf 1843359)) (node (lf 14161584323) (lf 9150593961442522431532) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 1144030862041071700) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375425) (lf 7453151215494289850380) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061023700435124228) (lf 3473785) (lf 7305766427282834440228) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 139648446742556) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 900819986804178998) (lf 7449731143) (lf 7449731143)) (node (lf 16040960177) (lf 1103478674856214536) (lf 16040960177) (lf 16040960177))) (node (node (lf 11879456909) (lf 139646432772107) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 1053947873035026472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120885333) (lf 128655746220096) (lf 8120885333) (lf 8120885333)) (node (lf 1007723) (lf 1103496269055787046) (lf 1007723) (lf 1007723))) (node (node (lf 10404368998033136959498) (lf 1035937874518523976) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581245) (lf 8412535047308448284716) (lf 1581245) (lf 1581245)) (node (lf 1144037465621479582) (lf 8634112164368642523208) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277079) (lf 7305649318299359805448) (lf 3277079) (lf 3277079))) (node (node (lf 3422855203) (lf 1117021359777448042) (lf 3422855203) (lf 3422855203)) (node (lf 125908377215173) (lf 1144014369366392884) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 9150621005030519259220) (lf 1892581) (lf 1892581)) (node (lf 3260743) (lf 828759097855049740) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 6125057705276382412822) (lf 1335429)) (node (lf 29140078338053) (lf 9371720694350722990108) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035941177349128326) (lf 15301640244) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962027) (lf 1053968763756265558) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9887652990688889487364) (lf 85770966990876) (lf 1071957877524906022) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 9371972895929856196636) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 8412670160794827784246) (lf 15101206735) (lf 15101206735)) (node (lf 679987) (lf 1103464382010146836) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 9328836660) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 1008922871206674472) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584816600607743361050) (lf 8486529200181396406336) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310388927) (lf 1103492972131467326) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506572230797) (lf 15704612970) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292335) (lf 125355869110316) (lf 12819292335) (lf 12819292335)) (node (lf 6913024035) (lf 17046683734) (lf 6913024035) (lf 6913024035)) (node (lf 3408169) (lf 855785093397463048) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 828753601236353050) (lf 2483101701)) (node (lf 56628540203047) (lf 7822239228152575868956) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 126450683002932) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941677) (lf 9150639022727563657306) (lf 1941677) (lf 1941677))) (node (node (lf 385031) (lf 1053928081825431563) (lf 936853188446388286) (lf 385031)) (node (lf 8707709974640019669132) (lf 1144008871808172072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 8486511180285328752694) (lf 14698569923) (lf 14698569923)) (node (lf 958549) (lf 1103490770423824406) (lf 958549) (lf 958549))) (node (node (lf 117108525670547) (lf 100064618528822) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 1026943867054456872) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869909) (lf 8043735289215570313288) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 6493884492663606050824) (lf 3326211) (lf 3326211))) (node (node (lf 1564831) (lf 119855827861590) (lf 1564831) (lf 1564831)) (node (lf 106115557171377) (lf 1035922479141011500) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076771388835266596) (lf 128658296356966) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 8191291192222633558024) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 7231916400593078714404) (lf 13221666949)) (node (lf 26940786647049) (lf 8265042150715703230492) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398212746) (lf 1117019159478976564) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17114718439) (lf 9371999957110039068772) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695903) (lf 9060401192) (lf 8781650085962545086532) (lf 1695903)) (node (lf 16040468655) (lf 981884780365135912) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 8043681241621995257920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114800375) (lf 1103492970386636836) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416376981) (lf 981890277923356683) (lf 12416376981) (lf 12416376981)) (node (lf 12819341467) (lf 94563771777068) (lf 12819341467) (lf 12819341467)) (node (lf 53332690001951) (lf 8634058121173113978952) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244303) (lf 828744803935240200) (lf 3244303) (lf 3244303))) (node (node (lf 1843357) (lf 1144034161180262490) (lf 1843357) (lf 1843357)) (node (lf 15235342531) (lf 8634112148975479734316) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 8634058127770183745620) (lf 15504007335) (lf 15504007335)) (node (lf 3506497) (lf 6125012663782550487052) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205152083120300038) (lf 3375485) (lf 8191237164420267802660) (lf 9740205152083120300038)) (node (lf 11745452195) (lf 981870486714236956) (lf 11745452195) (lf 11745452195)) (node (lf 14966989007) (lf 8486403093894271664182) (lf 14966989007) (lf 14966989007)) (node (lf 1941713) (lf 1103492968507588616) (lf 1941713) (lf 1941713))) (node (node (lf 14026940553) (lf 900814492802809900) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 981894675969933352) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510256201) (lf 8043735284817523802176) (lf 6510256201) (lf 6510256201)) (node (lf 958557) (lf 134702523875376) (lf 958557) (lf 958557))) (node (node (lf 14698127515) (lf 1117002667811340360) (lf 14698127515) (lf 14698127515)) (node (lf 12953559197) (lf 105564659515436) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 9371999941716876279880) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 8781388844198808289288) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 85765396955164) (lf 12013838499) (lf 12013838499)) (node (lf 954873085387358340) (lf 981890277923356724) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16711999689) (lf 9372062998708729348180) (lf 16711999689) (lf 16711999689)) (node (lf 3195211) (lf 8191246158425383026700) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p42060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ce16691b2a4bf041492c525d900e126a92dc7f30fff21f43ff525981260b64071475b80ca03143ad887b0e8e01ec0038234a4af0c1c07151d780c210023fac0c523ae05323afc0c50eb61d7c43d886d0e8e1fd403c8009081d118e04a8462a237446c24d525580e20b6c071525388621252927c1b10112493a91bc065246d1e6e196879aa4a312342be524f821e493619691f6a4971b74881445f88f6117a91fd23f08c5492601d809ea48f0d440b183488ec703143b1882d10be194a921c46700ca0f44921524580ca490e2158410a48303148c9875aa47748ec062523f8052038a91ec095090e117a91dc75f0e9601ea91cc5e9083948de00480788ecb1d9406252358bee08c2919c60f08a548c63a5880a8e6b019439a522f8eb6031211ac2350485219e44188670d4148b616382fca3c3019412d803f00ed1eee3a587baa3831c54329479b80ca4784416879b0482004400391c0a3c301943a7877923c148ae3ba87808f5720b43d547e990da1fa2914c1fd05791fee3ea87faa44f0164153922583fa08aa3aec75d0189488e07b830aa44307ec8e6521f80ca039c04d8079243b1d2c3ab521b821e052a90cc53d0962156428d52178ab2392a8d6c071235909b6045826c8f431e84902c6bb24091e863d08876a42b0bcc1db5213901a1f543ac441780e611f41e98416a42321cc3ed520f85b6093a906c6ef24171c0c438888311011e8643187a104c148263e2920790c61e828d8c0c5236201e28d6c2db2359481636586eea407224440fc883103d21ce43a8872a4031d8c06248119106204238dc6d50aba1c6a8ffc59522012236447888d23311da63b4887d0e9147f624080e2a3f712342bc47a590f61e928eec6bb0da247728fcc86d0f2d1d2e436874aa3e301a412e91f0a3ef019c06291d702a547d604a845ea3e71b048eec321232e1bba056c08f01591d563aa91dd05f147c601e8076a3df21f43aa47b78f6e0be2881c6a10e06440c43247458e8a1c6a8f2c6bb0e8a46628dcc5bb0d4246e441b47a790fa1e9a8eac06923c91e56074829105f11d06027805103551cf63fd80c50e821d92397c7950f361cbc39e87470ff247528f6c75f01891cd6062875b0ebe1cbc39a87470fea47568ea807aa3d70f2c06284110ebe47a643687f4a3cf1e6c41687f8a3cb07e412151e387a213c420a51e180ee00140a551df80a644928eec87d0f71476e04a91d988f6038a39cc73901891dd64368774a3af1dd4436875e8e731ce43b047bd8e7a1ef28eac00908211dc643d8770a3a717f404151d180ee473e06291b1a3621d1a8e6c2e700e20ce41274777843a383239cc7390eee052a8e5c08f015546f68de8794a39306bc0a551c790f61e523bfc87d0efd471643d87f0a387032c18547998eee21743cc51c1829601dc8dfc771237b21ec3a351bb90fa1da28dcc88f10c946de39e879aa36b2244427c883109d08d63cd80c50e7a1d8a116c22d003e08d28d9c1f904811ede06287b7236321ec3ad51af80e20b9c8d6c1fb049d46ae03882e703f609428d4c07307a6106a8d3c021006a08aa88ac0552229469636987190e8b22343a2887f90fe1c0a8d1c4890af943ee36590faa343197c393519f840a081c35b519d8dbe466e36183590de546663659180a32f21c43e0c8830f811d0e43987430fb60ec28cac2ef0761464e3978807092d4646371918f8d860d5c379518d8dc61b0c1aa86f2a31744cc01b518983fa016411751878dae1c6a8c2c7d70f97223c3e551838c6e1c428c0c6f50e3545fe27d8bbc8f871f0c1d987430fb545f6446888f0f7d45ee19191358e0644d43e15179861e45de11d832e90d321a4350481d903a223c3c351758dbe1c9a8b9c88f103945c640e888f10dd45be080830aa2db1a84410887510d145ae1b7837106360a1a8b0d1610d6d45a63c5916790ea1f0a8b2c3090606038a8b1c6750e21458601880330b65457e10582e5050d45761bf8710a2b70b8414351598dae0e141975157803a00cc1ff515583fe07f41b9515386de0dcc8a8c09303fa0b8c143514f891244a28a6c39706dd44661ed9118a297025424183db08c545261bc8372a28f032c0678574a28b12240e58574a2870df4388514180e6105a000c009000a0004234842909d6103c0a6913f8fee44f642e87768bcb10642ee85e50d6d44ee06a80db006d44e635e85c1226f1c0c41d913590ea2212899c1ff04021ada898c0730906105a897c6df0ae544b624680e2a25711fc8945005a00a13ac80e5129838215d2893c0c901ae07ba892c06d0892020a891c6c30dbe1bca890c0dd03dd447e03680fd0105447603684470105446e3f8887b100d446604a848308b5445e2c787108b131624388510d812a0f54886457788fa01cc21b83d3083115ce2bb80df0ae5445603680ff088a020a889c1c12223163423f8578a21f01b423e843f0831443623d845aa21711f421f8416a2131c0c1d8888111061f62883c519220b1c0c40e9103911e21fa880c6bb0dde16ec87fc8711073220c41c50fd8a7a146a87dc6ef0e3221bc87cc88f111943de0908186a1af12ec25e8036a143435c86985d3214143d610182e104ad341629e86f90ab212c428c4ce19a0a13ec27e8ce09a0b33742828d04a1e743cc63b8505195543ce27d84fd18f543c66858d1d09f233a2877c23b04c1) (q (ReplayFast.packedGroup 6 0x11f420c42b1856202b2990c4e702994c7e3318724a63b0b7408083bd06154c6e8aa8230a63307cc8f091bd04814c5e89a8324a62b01bc0e480e2877f0efc38852d7807610c496b5313886a4c4603c8751101a126a987d18507614c360c5809ca61719ac39252e38c6e4b8a984c637260f196431452f5875a0dec97a53058a7a203a981c2df061549f6037927ca5af4b5c03c46838d061c42980c5950b7d4bfe07084a6a5fb16340f752fb80ae472a978c0f700b24bc297cc2af25894bde1d692f5862a0dca979c3810c7e0afa1cac39501c549be16e81cd24dd4bc615680aca25b073489652ef8796103a976c65b01c54bae0898158a5d301841ff52e78912107a896c2eb22594b96244841ca5c7168c31552e18c6e18aa96fc3d325bb12248a052dba20a341296cc77d02e94b5e3a491ef0139449607f9124a5ab12ac95152d3887a4502968c47d22814b3e19087c10fb20ec2966c5e1083d4b2e0a692c9a27a1cda963c47d094d4b1633f8710834f069c38841a981f206a48e552c38c0208b2960c3d322814afe1e983fea57b00d420052bb8d861c4295cc14d0ee21d9a95bc4f102a54ad62668136a5671db439b52b187a6107a957c02704554ab62e6841ea55701648e552a9a26608ca953c74b00f54a9624583d308314706076843523814a8e39f87bea5430f2c208529f88fa107a94ec04f23950aee31d82b8856f0aec38682b6a4e70f4c21c84028567016407a82b3034602a2938c7230af5494e39182eb0759493e89b85bea49303d4056524581f202b2919c3d3080548be31d82bca43f1c0c8f3c7e1076547960d181a50e21478e1ec83d70d6d474e0d98834856b016415a80aca38311b424b51878f961efa1a7c103094d02ae02b81a101550d1e1a386af069d43f68f38410a1f711e48e0423580d208d23a2c6f50e89179603985e48e7b11bc39e472f80d61cba878c0ef24a5223e046923291170b4c927488988e2478a443c6f523c92216043921e91071bd487d487d99c243c243dc06d23a521d6039927290db01cc938486b88d24912434c0872491218e02e822a90c31bd48c3407b80ca01ea03bc06500ed01f6032807c80f3019403c407f80ca01fa30cc6f70c31185637b86148c2f1bdc30b46138dee184a308c6f70c21148637c85208a3b1be428e45198df214622dec6bd0b7916fe35e85be82e702240b9424180d2090204fc087013d028604380a084df022c1374175811205d20bbc08902ed104603584108137021c04d4451811a1142207c06b081d10560358414882701ac209424780d2091a121c06904850916034824482a7019c0a9414d80ce05320a7c067029d054603381508297019c0a5444f811a113a04ec08701390c96360832486471b0419143278d820c9a268c6bf09a10c86360832084e3022c1384453811a114a377c6bb0ddd1c5e37a87168a3f1be428f451b8df2146a42fc6f921f91c6637a87188b831af42e045b98d7a16e22ddc6bd0b75217643a8868908f21d442347cf90ea1f3a41dc87510752166441886a8f63220c3d8478991061e22399c86d0e651dae436876a906b21ec917472d90f61cb23fec87b10b11f8e43d87fc8fc31f8c3f047c98fc61f223dac7e30f691e8e3f187a28f231f8c3c84833906a20ca412c8351049204e41a88128f1f20d43c7485390c6214a424c863109120f6431883c8e7f223c39f484d911e2132421c88f10851f563ea8860905f1f54417481b8faa206a406c7d510191fbe3ea87ee905b20b442f4793905a1e4a25bc85d096d20ae42e882a9033217440c473190fa1cc23f3c87d0fcd1c0e445870291032224381486b91021c0a432c8870e05203e44287028d4321ac350473f90ca1a8225bc80f096d005e39f80168e771cec00b47378e6e005a399c733002d1cc639880168e5b1cb400b529b83620b3c1c551b380d246ca8e4c10f00ce472291cc47d2471483e038920ea4331be490c471b8dea1c6a8afc09322bd456e049915aa21701cc885445b812a116a058c08f0161093e038824e88bb025422e4461812a118212bc07104ad094e038825284a301c4128425580e20952143c093050d136e36384da883301cc20c415980de0562054c08f015102be04780ae8b971b142e544e18d8e138226ec6c709b9136636384d889bf1b1c26f408380da020a379c6c30de543de04890f6830f02440c3441b80e6106a20ec073083944c61ed9130a23f014c88f51df81fe477a87ac07121e94a662d283e4a52f16bc01b47b390c61eca8f8c0ed23e14a561be82b8a527096417c521b836201a4196921aa257163489540ab811e03d4055441f80e6107a948c1c10af94a3e0e0857aa51b196439547d3905a1f4a3e8c70f078d1e5e3cb886d0fa14a2e2ae8bb8900b1f54402477d90f61df2944c03308094a1e04881c724dd4a1608a8036a507087488052818c0e0d6a93fc1fb05d249a60389268a4fb06f4071527b806a101293cc1570245464e06580cf0af91fc68c987f0a4ef0b94339527580da014c04145138a2e144c881476188fe1a1a062c761018905960b28350a4e711040415271820a11f4071526f820a49b623f80e28edb21743b6526b85120be2934c5e304a1499e04591f6a4cb47143a3473d80ca023439e9242a4c71f8c3f083b6a4c31dfc3f9445f812a117a91cc071087a48e2919c3d12465) (ReplayFast.packedGroup 6 0x25b2a7ac9c9127e08ec46f54f381b6035c37994f18dbe15eaa77c2470f32054aa76c38510c253ae1d894e98fc22262a73c38322e9539614f830aa9c715d439454e18a9a1c42a6fc07100de0e8c18a8350a9bb097412d905aa9b724d4a6cc23b12ed535e039806d1f46535612e90b0a9a700640138230a9a3180411854cf81b6032425354cd8a52116aa19c7092865532e3a687f7085648dc20754c9858e08d2397c72f0485531e35886b50419531614394c3862a53061bc836ea97f0f2c212840ea97b2a0c27d8a90a97707cca5cc2d5048552de2a984d8a96b1254953d2a7101552ce233844f07d61fa440054b1a2761062a57c48b083152b62f49416a9570f5422d54a98dce1c9a401c4510c9e20b440154a78a2a05daa52c1af021e054aa51c067036e4802a50c0f5033202a2a4fc3e30d6d52762979118a9370b341235499823a0562a4bc0f30105524ea49879ca92b09bc3d694938faa193aa1fd43f0c9d52461fd805d0b95523e35b948d890e18741f1845ca917113429b548990ca214c30853c186ee4f02a43c07104a200b4071548590e220e42dc481d903a0642a41c3770e21520632f947f8dca1c92a3ec4db09c212ec200547ba88e0c8aa3cc69d064951de1f494758b2e16e2a39c6e707321ca2a38c6930ddd51be0df93dea8db14f42ad8518a5130074944429d8c6a086c179829ca8d70e141d9546980b602c2a33d08b2132183c84f5465901e459c1905327a64e01eaa31c5570b0d518604a80930d564b82a2fc221052d517636d859b2205516e1c191a18dca4682a2cc2911fe5515e10d85c0a8ab165435e9102a60f18dc98354538aea1caaa28c6430e3150ee2a4943aa89f15044c7544d811e006c049802d04620afaa25c08f01260af415b8641285151262dd9447907a1f12a18c37d011e024c1829430a88b0c3c1915443828206aaa20c125035550fe41692008327064c381543d8b2e16eaa1dc0950122159c29b499f812a024c3198635133d50e604a80910a9650da40ac7c9102950de25c8538a86b006c016822aa8674d2415f54318c7e0af2a17c865107a16e2a16c1630fa150ae15f9429803600b41185379a6f2184a4cfc99f25c62662983c09501264c1aa11c7c92845509e2ad851aa43b00ec03c921d10d1261e4ca8501130d509632c8686a84721e4377542185c2080c128541f85b6505a8d2c6f50c6619148d2541d8412082c35b541b8d6e082c1b9541981160b14900541783f60942a0ad2450702472aa09c46f07a2105492d8452a82301a40f9872ca81f04041e2830aa81b11cc1e885d30829502e2e98412a813043c3fa5407811a11c441a540581da03bc83254038da61c62a00c10127ff06fc07153fd82024fee0e080e2a7f3122c20e53f785b20a1c9fac6370c492236446886ea7e7165c88050ffa1fe1bba9f8c5970b7d4fbe9ef80e301220dca9a1d343081d480e901851aa7db116c31653eb820603d47ec53e9807602729f3c515089d4f96307845082e706bc0878172a7c70b7418553e181de119c3fa52b580964ad2328c60f0ca14f7e04982e301c51da621984cd0ed201e29eec109021e3f123b4c769026d4f6e31f80aca7b3162c0d281eea7af1cc43a453d58fb20eca3fac0670fe94f4e084818b245706bc0b9922b02994f4603085c904614f3e0308036a79b07d4147826ca79716ac37486b6a7930b140fa828b04dd4f1e0e1811b02b14ec624193b0a78b0e0c134836ca787459c3ed53c187220c541b653bf8476424a9dec5950b754eee4218836a37316548dc53b98a9e1c429dbc54f09b14ed617183aca76712e426c53b187b610620c9c79103254ebe41d8850a75b18f438853ab8d86101e1c0863f0e210ff61fe8021080d4ea618787c906414e9e2a584b909b54e963189364a7471a742dc45218ac214829d0c4b909bd185643f884d0c294e7e1fb84e0a73b0c3c1c28330a737219442986168f5f21343d7539984fa45229cbc5a30c494e563548710a7270e0c1b753918a9a4e329c7c3e709b14e360bf8534a717156c28e53898b4e169401b53618a8a4d829c3c4b90a65495e1809256a70b0de4388535b8a7e4d6a9c1c6650cc6074a9c0c66501c54dfe90883b283a7078c0e980e2a6fb050426d537b8262064a9bcc85310c94dde1c183b2a6eb09f4313537384fa0db29b8c39726d54dbe1828686a6db0e0c9b5c6590e4d4da6172936783fa0a1a9b2c08d01164d729b1c72106dd4d86044808703214d7e23f84a501c54d762cb8616a6b712b428f535980d21fe48f491b723da00341215357811e03d40715355803a08aa350c5d710921a829a9c05b23954bf608192fca6a347bc3f9534f8822499403d452d891206ec99e852d03c615d29a6c1c1020649b29a5c06709e2222489f8152a6931b1411853478b521892999c0e926654d16020842708224d0e9328078a68310b421990b6a67f00748e5533d8a5a43da99dc0fd223b015488e5339836a0cb40a553378b9210142a584daa66b03ac999c047013d4cc63a3807aa52f016c05646778cee1c42875c5b1252d438e23f857aa1c3438c235847521c1438e875846921c517be01981170232107c2f5c5eb0bde1ada997c7130af94cb612d91b2a657154c388532987be0f7435b5327a37a090a90dc32d24361e641205325834a472a812c16320490f0e1e18710a647))) (q (ReplayFast.packedGroup 6 0x49428185c701ae032403680250032077c0c38f6b27a6472c7a2450991ca0aa4275812500e201bc7a7857f0b1e16340f581df12b622c428489cd0a0626ac26d86ad0d6a1e4c1d9838306a21ca449f838513a11e4e3ed88730dde481436689d129022722284c4eb02120494376891b11be04c44d5850909c2205c3b88f550d0a534c7c442258f260892822c06d11ca049480ec06f02dd3d560db84f102990aa680e8f55055140e6159910c9eab3d542108029003210042e492b911ad407615488e500e6535c33f8f5500e64d04a9380730842036c064807100de10cc81c90a3021247c43a38771094e01cc037903900e2428c99c90cf222e16341af90db208a06cc9904f558d0a1084039802900324074a6b84010b9254347aa54d7886a10cc86c547d8d62189a9a4c1b52a294ae6a99807329fe4abe12d90609ed301cc00c802726923b7215ac019255d0aa6039806d11ca3e8c15482b49ec7022c0fc87309eaf1c4c1d642b580da01cc210802900320ad426284cd07fe3eca15ac06d00e6049406b80250b8e3d5c7a182b51ed206640c342b580da01cc09285c71eae3d0c0648019239601b4039806f1ec604240d7814d0ee646ec7ab8f43031204dc0248f7701920ad403680731cfa47927abc06d00e601bc7b181091eae3da40d792b92a753d5e021806d00e601bc7b1810900e23e1406c80d7004a061c0c481370ece1dac3b88757267205347d780b506d2026c7c88289051a503c7cb45c7a74e26aa154c8e500da01cc092842100520064a6b952f1f7213d42178fb30b8e51f47d782a91ed23d5c159d3a707fd0aa6036807300de3d8c08480711f0a4ce43b991bb2a421e9c16980c9003254ec7a182b301520aa47bb82891f2207cc136553b8086062c09b552180da01cc0378f63021206240d1813700863d0aa3ec06d00e60d7c7b4806d00e601bc7b18109019200641bc80ad1e86010c0c58173026e1dac3c045c7aa6e01cc0368e7d024a006438895210b8e51f2a9bc0290032153c1ff552fa9ae01b4039806f1ec616342738fbaa9af01b4039806f1ec6139c80dc4f909fa25c44f450178522027a417c563105e1dea80ac1f30481400e0cc91ca9eaf035c0128f5386f6061a7a8c7c9064d3d1e7a38fa3086643027a3c42d084a3e82472c8e52a5e05a47a948e59e8e10b47ab807300e223940b4901491cb3d5c039806f11ca05a480148e5a0363d5c03988e502d2405a472cf4704ba3d4447251978dde465c19154cf81da097416388350fea1d1c00280769eaf3d1c80d807311ca01c4037842d2062425ca6b8f5189ce237a7a3c8e5084201cc0368f471f4613942128fa100e201b47c080731f4600a400c8679080254dc7d54f4f8842533a7a3c16911ca1084039806f00da3d447a384f1084a3d3c03680711e9601cc7a88029003219e42008f572a6f17dca9b553993821414a79c9cd06ae53ca80dd5390d0a3d4e0398f53085a10d480d4f5380e601b47a98f50aa731a140b4952eaa6f174c4e4552f80e654bca9ac42d086a4322a93c4331e452396a93842d11c954c60fc8234a06718d41108327288e1702472c8e52a4e01cc819843502d243228eac2cd23a940ce81988e50b1a54c298cc25b263154ce177825d29fd54c603981692195549e472952702d254ba446c88d240954be039806d2a5b3e8c2148fa6aa4f2394819858d2a4d54ae7ca84251f2d532612c94c8aa53508ca22552780da05a47d4552582fe548e18a836ea9bf1b9ca6f5521805200641ff55098d260c8a819d50912e227a427e89c0a03b01cc038903321493d5621a908091cb3d5403988e5203601cc03684351ea123960398f55203a1634a848f5500da01cc7a88071202a1a1480b825d11c93d562168f549ea710a47a94f5580da3d540378f472a1210a42758f530b1a2702a8fc7f723d244f48f6800b029954262bf9508aa3b1f149038262aa371c4c2bd55198b2e18c42dd55178b2a16e2a8ac2d30f35544e3e08326aa2300ec8e8550f884e430aa69c5c929a5543612d88d6a75b1b149d6550b8d961c5aa84c9710a0a13e44e6525ba4b6113aa81c0db0052540aa83c3d1089d50260d794089f3b1f041904f8980e201b47c48f7d04b23e72a82c2210c6a1702a81c63708b954069a88fa2a9eb0054003934ea8af010403c83ed0fce1d224b5c63528ad22a64b581311151536629e8744a6a310ac21890c0a59f4d4404e502f8c821c4211fd1e10e8e08fc41a4971a9ea46443038970a05b0c3c967497192e240b4039806d0052006430094d9085210d421784011f6525c6817860712e1407e275901ea68b0f2c9a2502f8c0e40baa7fc07300e201b47c290a7a0a2097c848502fa05a40cc06d80d700e601c44b5902f212e53fc853502f81b6035c038806f12da13ac814902f29ff15d4a7bc169274d40ce039807100da10a421a8f84a05b40cc1ab94f5128e036c0648607094e01cc038806f00da3e1c81694f7214925c6a7f897109ea2702a7fc4f309fe25b2a7cd2a3064153d647294f929b713e446f4947a9b617ec4a384f929e9536e2fd860729b553f6a23832093cb1eec17c4947928e08ec4f254f181b6035ca7854d9926a17eca6c54fb8fce0faaa7cc60711a553ce46f893f047617ec4e4503380da53cc7d494f3206553de21684eb12d940ce0378073219640cc21684eb0c0e) (q (ReplayFast.packedGroup 6 0xdab15c6c7270958a632295caac4f1b542b08744abc7578c6945625827a49e2ad9d6152b65588e06f83acac4321c440f9620a50b025426c84db07aa4a12b10cd131a0a3422b0fc55d1c05587627d8e1cac370f5426c561986fa4aeab0bc851107651d2b0ac6bb0d7a316ab09c50509fa3842b08c2a91305583e154897e925724acb07956f055225cab07c2a912f524ae35d86c112555836255885cac170c3c19255f7805257dab04c4fb1b9d581e134956eac0b13dc706535d8c624d72b01c4f31c35580634f8320abff1b5c1c28718abfb1b4437755fb839e038aafcc3e728e957de06d8462abeb209444b8716abe7495c34355f18dee166c36688672bb557be882935aab2b565444955ed89ee140c6a955eb8a02140c6b455e98a02579e27b8e10aba70c3c9519444ab331b4c32295a32ba6214c1c19598aba712b437b859b0da6568c428885510ba209418695d326b557961a581c38386046c0c355e387060e8c66995e18f865112aefc6f52b11577627b8a86abb721c437755d99cca38fc37a95ceabaf1b2caa0d54110a1575642c880f10e2459ca84d5090ddd574e0b894c0aba304c419355cfa20a5712ae5c5612b95573636186b729821b8c1d655cb881a43a2ae4c7bf064134f627d85051a79571ea898870ab8b12b4a365171895a51b43659170ab871584a7655c18dbe4c7aadfd5ad263d56f63228882ab77158470755b98ab622329e1d44527860eda850c385214156de39486af298156d61d395aeab030edc90886ee9a07346cac08d02ab6755bc6288c5b09f630f2ad8c021046145c68b886eeab5f1ca4ad6c6a30e2156ae2438686ab530c3ca2e55a7875a05a41a655a5881a1752ad1c59b0c8a1862ad0c1fd0b95567e3678c44ab3b14d43539384ab3713fc2798d5298cb1f241914c4198ca1c6c6205599912a1c62acbc2290b9556564399204ab271c0c9cd87c90d3a0c8aac8c30f10ba2142ac7c6bb0d7e30d2ac6c1bb01c5562e8b39444ab132164ac3c8712409561637b86c12ade203c9cd8de51522459c34e813106454e6e37b939a92230aa4488558389fe1404532558189fe14046be557f8d9644028b4d169064d55f635e956e8f4308ec3d0557b8dbe1ca2abcc115028d355627f850109e63552abbc68705ca17dc3395575837607baab9c2750306038aab7c6f70c6255baab8c69f064555be2cb939a83271afc0988192aadb14042798c428c2b1bdc30a556b89fe140460955698dea1bdc63254f581de52d2401c47310054cde0309336a8671c14a1954cb81de532aa59c3cd29654d2e0db934aa4370b4c90d45ef891617ba39ec0ef0e79405e08094f49ecb18ec7b24045808a405a7b1c0691ec5529e0d994a6a8ef18c4a3b53db81f24f6aa05c4772815559e075809ca7b307049ec540185ba5002915c10f245514862588520a71714f49c552d781d64b5aab2c2cf04d9223e237888e911301ac444488580762212441c6bb1105555e2a69556aa7f152ca9f54ff840a53fa95cc0612571406e233901a941f071c50748c7838e231a9f8c63127e1525e1c28860a4a70734929541581f2505297ec1c125f90ac607c82b0a64b03d4992487581fa21d2434c0e710d145361bb914ca72f18e49cb4f618bbe3d8299ec04f292d457e0e3933c8353015c0d4461f8c3e457aab1d54d2abe02b2ab0d1f508ba12e41ea84dea71b47d422e83e12719557e00f80212abb0a1c070845caab71c2c392872b0d5a0da429a55598ba61cbaaabc17f0a6d5556386870b2aa705fcaa8c5350d6a0dcaaa7c70b0b21553606680cf050e00d422e47af8f5e245a831c48d1f330b940714f799f323de412e90629f33096412d8f98aa97050426f55498dea2192aa3c6af06d95516110829aaa870494193554190e61bbaa9fc17f214d4d960fd824e8f5f18f44cb863f0c5e021c04589010c6e08844ce829b0f5e4d92a9ec315069154ee38584d90d5a1bcaa9cc83b0b7554ce28f84b1123954be10d88c8aa4f0e64a545521843618d49de550d85b609529a1c031003a08c23afc75f0006003c9a154ff866e094aa7ac3c503dd53ce0fd8252a9b71ad41a651bfa37e01e2a6bc0f9015d1cbea7a872ea9a712340e687230af1526e0fc949aa99301740a354b98a7e151c53554858a9e136a8a9c373053e454a9e9cc0d1a8604c4530533987d22be2990c1f305a6090294ec0f325394ae614f92af8b92456e0fe822ea14f12e429a50458b5a00da80dc3cd089d3e262f094ae9ed7080c8ad4a2fa14e09749574a0f890a14bc2bc49fd93fa28bc507821d142d28be10c821b145d27f64fe8a09044227fa203c551080d07260e483ac9ecb09f415c4f618d561a94358919f1eaf0b6c12840a980b602a24e0c6cd0b2a521437749b3938226cc27d89aa9383140427b89c09e9f0c3c8814f458b2a1bbc438883910ce1bec2dc45098ba652e2154c50905524114216806f00da01c47ad8429084a3d947b086851eba3d142c68f6709ca534c7ac825911bd3d16a9c84e52035256e3a38076928f108c7df48e583e653223aac755202d236e8db8242918f14bc0c3489f8456172a3c9c65307723d5a2e3c8db113e04c44634509855210b4154807100da10a427585091f0e171c4e08505208a27044e68357128e536a2e3c2a9085201b428480711f0e13ac82294f3055210a428488e509d6) (ReplayFast.packedGroup 6 0x9a422696492b0a3712b25d54d2c96117401a83e1050e0b6417286870c0e129c2a492bb06c614d2b25c0e12c8f0c2cad55585831209a4226964b2c8e1524ac2564784d21134b2892bb06c614d4b2383e12b99594635f956f1b75592e2bf82692c8f113435f956f2ca95676226819304d25574105850103121afcb28959d0a92592aacec50309ee1afc134844d2b3a55bcac285910942353aac2d6832b09575e35f844d0a6a0f84b2595cdad361172aaec03100665572105d55f041600d444fc3e307aa227a105c45d2276082c0fe95b58b96180c1ff55af855224d20c9c1930a760de4b2395d72b5e56d49c283a50d4e14d41b495cd2cf359e4533968b8a8a361ab3cc5430a8e29b2aebd64706f2064c29d92bb089a575cb45968d1b1a363c6758a6706f21c042a28d871b2259e435486c506da36241c18597240a21c443c884f0fc218441d8864305de1a1c15c82bd094a4aaaaebd6470326113413483790a764aecb468d8d1b1e299c2a28d871b2259e43628d892bae4d72b46c3790a764aec2a3968994ea186627b8a6883270de404a96470c32064c95d852906e20dcc18d83152d125a34ae0845d0052008492b94d105715a36b46968b07595a2606580df08ba00848e594d1057d064e0c983792c8e1864b4696892a8e0e9cae696851b1d29e627d8a78ad13064c6c68193182e363c36096852cf21b1437b8d911b1218c4ac456859b0e5a0627d8d82abc70e1490f4a43a88e0c9241fc83f10821f2440996850649064e1bc96470c325a34b4495472cca0e9cae681931486578c09895e91545578eaf495e294875a04631419386f21864b23968d2d12551c1d395cd2cca064c5218a570a022942521c3790c32591cb4696892a8e0e9cae681930706597404a96910dee1afcabb8a270e061f843e48a7507620bbc15c820f06420c3c2808a42ab9b02542a495bf2b99064eb44861903255a4636293850a520dcc357931f2b9b1174014925726ae0af20c9c3792a8e0e9cb32809503261b149c2852906e60c3435786b3263e117401483d524ae172c15e820f012e59d409883250f8e1e3c0ca4193ab9a14040c956898c325a24b489696ad3711ec2c85697ac8e0de4b46969b0a9259e4aa886a903060db4b4b8dc4ad37579c7295691ad120de4b2386192d165a4452686f706f229b4b3c86a90d8a0db4abb83830d7e487ab4ac63119e55a4637b83792c8e186435f968d2d221524b3c95510d521b140b8818306da5a5409896972b6e1c0cb4cc791031d5a5e27b85030b2211ec25084a512da4fbab4acc2509ee140c2c884a1180d5a4e3188c1ead235a246d9968f89ee3652b46c0cd01c20c0422e82bd0042472ab45c3052b560ae415e845d00b200d48e580cd01f24dbc91a8672ad131404b43c4f31b390ed63c887e106f245241b68171070606441da809705de0af2b42c69f09a1064eb4186f70d7e0de460e870302621f241938323041e0c3415f9149012e05c40c956838c6236b2ae6ccf92b6e1bdc35f8379184a1c0c09887e10f22063c0ca8171012e0dc415e919587064652adbc6311b7555de3188a6ea98b307c610948f8c8a5222495c27904ea0c54a6283a12b991866b23837912561b14b3c95772902523cb3293850a5256dc1c1861919d6363c1d987db10e6362cb3dc6cd0ddd1866adb86192cf6318c55181312bc55a062808c548c335974134844d2cf6309453a9481026233e46e08c950b3651143e287c110a61f6430c83b30c860e0c395567bacf65974a409673026214046d78c8d2cef1b34a94557792561b14b3c86012aee18046c78d870c0634f2abbd5771b8a24acabb86c52cf257ae30195eaaaef24ac36296792c8e59dc9c2852904f209d4b4083052aed5a06226957705de17dcb40967b14e95a06134968119f237246e095a324c6215ab40d681026209a4366967f0c8a568c428885322ce2254a228719070653142808c8caaef56acabb8603069d5a062808daeacff14046da567d8a0a2962b3dc50114d959e62a49384acef24ac36293850a9259d2ad5c47b2b5559d661296738a023072b38c4c1030a14d2b37c21d277959a62cb86f70d8229d453b86cb2cd228f4187885d095629a2b36c1312a5159ae27b8a82acd30e44b33c353078d59961cb95af0e5214a4b31c6af229959862269648acbf11ec22e46978f8e1f2440987030d2e1342a47c6c30dbe55ec95d872506ca149ca47565d8746596e3738728acb355c426856578a0236b2495c269089a24ac6c4957d1b1924ae1348379089a24ac95d85492caa55f46cd84f31b6159566d684f31b2d24aeb2886c104d21134495957d1b8a5676b25957389ee140c2a485910942354a495d65104d2025422696550a9256742c8810308f612844959572acab1b04134964b2c07580c724564d9cba13dc70c559dab3a5932b29c3152795594622682692c935924611564f87b6120c22e564d8a6a1ad4a60559d86d25672b25c50109ee3844ab78e0cac9355f460f56478a9a05fcace5645a33222668f38898a5ef061c97b5547aa8e1ca2b21c30f0962440ab20cc9b070a378ab1fc4f7150158f63219488ac770c541d0836cac731b149c256378dee165c3189635a26e16eaa44c6f70b2e18c4a4456338cf21c927efc089010e266ca1085d31fbd58c6716962f89f6381ab16c09521ae136426d83d5027e)))) (q (q (ReplayFast.packedGroup 6 0x82c83b8a1f10ae305a752c6db0d7a483250fc89f28ed215e0c9820b1d4a215ca448a73089a59747529481143e18545378597142228f453a861184420c3c36f86110641287e5379589143e1b3453855898c2a1bdc35f880f22ce57ac5085489944e3a962a6837b2b7e4e3242bc20b20ee59740c98857291204c42a386bf1b7256740c48c93174651141108a910f92117438180350066008411981471d4955ceab995e8a913064c10588572cba1134ac494888c2318443e254898c2a1bdc09885470d7e1c0c3e496052912190c39286df288a3252b02c1312b2156f6a228b76ab23511464755898c2a1bdc09885470d7e1c0c3e4944516da317c83cc4f71959215e42b8c22a0ef0ddcb324857a902113442b85470d7e408a308c8530e4a190c3085023984a307c36f963d0e49215e30a86f70a8e1afc42c88710dff59ec610420b8326215c29d958910ae064c10586ff1b22305c5cb8d8d0a76593c6c482212b22363c36192bb290633ac548845d006a00841f083e3046614d46c1835f06c21adc3718c87278e0e14811907909e241daac8cd890442165c380957e8dff14ecaa98547144e1bfcac4c6c5113e520ca3b46ffaaa6151c53b8a730a761bf438086ff089a29bc2cb958914ea1b0c95d9483152211741f083e30a6a29a41b084ab0daa1adc37186e1147a5644ac955898a8e29bc3658a1f8a8e284411085970e02440242bc857143e36326fbc6c12bbd287e42b8193089a1bdc50f85f70c023644ac486c1172e18cc42c886510e2214c52492051bed562637b8a331862563ca624a1f90ae064c50f556380b202c250fca1f182e3644360844d0c2a1bdc43288531492362c2fd8d8e943f287c6c851a59b1257746434a93844258da50fc6150dee286635d958890af082caa9885714e6064c105955310ae558c44f845d0bee180453a86c50d7e2a441bb94830a9214a41b883831432287c8d285011525287e2808a969433287cade8a18ab2729dc5248a70aac7064c105955310ae289caa995932ac557ae5378a3d2bbb0884ad3c30f0641564e35f86f72aee203c41d87030f9229bcac2c22118be13349f855639422554e2a6837b2aa5215e0c988572ac6227c22e86011b8a1b1454894830a9257aaab1c19310ae558c611549f87c2527aab1c13128bf1afc5d1959d1b723d466e382210dea2a6e7a8870290af082c0c988571536227c22e86010bee1afc226945f2abb1bdc5d28dc91b8254e631994c590ca214c524545f8bee04c437b86bf298a18cc38188650f92214ca22844d2a722924a2f8c90aa73517c64b54c58d8a2a44a4185490a022e72a2fd3c115212a6e42b820b03262a6a89dc4a10b212a6e54d913b0262517aa3bca9108b9517e35f86f70c2a219442987030f9211347338a4918be4c5e6dd85fb1b6d399e37b86150e061f24733513b8d7e1bdc30a886510a611345d38ba5149217ec5d04a9b8d7e1bdc30a87030f9204c4a228a9b0e1e14a41b9831516da317c6474a9b8c2a2a6c37b8aa58d7e1c0c3e48131154a0c9c28182210b2212846994e679b7a317e1108326954b04c42808327044236b254dcba70dee1afcac486158c62185242bc6bf0416064c42b889f08ba2a9454d870f0a520dc430085f707062d9c63391a518bd2a9651986f70d7e113443288530bee180c6138a490a06303a54dc6c529062a4244fc0350042227a548c0e1019e591a524c59b0c8a1842519c63316b5164eb4986f70b25215e37b9693183e11342c9c6bf184e5314407883b0bfa1156a3b8c028417064c22682692aba082c2c9885714650826aae955f2ac63dac04a938d06f605fc07080df08aa44ec29a81ab22d60824356815b02d207745484a338e0236345cb8c171b12165c9ae82212a72214242bc1930b2614ec52485471466215c50d8a7294931b0ca41964a946729d450dc37b02fe14d4353871090af113413481932aba082c2c985430a8e28cc9ae88570f6a214450d87010dda29241bb95852cd22844177945e9493558caaf955d0a76150c2a38a1b1ed60254524938d06f605fc07080df08aa44ec29a81ab22d60824356815b2b4d2a461a683ac9493459c2a38a110442132c1934a3394de077c6d64a1b944e077c60e45938b26064caae820b1b1a09a4226957d1b11164e0c9955d041609a422686bf0b260ddc733958515224c5c551959d14662a9450d8a9b25761bd411085292bae29249d4d3a90e054c5eac293169523164cac28e67032655741058a9114e556162a6817f29061a9c29a4a9184d21134ac285490a9a55f42808a90ab0b520c353853502fe4c5eabe8a6e9ccf164c0c9955d0416557c1348189028e399cb3095852b3a04c41bb86bf1b8a36e495d85292bae4c5a66acbe72b26335298bcba31b8e324c11086f5061e4c5aac2c269089a5612ac9c2212c15561637b81310d7e55bc30a95929ccf09a422696492b0a567409886bf1cce1524af455d786ee0c541c8836e9ccf520c3538e670a6a1c0c0b89698ab3b36e431a8ba2ab0b09a435f956f0a0207acb0246158c662e7a2c9c1932aba082c7b582692c9e1134b2595852bae1afc6e295b72ade4e6c30a8a9d0b26166c321854d02fe567472c55d7ab0a064caae820b04d2575cb2a95dcabaf15340bf95d6acab113413486bf2ca355bc537559d8bea1ab429a558583265674b25955d0416) (q (ReplayFast.packedGroup 6 0x4f1422f93f323ea118407080df2b5600d401982872a715aa629d8590aa7354e40f28377030e0ef41b855398b221c3c2a88592a7e74f1449581932a724fccb5456af90761f6aab9c597043a16ea9f9c44d23ea118407080df08f6121c01995730e0214fc6d48b0f1b461b2c10e93f2aae74dbc1bc96af1b5256dc37b86bf110255cc81156af9bee561cabb56ad8a7e306ab54d3c51256064c8fa847b144e561e2a88590aa73064ca9c853f1b5554e60c991f508f6121cad5936f05de54e437b86bf10b21f641db8cfa9beb54e437b86bf1bea2204ab9c269104a164c9ad817125ea0dc2a9cc6311b794f160c99573278a517a5f0c44d0dee1afcac396a917c22f5ca9c8e4e97c31bdc35f95c50ab6209444b959917c25aae3198880ad531bdc5e695391c75561e22686f70d7e1404b5484ad2b0e18cc432888110a6209452495bb0a31561e3658bd32b0e328e2cd84ad0dee1afc40f884f10ce4d6c65195a2ad531bdc5e395391c554f16ab99551278a36cc0c9844d0bee36a4ae2855b104a225c6e095998c8a1b4c38b53c58a02064c22685f71b4212b41bc86bf1b5e566432295f111060c349e256a78c621bdc88252639c6e14fc93156a389ee2eeab4cc5611c195a2e25685970d961bdc35f95c50ab62084411882510ba214c44b830d26ba4f148cc567584364402b30cc4922e23142af5ca93174d570e3498320ab7b56ac8fa557383265544ab99674ab230e0c186836caae71134aaa95731b6656dc37b86bf2b9e36a2ab9d5550a025a0c6fb555b8a7e150c62355558a7e150c6d04e318a7e150c7185551acfe3722752c4f71c2924ae0c9892b1d4a517e44f84609d4b24ac752945ea26b00d41434cd59c82397c5f38cd50df244d2a2fcc230262151ca2f554d952247d29c6c5cb053e56aa495c19303120de4230803323ea038406f847b090e4dbc2c98ea5030e0f8c1f08dc7271a56ac1778dc5125652266498cf71b4e570c6cd538d83263a948fa847b090e4dbc6e395ab05de481443c87e1076e33da651c26919454e0eb1b821d157a17ec55c52f78a0232f2931c6f70d7e39245ed8e370c66573a8ffc31506e658ec0c34ea58312064c04a91f508c2038406f847b090e00cc0c38ea515220ddc34383bd22d53a960c9846107aa0f8c01991f5090e11ec06f80e10a8e0624226837926de164c134957d1d4a56ac14f85cb204617ec6fa86bf1b4656646db5023aafa36ea752c44d0a8e06248fa847b090e4dbc230803301be03841bc859304d20f541f195ab053e172c6fa85472afa1afc6d185032b3234cc2fe8db69beb55f46de4ca382e20c341b94593830e164a619ca49189657146294aa5913e2a442314593a5ee0dc20c9c1930c5e1c14385863f0c7a164c55294812cba317c7528bb3186637bc6fa8ca31bf6088436d91fe9d4b305caf58d8e954b164c6c681930c7e5a642c98a6720462a940c985930c7a362475282210c7e18bc6c7926319d60d54643830f270607acb4553838dee1b04a3252638b2e2c2c110862f05e6498c42085baa0472a942c981930c7a18bc7528d891b221b2c811531790a220ec9de502384424fca752c63f172d2a9660b859383261c2c382859318be2a94ab98dc4954b064c2c9938d0e161c1462f8aa520463a9453a965d2902540c3178095262e165c1109382a71b1c2caaa938d090e556a9c1ca71291228f298bc63d270629ba752c63f174a540c04a954d0dee540c04a965d290218fc3178a1117422db498b8ea50a862e72aa6c63d0c7e285c9c1d3172cad408e385870518be520431e844d20454c5eaaa93832ab5408e6128c1f144e1bfcaaa887104d25982733d5030c7e1c3404a872b2a8e121c332954d01c5317e36f957b2b821c9422e948d07c214d41b386b6954b151c37b81930b26597435f863d0c7e1c34385862f089a2a940988881101e1e3c8b38e6718be56427a8c30f1929399e09885472cba1afcade956f04d25542552c5470dee520435f863d0c5e216443886ff2045164e0c9863f2d32164c539863d0c7e18bc2a386bf1b72308c0988f511745164eb518593032618fcb4c8aa5089a4c5c733863d14de088453b86cb0c7a29bc2cb862f22014c5e31e8a6f0c5e29c4ac98851107654845024e678bf629d2552c5932d46064c31e870b0c5e399c55282210262151c37b86bf15352a962a386f70d7e1134432885314922a9498b4e678c7a18fc09885470d7e399ab51d6a3032618fcb4c85930e1a1c2c3178a110262151c37b86bf089a55bc44082690f1e5546aa88171031d5a8eb51819286ab0c549e083910dc60d547b58348ad4b087455f56a38c7a18fc5cf56a1958e086cb1b4593832618fcb4c96a10c7a113451385470b255a8631e8c1eaabf1ba404a95d7278214c4aaf941d2ca600dab4fc63f16b55a762ae8716ad331c2c1049554ad2f1c2c89d52d5861e4b52b48c5950d9a4402b46c30f0db61cfab34c23b081a4242b32c50118a55986427935cab4b166c32295a4ac1358246f25655a88e0c9ab25c4fb185158f63f09214ac0b13dc2818d4ca8ef330caee8bd6a26b18d489a50779ed654f242bc6c32905184635a837484171b7c39241938326082c83b8a1f10ae51dc6c686152cba1134b028d890b2e2e5c64386111b1d581630a95eba90236242cb8b971b16321cac4c22129131b6c88054778326) (ReplayFast.packedGroup 6 0x1184243931f07c60f5439586c90b960e0c10795ab05de40b4aa88ca49a132a946818355032659748fa8487263e1cac36483831a12363c23d954f2aa1342636086f71a1255443178d8517c24832aa8d5ab2a730bbc3a14d098d821bdc6f095b71be237a46528dd50b2e14f4b2147438e861bba681c1931a060d54552863d089a11841f183d5113e172ca9c820f1b1e364490288710f82207c190869f1b0a51b46c34d03954a55440c98d0906aa340aad0c64305de1a1a681c45f2d52340aaa0c6cb0c625504524559385de56aaaa8c3551b11553618a8374a8bf0e14816523d8c6243fca3a4d0983260d545528d091b1144de2588dd49a1336145f08d038d8258dc10e8b0a97c314f46c34aa586aa305a37fca49236a56621aac193089a0d5489a86ff1a121b1431e8aa5270a47d423080df090e4c7cae095ab00660f8c1ea872b0d5e1b2417786030b960e0c14f923d17c2340a684c355032644dc68453f3844237d6179902c9a531b343678e1e9a3718d442c4d0986aa597489a86ff032647d498f86af0d461b24243872b07063424230803501c20a1c2268d1b0e1a0dcc0b88dc50dde21c440f935b1b4d346e1aa965d226a1bfc0c991f5263e1abc35186c9090e1cac1c18a911a1347d406f84610066113431f93852b5614ec1778d1b247a09a4b24964d1bea34a427b8d089beb0ec43ed88730dde334c5a7821d2059346e1778be11a52346cb1086ee97c30ec43ec87db103e21cc3778e531c46341471f46ff86aa44d40c986ff1bea2f84362863d154a0de49c291f508c2154406f931f2b5600cc1f183d50d5e061c8a985ca9beb064c89b4be183261bfc22f835523ea1184070803500662f841438df4a47b1c3c2a8818706e545c62558e089beb553c98f86af01be37d41bd85512b7d37d60c383730e1e16425f0c355032647d4243872b07065974a408461263e1a8c35786ff0066037c226863f270a56ac29d855105de061c8a482692c922f84abe8d2309ee341a5f0c6f70d7e55bc5f09108954b18f455246ff8dfe0d540c98df5226f57048fa4df586aa37d489ac193072e48f43954df58c7a0d54b2e819323ea118450f80df2b5600cc01083e307aa180c2e5815906b6447c14f8df502dd41fe110821d155530ce1bb83970e56551c2438665226a118a37fc355032611348fa846101c24c7cae080350d5e1bfc317870d0c7e0a1c1b981711866328e280968e9867555437b86bf2bde36a237fc19306aa52048fa95c1263e1abc35184870e560e5c37f8461006a008422695ab18664c7c35186af019e038418595550d7e0de49c285550462328cb0382be986759741cb95c1290230ca6fad31f0d5e051c1bd95bf03360dca619c2ef0dee2f846194ca386f2067c151837298671afcaaa83832212345c2798d0697c31afcadb8da31b6e323c256830f2be11bfe2308021006a47d407095550dee1afc22696930dfe0a1c440882515221c341b9817126b6306a37fc44d0c7e0de49c2855504622f8437f885126ba09a415f819f06e51bfe43986ff18492f86628850118b524ae29f8da288ab44dca3a435583261154386863f23ea11840708035050e0d5406f81eb0066077c2c9435588aa064c317844d06aa371c37a95550d7e36c4ae78da686ab064c22a846123ea24ac2fd863f01c200d4143863d0e1a18bc226835527e655545f08ca30dee555435f95cf1b5d2f8635f96b086ab18fc31e870d0c5e309c37b846123ea17ecaaa803301be038435f844d1b5612b46fa8355192e56a46e1492b83261154aaa862f089a24ac6e3945f22e236c2495c44d03261154317870d0c7e18f48fa848708c200d407082872aa224acaaa80df0e0a1afc6198be1278241fc6d496a72b8a36ca83fc5970dee555435f86cb20fe12b4b459103061e3232931c5970dee1afc7a78b74a0ff14046d04be1806a0a1c1f183e122962f84b2983ad06da1abc6fbc24f0be930ce93195551bed24ae4958c2518365a2c60e492bacc2316a22ac19320fe11544958c332a9a07945394c33a0fe30cc361845512564e142a88a72a0ff30cc300819308aa30cc8a591f508c2033c23d803500420f5411886070106371c6d38c231b72561c83f85610ab6384283fd07f21ba436c7db821d08562c1aac3c3e91a6d30ce49584551866064c22f958714e556462d395a0a8bf38fc2808e2ca78b1f24ae151718d7e45c4aec4c33832611542268dc71b4e36c48b88dc488ab4f144958193089a30cca2f84552a9a0ddc0f291f508c2185407080350bf60a1c4fe95910b2e16ec41b884d2b25564654f8a8d19462a6222ac6bf089a47d423086152aaa038454880350bf60ddc143860708aa56445498ba71736328c5d0559186ee4fcc6de4ca3895a1bdc35f859b0c8a1b4c5248ca310a2224442e95910e3130ce9e286c312561afc0c9844d06f24e1429d91f508c2038406f847b090e00cc300936f186615442c982692ca130ce36193850a760de422691f508c2038406f847b090e00cc9b785fb18664fcc35f96b12d665714a478daead6718c437b86bf22095ac6a478da4a7e7368c6d68db70ab61b4c65188912b3130ce6fa8daa88ab5a4c6138c1f186620dc22a4c33a2e6213461953c583264f149f9945f2a731b1422f8379270a15448fa846101c2037c24395ab00660f8c1ea936f0b260a7c2e553f38326))) (q (ReplayFast.packedGroup 6 0x466635d880f10e6481437786cd1cb5399e30a94c52332165cac4931694a32144afb81931cce47d4230803500420f841ea9577271a4c7c243872b07061b24b1696a714a213ec52756a7aaa21c2c26c557790a247d40c9938d2aed58b62a9962caaef214473381932aee59f62308553006a57dc010962caaef11841ea83e1006647d406f80e10d761bdc0c9844d236a0de42c982692d4e29b4abb939b0d1e5aa2abbd5770c0659f2b54c6bb24195a9e29d84d8ad3f1b2cb4f56a184422ad2b4fc6cf1c15587634f95f0ac0f5a7c1b8555f8a0a353a733c6bb10a211340c48e670c62165c8fa846101c2037cb0e8033030e557c1bc96a1263e1abcb039148ad43164cb4fc2692735557e428955eab1315042a28bc7196e5624715567187060dc2ac0c0df030d399e0c48851032647d423080df090e00cc1f183d5030e557c31f8379271a399c98f872b2b561abc364838305de454c2e5874319e54e362a7969a9ccf062406f80e100660de42c9863f07aa0f8c9c695ab05de399c365958119e54e3631f938cac3b14ec2a085452d363682aafc461006606248fa80df030e0f541f0803501c2064c14394bda36a4c7c35783730e1e13628dac461006a47d407082870066037c06785930e1a591a8d2c6b306d9399eb0e8e4a90a3469461286c1234a064c25c854b297a1b1ca41863f0c5e1bdc2268851236a165c733880f2afa09a49e08b7b061e2af410e95f09ccf064ca5e91a50a9659c436394830c5e18fc25c85350306399c8da88512a0608842cb86c10a9612e437b86c7089a203caae95f12abe3d42b15c80f2be3459c41d83252be216fa8dac54b0d8e520c31e8dba90a31b1c2a594830c7a54fcb1595ce8bab1b542cb86451492103442888470ba946968d294bd236a064c363854b2d3e520a8dac1930a961b1ca41863d236a307c35d96a0ad2f1aecb1b821b15ad4696a5e91b503265a5c363854b290618f4a81863f0c5e12e4b3886f7089a4694b53955f191e1aec5498b6cad4f1bdc36394830c5e1aec43288531492203c8b3863d0c7e36dcabe826927825a9a8d2c6bb101e459c8d29444ad4f3244aee8ba0ad2f12e42a5853503061b1ca418e670c7a18fc6de95eb8d7657aa8dac1930a9654fc3639483236a435431e962bad2e59028dac1932c5646d2b24c3d52adf017c20051b5aade064c25c854b0a6a060c36394831cce18f4317953f298a466436591b4a62f29c45088221262d55be0c984b90a9614d40c186c72906399c31e95030c7e18bcb38953f2c5655bab20c54b097213641ea840100be4e9ab15c54b2b9b12e426c83d52b9955be2a2956f1b69399e1cb8e66aadf53142a28b9d04421b1c22693171b5e557c646830f06421f1441e9640a62f4c5c52454bd8326152cab794bcac434e1450fc63d143d295e68e854514ad576636595c38d9a370aab7c63d143e18f4b1554bd832612e42a585352a7e52f4ab796212b9d55be0c9953f297a29d40c994bd184a12e42a5853502e2570aa5ed5d9032654fca5e96492add5a3e5c6968b89fa2eeab30c4fd1c19594610c8b3eac9312e42a585352c425924a62854b097213649d383e7024a27f4b26d65527e15926a628545173a08849d39641024a5952ab7c1930972152c29a953f2add590e27e8c3aaadf588486a54bd832654fcaec84b90a9614d4b10956f0d76185437b880f10765904a5e556fabb2185435d81930dee22043c7956eac8318542a584b92bf21362ab7c4b90a9614d40b8956eac435a6c22e80350052008494255f187ce049426f55ef862a0e7c1b655d98c7e064c2a5962aab9f29d4ae2c5451b65570eadb86f70d8222043c7956fa34a063aa62cdad0a8a29baa01c125274d4e4e6788545149946d62cb92831409469609284daa33336d42a28a76a1ab30742a28a269bbb152c25c8d0980c2017426f4c2b8ab62084449938b154b466444fc1712725144631e889e86ab1b049d4419386aa36345528355032618046158c1723ea118424385fb01c200d423d8d03050e1b041bb86012b7e570437b844d1b2234246c5859b0da6292437f8d3f10a20e0c1b6830d10ba14446c24d098d821bdc68494c50d8237b45498bb09a7f191452491b5280534263608df315262eda615c19323ea038455295c101be11841f083e3226a0eb4243914b0bf600cc1aa844d2b7e57145488c2b1a125a5c6c891a519fe3774b208dcb1a7e191420690d4a34b362c69596291b0534266848be197c23612684d5bf1a121b0437b95c3101e55bc8b3883b2b4e0a2c8d24c2b985630dc6188c290ac21bfaae2d5bf226a17ecae080df01c21b0c226863f06f24e14ad5853b05de305c36095c30aa2164c134956eab871b04adf86f71a1233ac407910922ce0e14ad38df3043a2c9aab7d56f2736166c6f655bf8c62362289ac6c3062a1b8c35b4aa583262a949b79134ab53459cad35591ab220a1a9b7c63d23ea118423d848726de227aab9cc9b0a7a3272aa7c3532a7946965d78ab10c6255ca89acaa5226a0d540c9914b23ea1184070847b090e00d401983e31a060a1c6c793c1182e321c368847b090e4f0406f80e106ee11348d28df70d5e0dcc0ee8186a34b340c37788710f8246945d78bb72a822ec2684cca71942326c64e855b0dfd340e31f936e954b2a941aa8cea954b340cb2e8aa506aa064c684863d23ea) (q (ReplayFast.packedGroup 6 0x598cb1056a78df221fc8b9921919d95a5e37c86f71c7d59f629e8c8aace30b64143562d872e45ac1b8962b85ca1c9ab14c6cf0da232aa8ccc31507461b9c8cc83508c3f0db430f86b6ac430e5c394561f87aa1172b0dc6c50636169c35b55f789f614146ab5571aae2146aaf5cdc50c662e92ae6c5532b670dec9d64c5f8aa6317aac4c30d064155dea758718aa9f0e44aa7555d84320c82aa8c5612a15550e06e81cd22d55506aff838529d552f61c18ccaa91314f437b887f22e62194429855b271651b40b8869b0d22185c3a282692ce1510610791f2a75344cc115539b82e2147a665c6e3062a0dec665538f8fb60eda96dc6c11f7d390637a86f91c81452e360880f10ca459c3d983250536025ca2050ed862a0e8c1b750e5862a0e8c1b650dd8432569a7dfc8590fb20eda665c36d1ed6332a72fc54514e534a61ea8460985748145f3d10110e21a747ce4a918d2653f2519c19317ce28cc2ea8c2317ce11841f183e123ea121c23d85d5152218fc6818c2b1b8a570489a95ab05de52246e34c2b97ce47d4243847b1522340c31f85d51b6230ac98f872b0d920e0caa88cf6985717545f38da70baa371c5f391f5090e11ec2ea844d1a060de467b855b240a2234439838518560c546494c478df25aa2619d0dd21ca109c7df4a918d822f9c2308021006a452c2ea8193089a1444119959d188e2a446198d291cb2369c37c92db1b3534a67168e5317aa391c72a85fb0c0e08847088e4d1ad2158420690829523567436091f51b62396454895c12cba38fc5f28e5d19a61be466ac22127512a468fa846107c20f8c6d88e592b3a038436083d501be02542268dc5152244d4385870d075a137c8b5812502e233546d3938b0dea4412623c5d517ce1184288959d006a47d4070828707c600cc24380df2296064c04a844d1cbe0ddc61993c11b623964b3e818722d6311c1c18da70d821be443f91731a0a3894694855b0e89397e5f38461006a47d4070828707aa0f8401980df032659f40c394bc9cb314f46d34c5f828213825f3c1930a9657340c9854b2a822f9c1bb92bb0c7a39625f3c1930d8e152caa0938318be54fc2ea90ed1846152c25c853502e256746d88a731cbe2f9a86fd38f0b7d397e2a286c10dea22043c7940321bd2f9e2a286c117ce397c11094032736437aaa0c5d51b624f0c6e25477aa864e9a9e1c4fb1b354e6e3c5879122ce1c0c34c8324a70718fc9c250ed8c7a5882874d4472779437e2a2818ea0470bcc9e14e3789f614146a948518c6a270237fc635241917560c985d50a9e164423d845f08ba12e41ea93b68bab21440c99023229647d423080cf006a00841ea86010bf651dc385870f0a76154c8e5823108f6121c30386012b82113486f863121da38dc60d86ff0ba938de22690e90d7a2a4c376844d1c6e4e0a876c6bd184e2a4c5d390e9857e09a4abe50dfaa824e6c8ff8db70c8a437c87490ed084634caaa0ce1d1aea13e4725548f89621462a3bd023032611841f0961a8dff156c37f8c20a73735947068e452c5238a29c6c2212c5547fe2ad961ea36b14f46d15023832621443008e598c0e59022eacc0b18a6175461d4e378d7a523a665c3572a7929461c2871a9457088410e8ab690a3064c4288a2b1467153c22f8590945728ac612885108c247d4528965d263e121c39583970d5e52045158d2307c200d40c986c7089a332c2a9837b0e2218bc31f863d145a05c436086f7101e21fc8b391731466165ca3b8e370a3e341434f91b5178538de5e695dd197528ce71b8a331c91332e360846123ea348c1ea83e30066121c23d80df089a061c665863f22921a1c134829f0b9656dc72c4ccb87aa0f8401a844d0a2228b466595b70e1e137c09286c10dee203c5499167288a2dea528ca2b184a214423083d507c2064ca5b8a509cb355f49cd859b1cb1348e6d4853d1b65294642891f5090e11ec6918d0306f2118401980df01c228ac2268a510b2609a4811885123ea121c23d8d231a06037c230803301c20de42c9863f07aa0f8c8ff5317a2ce51e2691c851032659f469151b5844257c2691c8511456118401991f501be061c528803501c20a1c1f18487229611348da83772782311c360955c99971b0437b8bdb1a46396466586330b362164407939b0fb2459c1db828b2b4d483611083548b5b1ba42d686b69a7f03dc3434c598442087455e4a8f8ac2156c7094a5194a238bc2a08a9494a314f42a28a8e9467341470d4a2b90a2064c52891f518b24c7c35786c9271a11848fa83d507c252dc1ea83e30066037c2268a2b030e28cc31f91492b5609a414f85cb2b6528ce35d86f71466483262cc85108c20f541f08a51032655dc0f594b723ea03842308035090e11ec681828727824dbcb49837707c600cc06f914b012a1134515818722d6311c1c18c59262e34fc6298c4b0ab6221a98bd69716d1316662e8d3f18b147fe2e5829f0d0d46667b5836c9ccf0c548ff811506e5311e51686af0bea37dc7b582e706e128b61b9836f05c60a1a515ca2b145a15046234a2b8a7a15145154a5190a2064c52891f508f6121c68181eb1866118401a80212bee58b49b791f508f6121c6818461006a038414383e30066037c1bb914b089a061caeb83730d5e37dc733847b090e340c30a86bb0dee11348cc8a932bd658dcaa0821d1571) (ReplayFast.packedGroup 6 0x18c435e8da12c4e365296aca93173a2a4c10493f2996f0824b728a93196e4b549f9c5970dee1af460e8c8d04420c3cad387bf1b4257c46ca52d58b2e18c437b86bd16c62f1c5ba8bbb061e12c436e873f106e57e2951c6dd2546569a700d57b2e0e15d265bca930dee165c10496e527e61af43188e01196e181cb81886507d220f49f884f5044230ea700cb63178e2dd45dd853f095a50744074cb78d7a556c29f82211c0232dcad386dd25a94fce35e8dd9185a373464e93f309621b7418792a2abe312c436e873ea7e72eb4aee8c9ca47f025491f420983ba082454995f10a9a1b0c1bd96e50e2219d48ba838316222e7467893f3191957c65498c1c99ab14f466a4c1184423042a75c30f0d7a507425495f0a97b0874b50514b84420c3c8a554898ab2367aa0ec30f0dba21726f1c5430a7a378a881c30f0dba5832549c1dd15253046b528b6895275c5c13f8a93236a30446798dbd23fe18546cb8c1f0daa1b043a28383070a332c6474a9384fe3044b8b94eb0c2a440c29e86bd1c820dec42c8891283a156ca4b94bd0b2e5224b8f8b990d7a390430a88591122525ca5e959915265a9ab8fc53d10fe45cc42c88910daa1c6c90c971f0a255a9e2fd8c20a83b14f435e8e4110ca20f443f91730e061f24361837b184e367c6e38ba704424864ad393f102e2325c1f383150dc6317ca0e51039c820dec67d855b0a7a1af467b8ced0b2e1b5425887452d4e440cb8fc38302e20c341b754eb98225c5c67794eb1b555c761f38c5ea9d7364c5cd8c1b0aba0884b8c8c8b19960e0c587871b05e653aa348c55b0a7a0db41b9838302e21d14348885ea97b366c64994bd0e3516fe1f385beae3708848a5528b8ab64a2ab8cd49722fb45f4ad346138b2e184ab87c21d2e1d5c5e60882098a9a05fc1bd97110d5a1ad45168373003e3dac92482092a864ed41ab815b0699506ea0d8a2c8327064c29b42098a9a05fc1048536ae2315340bf837b272214e4aa196bc88ab1bdc22a570fab4e511ca1e4e358df21bdc71a570d85ca45d2882d10524315c2e11d85d6ae13486441296aaae0f45d4246957a9db70884a324c1184fe5c1c6dc97071822181c13f8edb0a7646d4b868d889db75b9437b8c1f0d82185476d57079822181c13f97070a7a5c3c13f97070a76304430386152dca165cb88970902fe5c2c13f86152dca321c5cb9715861e0884b89d44906415c2629e8be12cfa2e6c18782212e120c82b88c53b0a7a181c13f8c1b2e1a56cab84c7c5107a57e2b83cc110c0e09fc30a96e52e0e5c24b87cd8d1b4e154cb86c17f2e1712e4b208538ae131af437c8c23101e459c5d195dd1925558629c81412ac150de2a9817f286d5c1e13f8c110c2a5b9437b86bd101e459c41d95f9182e321cb82d5dd172d57e6afc8c5eab0f155c9bb957a9823181c13f8c111b72304430a96e52b0d5676ad382191605561e37b85430d7e307c76dcc8f173e56744074c11898a0ff42a186bf0c2a5c1cac38c1109ea366a608d6e517263044b828221045a3b6ab83d6e50a8613fcb81c6f72e055c166408b9319aa3042b81c6bf101e459c5c28c732bba300ab80c3e918055676589916721b9492e18784b12495185630a959ca83b28b41b98031006a130ca0e56ff8d7a58dab55c6f72d555bf606f84a6adf703841729452a9cf190ca7356f9ac7a1c0ab7bc48523e95bd68dd87f2ade745cc28d56f18df21bdc6d356efa4925bb602d81aaadd70ce41b656e9ad7a14e29dac373276a0dbab73c031006a130ab72c3a319955b8e17994ec84ff180413f56e18ac23652ad9c543182d09fead9827eadbf21644488716ac5b0e5cb164e658dea1bdc73255b38a9a56cab6ec48508b95b5e37b8858ad970c3c8bd5555ad0e36caa2ec1fd2ce109fe301827e9ad70decb6b4be1aaaa2f8213fc27f2b9a304a13fc27f2d9635acaaa85012d2e36a425695eb0d82371464a830f28ba17dc6e056cbab9a5b2c6c356db8c662db269ecd8d0c662e5a13fd5cd182634f4ae68d8f2d2e348caf586c106f609fc8768171110220946d9965d0aae36a4256885e84ff57346c78d232bd61b0418a837b1b665b74b6d8a2d003e00d413f83ff0c7a5642924d24903555b6eb4b8881104a5b6ab6ed5eb0d825a5c4408825062a0dccb6dc1711b52509c6e456d9803e00d41ff4d3d86f634f4b6bd0ed02f25b5a716c6f90dee38b2b6bc3a32cba52a4b6ac6630ae934f669e86c12cfe5554aef85012da134f6ae68d3d1b0d390637b8e40ada7369c3198b9aa84f12b4a1356d19b6218cc5ce5471a8e20c824b3c2a912cd1e5e37c86f71bbd0e2e3cb838aad9f330c27f8c82aad70bcc1d84c13aad6304c62b84ff186955aeb67956b0a0a3012b67cc0b0a0630b2b02cc9d0a0631eaaa1c0d12a85008e04880232d753556b028d552d9734f4b6556cdad6a0db2b02d6cd1ad758146b556cd9b9a37a427e8d409ad735ac27a8e12ad97375427c8d46ad931b2c36886cd19a15b1e27d8c06ad8b3134b61c4fb18715b06242848704155afe36886cf17d95af6242857aad770dbc1b880932d695ae6048809306e146661cb855309b61ab4b108727091a44a283bc3a30dce46641b6816320ed5ade5e6921917855ad618d831d006d5ace048808f03554f8604693e0ad63169c106562d86e20dbc04986af2c5945ee360917aacc7))))) (q (q (q (ReplayFast.packedGroup 6 0x18c437b86bd1a29372e9418b1e9a2b203c8b3883b2b0933fe6ec8bc704421322626c4cf0b2e18c48818691032631343659283163e13dc5954c4d9d4a37aa5e0cc4f159d1d162b08aa48d2330740c9c37b0d22064c29e8c4d09f633fc68a855b17821b2c37c86bd0c6a1d1268accff0d2213ec62681930a7a1be45e08635241a38946208cb099ff1a4462681930a7a0dec67f855b1a2a35ae27d8b989a2b1b2c31886f90d7a1d161108745101e22041c19167104a0dbc19081710d3e146a67fc69109f631340c9853d0df258342a98b990c621af4110880f22ce20ec19393f119a704946694b7b8c6a2dea665c4ad154b21c4437881f21f22a9428d4c4f8b2e18c4b3a4c4d8d22221e27d8c188327064c3488209110e1b1c2a996812c9a5b1462686cb09f658c42cb928316513136443968103261a4427d8e0b02824662443c1930d22326c348960d0d961bd426786bd06f605fcb8895d706de0dcc254888709f614042c08c991ba608842cb8cca910f05fc2a684cf2e221a9cb2682692b66221a5e6c4fb2ada30a2443c3830a9a221a0c9c691179a313436581932d0233fc5e586310b2e313a67fcbcd044218d4626869119ab1b2c61541938d2231340c98c9b89f614046e541938d220dec0bf836f0706064c2c04c638aba22322c0c4fb0a022ea20c9c1930a8613ec2c0964519f9064e31a854d02fe1b2c35e87450aae064a627d28315693136b069681189a1a4462084fb1c1531061bd9076979b08245e68c4f04125b143488c4109f62d7a620c37b02fe0dcc134836f0706153431a95b3110f1c4c37a86bd10b22194443889110a6155c620948b26b9313e626960d2d0235ac6274bab98c614045d54c638dea088463185432ae633fc2c0971898c718d490685011935313671f8691189a1b2c37a8cd50aa65a0468a863518c658c42cb967d1bd3088431a86bd199612a46f44cd59c7e313438986911bea33545d584f71771335637a863518c6150c27d8cd49c7f08245e68c4d0e260824b628df586f605fc2a693b52a86064a6f4c221061e0c843e2883d21bd3136626960d0d225a04b698de79bce1bf45cd96170aa608840a096310b2e37a4254869f09be0f9ca7e93f09bd31af46658c8a9bcf318c68ac4fb1771318e27d963119521bdc9064c4dac1a08245e6d6812d892dee35e8221101e20ec8b383270642049434e85bf09bd217e110830f25451a465e6853d0df2143c88185530412507435e837b16f63134407887f22e6318c2ad869104d234540b896b710be0884254869b2c39345635e86f910b222441bd836f0706589c8c08bc30d265c6a631c209179a2dec1bd8c4d0a7a1be4881941d18c605c4104853d0df2143ca0e86bd10fe45cc90c8d6b1c4d334e1f384e098c7154c35e837b21da0dcc5f482690e061ed4aa280972885313629e86f9283a1af46318b671886165cb5588251a0a4864b8f817121da319a5bdcbcd0412579c626817116f5313629e86f90a1e507435e8cd3189a08845e184b11bcd334ea0e869b0b2e37a47114c4d8a7a1be4287941d0d7a203cad493f296f708245e695e70a7a1be48818553283a1af41bd837304d2334c2cb8c4d04422dec9258bc299a750745f2914b19a53136af3853d0df2440c2a98209283a1af44079167189a569c5bd4c4d86f63d44b8d4bcd83ba082468a817f189a2f34110943c9a2b34548818209283a1af41bd836f28360e0c704855d0daa348c3a24d159a2a08246fa817f1ad6390a6fad10304120dec876941b1c8534568818553041250746fa817f189a5a5c5e68e3f1a2a2cf465d8e092a7e165c17994eb271d37d6881820906f60dbca0d8383189a2f3468a8b3d197654fc6fa568182fe506aa9fd4bd1899506e1bd836f0d8e12e4a9f97110e42506ab26c62f2905585e36786d1195150f61048e3f179a3454a0e8b3d05e64e3c41d943cac1b440c26795f98a023642aa7cf6b2a9d440e10491031b6557c618786d710b9579e1048c24aab7133c35a9710a2070824b439102a8cb1ec43ec541d8c6a18c45f251038412363a267c4cf2206441613f8daca207440c13f84cf0a023622881c4cf041209fc6f8827f0412580a7a7d6170c2537a6b4b86bd1bce165c8828e3e9bcf203c440941d104a486465d4cd58d7a2ea464c8cd51b952ece29e9464899f440c104837b1766133c6f48de72bce1bdc3188f4f09920884b5144c98992132cb264f4f8d7a203c27b9167177657746554de9a2063072267c20906f6394c5eb8e1318ae08842678cc31bcf43b40bf8d6a899f12ac2cb86310dee1af418786dd099e3d3a5d9cde71bd22eb46168dcd1766165c11086cf2201440e13f86152ab61404aad85430d7a08248819697184a203c8b3883b09e6388cac28bc2a20708246e282092ab630941bd817f21da150c35e86f70b2e203c8b395f104422f0c8818b7aabe308241bd817f21da569c64a555b84125a046c74bb38c6a18c45d954f984d20a5a9f9ccd316f632ccb848cba902b205426852d587d234c2718c8410f4643ba549d62d2e210826549827f1b5a2a4c1048db090570314415856299970c3ca7c44cf8b2e1bdc35e84ab0e7e20dc3df93f1099e0c9265bce311bd508261048a93196e4b5466583831b6a4fcc60e8be12ab62e746ca82210daa15848c0889110725c749f8555b84122a4c6d053f39b6a) (q (ReplayFast.packedGroup 6 0x9400c972b229523d64c8807300e201bc4d189710dbe1b8c37094f1127e253c2ae84e713ea23d411d902a929f1a8c35689d10ab626fc2a585332a06520a49fc93f0aba253ab95c1dd028d5ca6aff913722b15c9e038806f0d661aac1a657259f02174c7d15411a7761762998c03f28224cc2815c4e520555c8e3188839109e4ef4b90c613041e09a415c571f8cb24e5a9b9c37926e55c769ba827d23494dd631d9374ae370f9c22549e987ee4eca4ddc9b3137613cc4f457178be24a0aa65c469299543862ab90e0ad0318dcb404de38a9a378a309c6310c2551d631894749ecb0de47b2404581d201129ecc0f527b105f62a6817ca767152c9d956158d82585211fc069047d43ee16b90fa9e8b1af47a2473980ce1ce2a8fc0672a3d43f62e990fd0a115c46218804100f150260449408ae135a1c0c94d1b8d7a346ab81c6df0e4a0bacabd46718dca19c439351fd820647f2b7ec72705ca1a441b8811f030d4dfe9bf86eea703198c9c056f38ad64c7ab72c2df27f95b4e1ce839b01c54bd604880950a71008e1bd80910126034406992f500455b3e07980acad8b389c6c084f51bfd45f669585431a6131d663a917cad6f424c12d8f9eac7318f4b1c55618b4e5582b56c13b24f15aae32e96050d0d5a9e32e862699b7336c27b850319b95a96b568c16ad471b34a1156a182824e9ab43c37b1ca95a0632b8626aceb156c5ce56458c6633dab18c71520d158ae048809306e558a66c785431b65558631e9560a8b357343435055a156516482a50c7a176431438a90c6a407480c6da558f812a563ab13c1cd06dd58762a18ceaa08b031c069830a82fb05f482256178af614dab06c51108b9573607095ccac0b0b6416f8626abf7032cb7e55ed85e6099a8e1c0dd2385579e33d9396ab9b033c18555c38aa6520aab3c0472acd56a606680e12419565633d8626a6ab00c49aa558f87aa00daac2c3d52b56116aab9c4610b4a0f542e55561803e00d4ada555b82120532aa5c3050581550e1b29076a1c311c4870553f8c1e09baa7ec3e108b553aeae694ea9c5f1ac42e54e09951e38242ae8e2e98eb58142828c74a9d718f4362837b1caa3552a6ec7c30641533e360958ea9170b9c128544385d619ca20cc489083150f61a8835aa73b1b5c9ce541d89e250229bec0f726f9506e22c9396a2e35b7429c4de1952645c46f05187ab4e461c9ce4c7598ea31ec2808c82a7e71ba49ae86b6a71f00f403c48038c1e200a4f5c9eb1ee65374826538d843209829becbd90d0d2e1e5c68501170d4d7618b935c9f27016c9224bd9819a033c3394bcf97b22f3c2ac8bc493d727ac7c9535d863200da951c47f094d4a0e1748250a4c701a4a67520d894e1a1a901c5431b2127ae12f82591f01277e4f589df0ab227428eec55321ae00dc09f84daa3331ad41a4517dad9e32928a5c6f102b205ba594c55d0ab62ca27c9d08d29ba3e4a3afc06b0ebd44de3e78892a20b154495d4c418d963102881c1db2bf5437e8be95fea0ef1bac35b4e4f968608ec7275045898214d27a8c6ef240a570a76dc5a30c7609f431383810d8a19ec9c281a505793a9631d83811cab15443884e53ab2a542a1cac393072938fe00c802900da01cc202844a9c1712fc22e4dfd9bfa140c27b8b889bfb2ea427e8b869beb57b46a284fd1ba5336e66d84fd19f937ae18f84d09bd312b429f887e8bab5bdc2ea4c2b844230aa6f3c2a911f9378e0bf85389b97059c2254d15a0aa41d4307906e99ff14fc6454cd58a7e369a660c2dd075932de1d191a0993b1bd437b8dfc99370e141d84c55912657fa626c7c92c0121feb79887e98831b5436b8cb291330e1444c95fe97e31ffc4044bd58daa158425892030e2d217e35e885e979b0fa469c4bc1874a2eee3328726976715ac3954a93895a44da348c3a52c560db2104c55309b5064e0c98209220916062a18d8884ff0c3c3484209841209fc0c984c989f6365a104c27f032608246dd41938412064c18683150b02132462a8e5317aa330411091dc899f1f2443c95fc8993064c35a8bab1766440c267858103260c545498bbb196e132467f82210a7e2eb2264c6cb0b2e18c42648dca977718c45dd8bad16ea2f1c36884ad24c52eee31886f71a2a483464e4bb3a20616040c9831516c62fc43688bc08b03064c35a85811757154c9be45818b02440c2808d8c9527556c0c946919776136a2c0c69103260c5418686b517562a4c5e685811ad6154c2cb86310dee313429e96171bd213ec6544581979a064c5d586b515261a4418685810c621bdc35e82211766326a5d5cbab0aa6310434885970c621bdc0c98315061a1ad45e68de70a7a35ac626c6bd27192f364438690975731043488193062a133c5e68c4d1bc614f45d54c4d979a1a440c9830d0b0218c437b86bd1db52f363488209179931060c9955b0d6a05fcb8893910ade1534ab04a9386f605fc54946918d2208245d24691abce064c35a9103061a08842a983210f8a20f49f883e72a95064e0c986911b612eee092917a95232a442dd469199aa2eec36586910c62165c941819316212eee66a8691032618c42cb8c4117761b3c9418ab69883064c6da869119aa165c37b8c4d0326154c62096291bd232326ecc5ab208933560c982091b6531363488193189a2f5411086352206133c66a8e549a2b) (ReplayFast.packedGroup 6 0x5f6c761814f227a1d3403c80e726a63a6a249ce7d1d0239bc234814f0ef6203424957dd82de111c78757d183be15fc361816302c25f446218a29099a140c0978f0f180e39e4b6984431e223c54bedc469262303bc98857d9aada30eabebcacf18a2086c5b15651945659445e857d5843a28323bbc77716555f4e34e8320afa31b1c61455838d861b1c60981312b062a5428197beaf9f471440b57cd8d8a1b1c58594a1043a373a6f2c6c50d8e379458f821d18595f2e0bf95d6af93018493d8230af8f340c0c95265a4ca5cf2be2d20b2cf55ea631a97a8af8709f49e04f458b2a1b343778f4510e20c7c41c85bcaf8310cc21a8f26af7f35040988a5ea59f04c46124691831239ac9678e7f090a1a4488152cf81d64b3cb9e46918e121c1c0d586a30d521a4450757bdae7a0f241ea840f08d23ccabddc1b52ab55cde2ca942eada710e478756a781de5c429f0c6c327c13c763628f1d18793cae0178f2aa9971a9438296a688ab18c422a54a18d8e305a730c7050d4a189c3618efb1de23c947918f290c1e174c73053e198861b0c3638dd502622a2292dc6d126fd48ce4d989cc9e6301549194f2f8d8a1b1c9194149829205ba795c6c50d8e006c2024f1d82622a0a785c3fd1cf52eee0b78e830776405c7908f0b036a03b43af49cf8d861b1c4e78501135d26ae35181c103de26ac070857b07362eea4d5c1c103de3a5c36386c31aaa108445881090d464d340718465091a12144d587270ae6143c78e81b5029a1dec89e87fb297e5cf47928f332996111c73f4f1d9e3e0f4492d973c93571c144d5438f80965cda040c8b102121c1479781c1071e3a5c9a680812ab606d478e8f2b03de44b44d54f2b83821c1406781010af61c8c34340818d8e1b0c6aa84210eea44f43a6808101ca03ec9c78e7c8103070474b810911620e3c04081ee9d2f1c1c35380d525ea15d2040c1c10e0a038c9a68465091a121479680811e3a26ae1de868681033cac0468f310d8e1b0c6aa810900ce1c1c35186a7070606d416b872723da4f842b980eb01e239f429c8e971e0a020418294a0871f070435180d3019a038416181ef0af60ebcb6987131e3a1c9c0da82e9029a3bcc3bc832d0fa60e3a48dc6c7150230ec0988dcc91631b1c4d588b10262246abdcc6c719fa2ff40988a4eaf6f13ac2738f2e87170b4c196838b04895ed631d85a90c4d5c2e36d970aa41348249c657b3838206ecb3157b186d6457c30f57af8a8e45eabd6c6c707024caabd5c21b2a310f861f0852b08c55ea61108a9086831adc2fa919f06815e9e7bd842d21014af600f92bc86830b9c1a0824eaf4b087454856e5891a5b92bd1c48d090a4d1ab13c1c72c4d589625c8315030a5892615c6cb0c6a30aabd0c1d5073252a4bcfc1e727015e76363854b0e215e6e105926f22e9542e2ad950aaf3315242a88186af2f1c2c38782bcaeb3154cbac56cf809e5b3abcac05f09b15a062d49680af27154c26f57918cae4d1abc7c09305ca47f28ccc6ad2331556623b9558af1b11f420e578bada61ca2a74d4e928d54b4635f854710b1316e9688b778042020a55ecb4b15aa088455e4b558432086c62d49ef93de2fcc10c8b7693df087410d8b54921b27bc486822112595dfe01f977eaf1300fc03c466984aa094419f919e813700ec04d410f821e0532140c6690502189abc3c48529555e161019268af07143c0c3578187b2100217bc7bb05ed5dfe12f8076aefb13ac2834417886e105abbdc3d108de1042bbcc03b00f15dde36886cf18ed587e23d961eaeeb11342995771803a5dc2bb9c08b01123f82bb8c0330801290e5219504aedf425c19690bcaedb1fbc3ac576b84060b84127576989060f6c20f4015801e005411a57679ec2507c2e5576587aa5b72b99c6392e655d76033806906654a5631f9294a5930cccbae8067259112ce3ba87330966556abb1c5490ace14d2b4dc2e904a92f9e2b2969b0a652a465f3868f15212f9e5f386eeaec303b44f2807aaebf119c24b513b8a9e44ea38bc6cd0c8a1c5a1f1c6b10a6a14e41f196dcaebb0cbc19981b502995d6e242845aaeb3435c26c5757ab56196c312489590922252baac4590a655d4e1bb8371037647f2b90c597107a214cb9085baaea30184ac751878dae461aba7c515207d5d361418275032547660dd80910206476291dc06524755d2e8cf8252ae93024c04782b711895d1e2f492b0ae8b06dc273955aae8711d4a5f574188d213aca5f526d81fe01b40e6926cae7f024c17080e2ae7b11bc1e8840eae77046c4634769807a1da2b9cc1af02994ade0db92b6ae6f0f2c21284cd07d55cd607c847b2396008422d57338b46189ab98c6590c4d429e2a590a6ae5b08ec2ed54f18a9a4aea998c63f228540ae076807a93bf096c99849d18b524dd24c8c4690e71253e815899113a2277c2ae894e93bf0aa44b6860713992746154898329e2277c4e854f18c0e27ea893c6b506dd277e27d8990929f25c44d148f593be1b7c4b8894f0d5a53c49c888f5224d277e4c889df2e595cbe5d589b2ae5b23d489386ad139a2eac4dd53638d5e1ab40bf939106f64d8ab95c17f2a070dec1b750fd88ee07cc87e514b889a189247ac8f5205726444efc4fb131126fe9c18192927f04c4a2248f591ea24fc4d1494f9322277c2ae855b137d24fe37180d700da))) (q (ReplayFast.packedGroup 6 0xc435186a90cf63a14236814f0bfa09441a8834d280205a42258e6d091202042738e82829f1244bed81571cde0ca408386c50d8618242e697dd1cfa0f2c20887f7227a13ac0a757dd82ae009401587070d461aa436186c70bd20d44a0084890b223552201c01d00661b143638421080610bc73d57db8d860d6c73c57d989ee315abe8d213092d5f36a10941f057d5ef61fe8f26a86700d401094329e5f016c79757b98d8a1b1c1fe57af90d23a52b9cc0ef2f125c4476c465185a21942b97c7f52a3e5c3e009840eada75434bb59680ac6f45240e2836ca7c3163c1a745798af24f840715617958641fc57955c781fa565e02a8082aa3b148cbc355098a8e362aa74c1312a1151c604a809301220dc41ba870f0d6a14e2a27c1312f5d22b6a2788aca87b153c9cf4995a86249c40c986b31edd263e4ca853d131d3efe35d8fbea5e7023c04992f2a81353a4a4b53e181aa034404a80912c2d49c61bb962aa4c3151490f522d8962146a8f8c0e7243946fe18a962a9e7f024c048831522913cee04780931e373c6c8df8f3b05163cfa8dfc28d051e3dc27cec5490a713e2e0498091074655327b7c09501264b827a2c02f0036100279ec09301223c82795c09301220de41b84f2186ee0dc2444c88924c2529a78dcf3d1ede0a447c54eefaa3a0c92765c21d1d7f571c90245bf89521a6c2df97929d7b18fc95d4eb98c625c3a632d475247a21043498c649ce30de415182dd06e607140714e598e025e926eac3791b9a09e4b664dcd806e0614b5d4d0b8b4600cc13e831d26ea4b8c8a48487030a116a5ddce591b6126ae049809525c5246e32083fb2b2d1ae613e83791eca124e15f80f723950c4e189812706450bfea108f610c4d0bde2a2885884e70bac31341298d521c24b1540818252049417b943d0102124cbee412982521b0c35388b12e5e2732040c081078a0bbc09486c30d8e09cc17f8dd52f9a33f41db87d90fb61f04439947085ff04a41398081078a0bbc36286c3099a0bfc2808e1b1a162ccc10e83b70fb21a4641c84c79f3a1a742de42ff825209cc36182ff1c2509ce36186c704e5020609486c30d8e0204139d7d918510206040827309961b1436182ff1c362ccc10e86c50d86386c35286b90e0a58dcbab8e2285ff131c266943d02521b1428096571e8a17f470742738d8a1a9436186c70e0a37546e797cd152218c4bab8dd281031aa43848273010206ec0df836e84e705b4a1e82ff087a110c139877b227a1fec3a686911cf6124e26684928d2300f403c80b701da3c14a5f8f02850303b403c4273a87a110c140408182da50f417f8273007a3c0403c87470ee2020421c828081030bfc01e8f0100f21d4440687470ee2471417b81290e0a1a440408ebf08d2104c2e6868709363ae42c18eef24e23b12040c1290d860424ba297bb029e0ca41ad81dd03ce0eec04089ab1e411a4617f82f702523cb4761973d02123d54b9c8f331e6a3b2c2c2c52f22510a0617b86c71b061b0c266812b1d7a053cbdd8329237e3c6a139c6c71cee3a04078828104e639ec2668d8284e73a0417b8e6f287a0bfc09486c50e121c1421c8f2b1cfa16143bb891b1ce6440c1168061046209cc15e45859cd6010c73b8129024a1b1438486c70d721c142c285831d061a444d593e103ce1404bdc8b1d1b9e5f341798e732c6e2ea403082311ba609ec15e42819d020bdc737943d05fe04a409280f526ae0b0c14084391cfa11a4a048e71033255d44d5891b0b062eea140ce8102521b1435286c70d721c142258e7b099a373cbe68dcd1ce6161402c8231006a107c14096371ba53bbe35186a90e120d44a10836c9d731b0c1ad969b075e0eec75c8eee9e0303bc0768f089d731d1c3a787710f7a5eec7618eb71d7203bc12e922c9ddf3c0477780ed04ba47c416395838f760bf2a1ec129266946fe1dd835a939f1a8c35486c328020f1492a943c85ff04a436186c705fd26be77086851da10bde09486c30d8e0bdc17fc4211aa90bde8df81e702c6058473c803d037a01bc09486c50d8e0bfc78a80ef00f21d3440c89cf07ce133428385831e2e4cd42258489135e5f340718ed305ee08b299ac6c30d8e35524e7c16302c239e401e82ff1e2a03bc03c8751101a1d1c8e281bd00de04a44e742ffa37e07740b1812909261334ac184431e1d0bde16183af0e120a2417f83c71dfe0b9c0768eeb00f2097417b51bf82c6058473c81bd02521b1436186c71aaa108499a8103088607bc78784cd2f9a46fc76980e701da08b474982ad1dfd4cd636381290d863554210816302c239e401e81bd00de1b1478a80ef00f21d1c3a48751238a47bc40689cf099a30a46ea8dcf2f9a46fc0f78a9101ea18d499a8e92939f3c5436386c31aaa108435287051e1e5b4c78897bd08d25cf424d8f13139e160c78b84852dba15ecb55865927fa1a1a8dfc18902c6058473c803d0ed201e40098f1da9f61d22542cdf1043a2c92094c12903be4f8424984cd098e140c0988f1d1e8a29742fe8a8489271b1c6c1412f8da2508cad3412983d6049436186c72fa204a41ad8c291886133428197dd180d04a619497d103be07a409286c30d8e30a46218a29099a140c0978129180e5f740b6857f092639ec75e814f227a1d3403c80ef09423c9a249c4390886124cbed8ebf1e5a053c07791beafb7) (q (ReplayFast.packedGroup 6 0xb6418583e184fa28cc24283e09dfb0ce47e74efb86d247247e24ee58876565a75bc08b2a613ac67e58ead86d23f12754c25904ba3f1c79c8ea79d46477c7ec4ea39d363a8679c8e9d82da3f3a74dc0f105aa097474ac42b2ab101a61638069046a48043db81f103f220b41448fcb0c9e0d741b4860b06ca28b2745c1b903623f6c2978fc4941f000c00693268f371e6c7e141c988d2072442d91e908220f2c7458fd28393121404a8071035a0b2c07884690c9e194c30587131d2a10448f4880b093615fc5078fc5036206bc7e88fc305ce0d0c07181e703913a561e496dc9d175e1c2978fc5035e3a267e18de582c63f3a4e7c00f059603c4234806b2481237ea108fca91634f1c7e247618ba60f2c23b84148b8f10e47c4449781c64e043b0931e855b18d45d3415586f258da0a8c15120a60b2482b4151858a0b3c82e413b81de4a9cbaf4029805205440aa816902c639b4737808109d6139c73e8e8300e604ea0aac0291cf2054618286c302a20d6c0b08ebb02ce3aac036808109d6139c7888f170277070409d415182da059c755806d0102058435186a91d760d2c27584e7037e3c4478b813b891204ea08dc48b2e2e17c401a841e80530c1436182ad06b60554151808f0052046c3548307051205a40b1815103ae077c24b91490e0e1aa438486c70d4e061c1b68be70672273c03985c71162096c75b84eb1de5125e38386a90e121a9c7548e9f092e3a840c3836d17ce0ce44e78ea700e6096c75884eb11bd125e0fa832923921dcc3bc87a7236e55946f24151855a1b0c182816302d20d6c1948155054600a414484971d523a7c54281f502a206240cc922b1d4137967568339265a3a9a0a8d017035a06fc0a88ead0ee61e9cab2449790ea00a2156c15505461aa4156819922910ab60aa808f005200fc1838301060a0ab493e81bd08ca3792156c6c702360554156807502dd0ab60d0814e82ab00a401f820f02361c2418383050c7e0afc0aa849701de01e43a387711d2a3a4c0b48e8701022a140ef86c306b60ca40b182ad1d1247247454e95892e03bc0aa8efc855b024c1b481bb2aea0ab40c3449782aa3a8a156c7070d461aa436186a706b6058c1a88be724a9055601486c50d861b1c21086850cf618242e684351d363cdc0aa8ef70bd23cb421397bc82ab039c12d91e1237a52ea014c6c50d8618fc01482ad02aa124424b8421086219ec77d8608892f05540778029055a1b14a1483011dca3c6474a97110ea2203424b846508d611a474e8f6927f93c660148f1905593b960aa828901de48720aac1551dc93bf6144921c82ab0ab414f80290d8a1b0c31f84210c121a1433d85cd2d023bec77e8f37084e0b440aa8f2c9dcb00a4751cea30d0a3a6a751c28923e10ab601482891d1a039c156921c935f11ac401c58313bd0ab636286c705de10844d784311e4900a61568f330052200c21084311e5e3b62401c0291e663ca415682a30d8a1b1c31f8803014e19ec9398ee51db1200e01480731e663ca415682a31d9e022c047806502361b1c180863f029e3a8c01e8803003e016c76c8ee509165b94b8b93571dc63b3403c81ad08d60b348e74ee59d9e1a943138ee52c9e11b476f83cd24f5200e18391ca805319ec014414f80ae051a014cf33055a3b742158f2905463b3c18383010052200c76f83d1029d3b1e90d8496829f1b1436383fd029e4d4c2fe8199034209447638ea31d9a00f408580791ec61d22401c05b0d8a1b1c4014029855a0a8c7678ee505a218fc35286271e663b74215846909223ca4045808f06023b6402083cb24f63b7c8d8802901b611728d8d1b1090a4ff293dd75f0c1e486e40487ff08a146c677191b11dae5004519848ea36301940dc91b09e670ab417789ae9e530ab417780ef135d3c961fe8ed89df710843528289053e5ee43138f271df63ca421582d11e465ebc2f4964f0ea63bc479287a503f254fa78cc29f28661b143638f1380c21012724c05f028d200e1ea840482ab593c79983cd1005053e36286c7003e49ea09dc6c50e120c1c31f925724b2023ca15411b827605a408d413b8236053c18283070d8a4d0c769803f02aa0094015925708ca04ec6f2c1ef0afe127c4ef8f1482ab037c08d8113022a3b2436293431da6053c012802b00620c04a008ebb0d461aa41a58f0d049e3bac12d81f32435046e0a7802500560c1c18083050236379407186a90d4e048e0aa81bb0245379636186c7093a127c6aa411b8d8a4d0c012802b0e0e0a246f2857f0b224ff4244848508ca046c0b18e491d463acc01f89de9c9300f404089df1e5a13ac76149df81de4c4a08dc0750d8a4d0c083803102de055c08d824f1d923c547698f111e263bac04480ef086a0f444ef4de58d861b1c6aa84210d8a4d0c35486a71bca048c0b18ed310ea3aaa6f2d575031206644428e871d1a21d65428080829f1b149a1801d00620c1c180814f0106108433d88750bfa4cec128816d02c23c62542c6c30d8e2a146f284f309f630d26f2ca850d865f646f24a858d8a1b0c5428de509ee392410e8b42950b1b1436186c709e613ec5424f198d8a3b4c7878f191d763c4477583cb09d6174c87e8c3f043a385abeec48b083d100e2758d98829f053c3428e80869b13dc6a7414f8d8e1b149448403060a0c0473d84912fb6055c73780250056) (ReplayFast.packedGroup 6 0xc40d6852d05b617c22f5ce9d1e720b4c89e874d0ef246dc21080bf0bd61f547e680b70a591f5621e843911163f622f5c25d0826001c12042d3884237947e192371fa24ab405a80c1036e06bc2968fdb1f8a3f3474e811f02423ce41698fc904ba49cc05f8033035a3a1c20f85cd0bd609147ee879d101a1f5424d86530afe546a169c2e705a54ab66f28fc3020e052a91bcde51f86041c0da814a8a5b37947e18067017e00cc29682db05ba0b647e48fd11f9606d404592ad23da4f749698fd88a5b009401581ad0202038a169c02b004a06b40718de51f8600c474381b7035e3f6c7e2852d023e0b4c12845f1a46e3f742f88250afb30b6c0189432a55b47e4956949aaf0f47dcab2c32904a51e0e3c187d30f561e048fc81f9065a559412082f325353a9e9ee953091cb5dfc2e988e51d4e3f1aa9fc07f08424502934c42d2ab146c67eb91538b9a5da2402c4292ab23ce23c2c4851fad17ce9ee8fd91d3a5e1c79c45eda7d6038a16bc025005606b407293dd01c612047ec42d38bda17cc35b40bf817e0b0c018824f017e0b4c7ee82d72a7d0b4e05f82c3006249a2061d4c11ed60dd205fcfc905a63f441638fcd005602fc0129400817f3f2416a8fdd090e3f5c2458fd507a212347ed802523623f641668fcb058e3f341698fd1018602fc05d81070066007401596b506d20d747e28515294e1e043c2880508a6406c3058fd322a63f1c0f98733007e4cec79c51b185aa3f740d6848123615ef60db8e88af5f019423593dd23da58de3a59710a43700d420f97692fba106c23284891fae3f747ed96371f92080c7e5860f088210e479c8fd30b060f3490d90f0ac6f12247ed84650842110421c8f391fa6160c1e6804121e253d4404825b0ffe3f1c22881fd2a3f183c7e5523788da11dc2398fd91faa3f5c04a886c91bf06d403393dd246e53bc3a3874b238a1dc40a5800b002641747ee811b1faa11a443582cf0b9a237aa77d3dd1d0e5c447e991e300f210842158fd50bd2106a91bc1b500ce4f740018009000a00fc0a58fc70ef61dd4a0f87fb0b9a21ac7ea85f11fba417623682d723d940ae7e881b502c63f0a209c25d20550b462338494850301041e58477084a173420887fb0ea21a141408fcc818b10ac23b80c5037206dc7e88fc305a2173420942d1885611dc1688413a7ba13942c1841285a3174c7e483432a19031621593dd08ee01ac168808b018a20d43b2913d0e8e1feca7792370ba63f24a0f950d1f8e0ca401f807b20ba3f0c278970f256d48de04582d108ee01ac9ee87650ff620d43a3842b246d53be03593dd0eca1fec41a87470856173491bd23710d547ae21191eaa37b50847e447b781160a2c3db511baa3e103a87dd1b72935222eb888fd2835b5ebc7ec81ad111646f20d6d7af1fb24f7487d8fc9035a06f40dd81bf22363f0a9eec0ef1d41222e4459636a2373f447e293dd05a60cb4a774413a236104a445d7af1fb211a487d8fc909d63a740dd81bf1e723f147e880ef11154c861969320af5f3a84bd781bf1fa15ebeb1b90fb1f925ebc12e921caf5f43ec7e481ad2a2a5e1e076921caf0b1d1c03f577f81da3a82b8bc0ed2efd43ee0de90faaa7f3bf47e851c98bd2094287dcfc3037e3f440e08fdb03763f1406e971704a2093ca9f85cd06523f748e48779105a43eab8bc1bf037608141018374ac6f06f47e1553f81ba49a2a98c6851fb153be0448738a94b003c7e584150b9a5082a4ad76b01163f2aa19c329049d08d611a895b906a001c4ad542b89d63f0aa0cc1011f99417616d941f04aa41747e3540788ce0f34228510f887e2ddc88753cf8b9a4f3c7ec82e11f960b6c7e682e91fba019c1619419105a194c07080dd0e261c547ed858d0af54f3e1708fcb01160b6c7e682e91fba019c16180e101ba03c423687650eba1f543bf864f0ca6183c38987151fae3f6c2be850f0a5e3f149ee8176a65b06d4033832d265a47b48fb91f90022091a996c00b001a53ba993c2e71d463f223ccc2c305b60b747e48fd103f20cb4123879929494c4e15b828b04be2ab2953c2c505160be2949c3b924a509b6162828b04d922c60db8fc302c222c479c5273887a3f6292fcfcf24423f1a90ec6851f99478603680fd01c50b3e04582cf23d9473e23491bd88ce11b47ea8fd71fba1784bb451b1858e0b347e6925f1f95417612d8fcf067a3f2282bd1e3279d414e0da8fcf067a3f0a7b4d1e910165d7a7b1c67b1fb93cce16182c5058e0b2c7e58fc92f0a3f72458c42900d63f34078825f007e01ec3a391c71e663f2416381f31d3609047ee8329091a121c7ed8fd7280e06dc0d988b11f853cce2148fcd01e2097c01f807b0ea220343a787bd0e8e471479985cd1e6e3f7424684871fb63f5c272973c9e6f3f3412f80f10596508417c828b1f953cce23280f124863f5c2438fdd0abf157c24d4f2f81f64fac79c842904be00fc3dc4f2982b23f0a4e7d141019e020a42dc3c51f9d1ee6077807a8f5b0b94243862108ba47d401a852927060a1a3d3c28b252519467518fc903f603c43fe880710b647a4416847700d610ac24d855f0b9a5084a0b8fcb05ce50647e881b51f86094c19e8fce8abf10ac23b886b2486104c4e78fd70abe07247ed42fb8c1e0b1404593c905161eb43d387d50f721d74328838905f53c9616894949e33)))) (q (q (ReplayFast.packedGroup 6 0x14b40908fc900d23f546f28fc3017e16140a985ed1fba174c9968fd105ba0b8c7e68fcb1d524c9c8ea8fd90f3a1feca0687611fae44347e9415381c214b40908fc9002a3f6c0348fd51bca3f0c08380b527ba5dfc7ec8fcd0faa0b7c16c81531fba3f2c3bc85d321f517b629681211f9237947e180bf020e0bac1728fd11f9606d419692668b0b14b40908fc9002a3f6c1698fc51bca3f0c05f81070a5e3f5c04685850bda3f741758fd1036a49322f6c58505a63f1400a8fdb0a5e3f5c287852d02423f240348fd51bca3f0c05f85d3265a504c7e8860f05c63f2a2c2c0e10a5a00547ed8de51f86041c05a93dd2efe3f647e687d505be0b640a98fdd1f961dcc3ff85848a5b01a47ea8de528550486090852d05b63f34bbf8de51f860b9c7e881b5279d16161698fc500d23f54287852f111e3f5a296cde51f8601a47ea84eb02420b6c7e6977f1bca3f0c1738fd1036a0b847e5808b017e041c018978682430b4c7e2812100660074012802b00623a1c12782510bbe4fca284c4850b09118e24282d78a5e116a08fc025005606b407293dd01c611fc7ec4015806200547e4811f05ce50cc00a8fc9023e0b9c6f28fc3036e01a47ea84f105a63f1405f810705ae47dc04585ea85af00c4231411f802a3f240188fd105ae047cbbf8fcd05b6118e2f985cd04a1047e7e8850900d23f540838de51f860b5c95b877b0ff61dd400a8fc9036e13c41698fc5023e019c05f803123ee0b3c0078fcb082a0b842e6846304ae3f741a586e70e2a274a284c0691faa041c6f28fc305ae4adc3bd87fb0eea00547e481b709e2019c05f850923ee0b3ca52450985a63f140908e872efe3f3416d86690b9a17ca16bc0151f925f647e6977f065237947e181b70062094c9e7824e802b01a47ea82d71fba174c6f28fc309e20b4c7e280bf002a022c0598fcb265a0da47e84015802a3f34753850885af00547e68de51f8606dc0348fd509e202fc08382df05ae1fd4231c2d31f8a00cc23140159d425dfc6f28fc3036e01a47ea84f105a63f1405f803304ba00542e98fdd0a12118e045808d1f963f5c2438621030a118a284cde51f8602fc0db80691faa13c408387f4802b4d6400a841485a701a47ea8de51f8602fc044875b1f9a5dfc1698fdb08ea5072169c5091fba01a47ea82d308d219e47ec42d38a123f741698fd10e4600ac3ad8fcd0caa00940d6977f0bda038c6f28fc3035e022403380bf020e1d743bf81770a1e464a169c75b1f9a0b4c7e48de51f860cb4296475b8a123f741698fc91bca3f0c0d7808900d23f5405f8107004a00ac0d682df05ae17b407181051fb211a47e7941d0e723f6c194832d25263f422f6c5091fba37947e181af011201a47ea8067017e1194243848d09021d947eb8fdb1fb21fec1e884f10852103a296c6552efe14b40348fd5004a00ac0d6846508d217b232ad77f0a123f741698fc91bca3f0c0d780691faa02fc0838033035a038417582e51fa23f2c19687830a5a05dc23a846f0a1e3f6c7eb84630cda15f2284c2d31f9237947e181af011201a47ea80bf0ba611dc284875b1f9a5dfc47286551e720cb49378fd08eb714240348fd505a63f242e98de51f860b647e584eb0f3114260348fd505a63f242e98de51f86041c012802b035a142407293dd01c63f6423f847b1fb622247eb450980d23f5423b82d31f9237947e181af0112019c05f9201236e1d6c7e68ea911ca14244ad8f388eb737947e182d31f9219547e7832d1fa201a47ea8477035e02fc0448067240220b43ad85d3035a1e4a32ac0690caa3f523adc0691faa11dc1698fc90ba637947e181af011202fc08383290e7217ce0348fd51bca3f0c0838025005606b407293dd01c63f6423f847b1fb64d2c7eb42d380620b4c2f9977f1eae3f322f9c2d30be600c4ab2852c8be701a47ea8025005606b423b84691fba3f6417491fc85a717cc2e685df0bc60b4c0348fd51fba195623b852d9bca3f0c04481af020e02fc39c42d380d23f547ee84771bca3f0c0d7808900ce02fc0838033006206b419497d91f9a5dfc127976b0eba48040708fcb0efe20b40bb850f27da118c7eb860f294e19549978fda80d3273c79c852d0b9a0b4c6f28fc3017e00cc012802b246e3f241968fd100d202d40db81af1fb63f14244836928023f2c7e681f904ba090c8e387472a7d01a66f28fc305a648dc7e48fcf065a3f444e78f39111614b42e6832900ce02fc019801d004a00ac0d68e8724de01a47e6886d07723f641d693dd0e261b94b5a85dd0bc21adc7ee81211f8a02243b14069939e3ce4445852d0b9a02fc019977f04ba01a424591410842283c3ad4069817e5dfc445852d0b9a273c79c825d1d6e3f2c6f28fc305a60cb47e88fdd00d20224756526f85ba0b8c7e68fcb2efe097475b52378bd214b24e7c441006600744e7488b8a5a222c7ec846d0bc23f72445c03308ca4b4a3eacde51f86009401581ad0fa914b6019852d083d1f5693781051fa249541968fc88be3010409d949d1fad17ae1b48fca8a5b37947e180bf020e1194244848308fa3f6c7eb8fd9036e02349ee87f51bca3f0c24484e71fb50b4e16984891fb637947e18465036e11f47ec93dd020e02fc2418fd7011a1ce2169c03322820b4c89e874d1d3a3ce42f58fc90a5a3f3421e8fd92efe5c44ba38fd28a5b) (q (ReplayFast.packedGroup 6 0x1940d680c11fb2476c7eb808d018a3f5405f846f07a2097c33c8fc71f9e3f74a0b922126ca0cf416585cd1fa23f0c0da91ed23d210b420840c581823f6403881ad08fa038c01785e9253d02fe0608fd900e206b422680bf1fb611fcb9f80e31f9619e47ee860f0cf219fc31488f0817f3a7479c842d08de02340608fd9004a5dfc74e8f390cf23f7416580bf0e6a48ec2e6803f282e3f1a05fce9d1e7206e47e880bf2f0903060128e9d1e7206b474380c51faa11a406085cd0bc6179c2ef8fdd0596080c004825f1f8e3f3c328922126ca0cf4329864f1fa20cdc7e1860b0e2a1adc0da8fdb0e7a3f5c242852b247d0026bbf8e9d1e721d8c01c8009008200fc4358fd31f8e1fe42e481fb0f7a49ac117420388d23a7479c842b2efe1d1c3a891c5101a157a060c0c51faa00941778e9d1e7206b4a0b8fc7007e097c3b1874f0f7a3cdc1288203290d00967e68025243a3f640608fc905b603162f485ec818348747ec8fcd004a01cc0d685dd018211b42338fdd1fae0b7c04a80e281833f347b18fcd0eba0b547e582cd243a3f649ee8e9d1e720194060808b23da47e4a4d83290bba00940398015035a0ee47eb809501c60b740628fd087733f343ae82d51f960b3490e8fd927ba3a7479c8065077e03062ee82d51f9607e47e78fcd004a01cc3ae81ad018240ac16e83b901c619ec18580951fba0a247eb860f1e49177616a8fcb059a3a7479c8fcf243a3f649ee8fcd004a1d7403284650912120c2458fdb1fae3f741df8163036e3f0a1dfc60f011650fa16ace9d1e720b547e7825b1f8e3f341e283be85ab48747ec93dd1f9a0094039875d035a3f3c2ee92590eea1194244848309163f1c7ed8fd71fba0234a5d82d5236e1e0a2eecfcf243a3f649ee8fcd004a01cc3ae81ad1f96022c16691d523f246dc3bf85dd01c611942448fdb0f07058ca518fc28bbb3f2c04a88ef0bba3f5a3bfcfcb01164f7474e8f3900ca0b7c16e8fdd1fa240ac82e45dd8bba17843168fdd0c1e23c23bad21d1fb23f3401280731d3a3ce40d692592572120c7e98fd7056b010409d40258d0a3f543ae8e9d1e723f649ee842b08d200947eb87f1248503161968f28804b00940d6809524aa3f247ec8fd51d3a3ce433d8fdd05aa1e4c12d8fc7018a0c1415a9164818b3a7479c867b1fba3f6416a879304b63f1c3408e87077e3f2c0628fdb0eea1c44155822d234e5cccb6e47759d3a3ce416a879304b63f1c1df8fcb018a3f6c23493dd0eba54749a28fd2877f0b64a7240259faa1d7474e8f391d0e0efc385870f0efe1e1433d86851fba3f643ba8fc91ec25f343c185e70f323f5c2428fdb018a3f2c78c80250d6d1e6674e8f3908564f747b492428eeb0a242328e9d1e720b543c9825b1f8e0a7c7e580c503f21dd23c9ce9d1e724f7474a4785860a1dfa3c1d76b235a0afa3bfc85b2b990efe7ea8e870efe573434083be8eff1a04144875d08ca3a7479c8e870cf61a147ee8fd90e220a841558fcb1f8e07d406287759e4a3f6c3078784877f0efc7e7476388561ee209dc43102751d76a98885b0cf63f743ae8fc90ba63f542e6876327623f5c23980731d3a3ce40d693dd0eea0b6492c830b09120a7c7ed8fc704b600fc21a858329691dd69ee867b1fba1d747e485d31faa17343b193b11fae3a7479c8fcb0eca46a47e9476588e61d923b1c75d1f9219ec7ee82d5087a10e47ec8fd30ec606b403992591f961734bb48fd908da4f7474e8f391fae1d961e6860f08a258dc40047638912120c7ed8fd7011a1d8621c8fd31d3a3ce4bde97ae8ebb17340d682db290e1a043ae95cd06f25f323aed50d28424f023add19f04a103fe07f910e8cab03fc62d45f388d2108c95045859faa3f249ee8ea31fba121c2468fd71fb610a474e84e51e721614b9e420385de3f742468fdb00d64f7423281fb04063f1c7e582c511621eda2f6d21b23910f26244841f086a4f7401a83c907b63f5c233942125063f2c93d8fdc8b8f54340828fd90a5b3f3c194833d06720cfc19b8fc311be3f421efc25d2efe1d2c03f43439f8606d43cd412188ee0b2cbbf842d02423f2c04582d71f923aa4aac42d7885a4884a798fd1067a3f0c27581b52e5d0486165977f024250847548fc885a710f49d8932307be19fc31241538b46172a090c42d2ab246f208fc3d30b8d02fe3d281ad05ce047c7e5860f017e3f542f494ad1f8e4f247e68251005a486c4368fd8823f1dc4bb5832906863bec7e140bf87a21f8c23993e480d30054016801b005e02547eb846f1faa178421e94b0804b0cdc7e74015806601a47ea82d31f8a0054232847508de0b5c7ed4015804a00ac0d680151fb6054c05f8fdd091a038c9f5812102a600547ed811f00d23f5474e84291e7214b42c2c7fb0ea201fa296c0691faa10a405f8fdd002a3f6c296848d05a63f14019973d05af0b5c7eb4121817e3f740908fc9002a3f6c012802b1d3a5b9479c825d1f9902fe2f68153002a3f6c01282d31f8a16147e692871fb214b46f28fc302423f2408f80bf00d23f542e9932d1fa200ac74e93fd077a10a479c84852b9a502c12d8fd70ff23f1c416829f2a3e193a2f6c153002a3f6c01282d31f8a16147e692871fb201a47ea81211f92047c05f8e9d100916160348fd502423f2400a8fdb02a600940158e9d269a3ce474d8fd882a7) (ReplayFast.packedGroup 6 0x240728e9d1e7237947e18fd1036a000ca8a8fc88007004474e8f39000600fc7e3800d83f60024066824e800737947e18fd1036a3a7479c8065001203948e880111fa237947e18009019a022c001800d1f9602fc7e381fd024203143a391c702764d947e4413b865a0902090c009019a3a7479c825d049e3f22062c00901ca3a7403b8f38817f00446f28fc31fa23a7479c825f017e3f2419688cc817f5254008cfd100223f2405f80891f8a02347eb808b1f9600240678e8728423f3c2ef86e9066e1adc29894fc817f37947e181b5001203940668e9d1e72019441a91ed0e8e47a409d80bf02423f347e980c504be3f1ca5694171faa17342f9413ba7d60022090cde51f8606d474e8f3900ca002407288350e8e033c06480c7002a3a1c05f8fcd1f9e0cdc19f81211f8e3cbcba38fd4824307ec82b40bf9d3a14b479c4011865237947e18fd1036a002407280cf1d3a3ce40329515263209747e38fcd020a3f64005c00b106a47b439c874723f20014008971100f2091c7e9842b0b9a4ac47ea400b801204147ec8de51f86039474e8f390116002c7e5814b257244f47e9874d2e2101a621a807e807313ec2808cfc804b0404004c0391faa01a400484892f7a3f6a004c0391faa3a7479c802500123f2412e8069017e3f0c0da8fd1035a01cc9ef8fcb058e5dfc09087470e9e471c3de91d505f21e9c2e682891f8e469c20f40bf817e3f6401c8fd5004a00247e482c71d3a3ce412e8015035a056419481210e8e471c1208245000e1734bb492b11fae04ec7e94121817e3f6401c8fd51d3a3ce401280091f920974bbf80c500fe3f4c21092c080d302fc7ec806900723f5401280091f920b1c74e8f3904ba5dfc0908fd3008210c491d8a0f011a46c2090c06900723f5401280091f920b1c74e8f3904ba5dfc03283d3024247b40468fd70392173450781f9884244c20e4c0391faa02347eb84832561048601c8fd50242450409080391faa120c7eb808d083617340e441219d3a3ce401280091f9210841ef40c5808210c43dc40bf8cf2031401c8fd503f202fc7eb8fdd00723f5423e81ad00e60314101812127be3f2c30780091f9201a401282c71d3a3ce412e949323a9080e05f8fd7011a072401c8fd5018a07e62e6978c839301a401280091f920b1c74e8f3904ba5dfc032823482433f4423e81ad03723f6c972858d234215ea062c039059902fe01c80c11fa901a605f80691fb102fe05f8fdb004a00247e482c72efe3a7479c825d1bca0d0c7e880391faa01cc23684671fba3f5c04a912c80d300e47ea80691fba11cc7eb80c1887a44c2034c0bf1fb600940048fc9058e5dfc74e8f3904ba37941a18fd100723f540398069225902fe01280091f920b1cbbf8e9d1e7209746f283431fa200e47ea8073035a11ac23c84711fb23f747eb82eb23b500e601c8fd9017e19e47ee40bf9d3a3ce401280091f920b1c12e977f24d100e6204802500123f241638e9d1e720974bbf81ad1d36161421584691fba00e47e5809305ca038c0378fc30182226c05f40c1836a03147e8403980123f2474e8f39004a097416384692efe10ac39785cd1d363f74204858503f200e47e882eb018203147e1931501223f140d98fdb0e46510c1ef860b0f5209c2062c015035a3a1c0d781b71f8a3f6c33a835f0e22066c2928186818300247e4808b08d23a7479c842b004a0b1c12e977f017f019405f403980123f2404584691d3a3ce42158025058e0974bbf8065007202fe41a9784807306d47444009804a5dfc74e8f3900ca02fc16182e905c20b9c7ee8fcb1fa2022c0608fd908da00247ea842b045e3f1c0fd865100721734329864f0e2a183c7ed8fd727a207248f58fd280733a7479c80252efe02fc16182e91fba0b847e580c11fb200247ea842b045e3f1c236808b05ae3f3a004c00901823f6405f82e11f960ba47ee80e1004a5dfc74e8f392e8e17a47e993b10eca3f5a004c0bf05d23f7401280c11fb20b847e5808b05ce3f4416180d32efe3a7479c8421045e3f1c090800905023f52004c42108da5dfc74e8f3900121734a7980c503f601c474e8f39002a00e402080371fa60fcc118400984060022090c025017e0b0c1708fcb01823f6404582811faa092c09042819d3a3ce42f4876107923f6a090ce9d0182102422540c1817e0b847e582e91fba0094bbf8e9d1e720304210822f1f8e3f3c21e84431faa3f4c1408120859b10f47ea422f807e097c03d874f0f7a4a9a060c0c124723f52060c0bf05c23f2c04582e71fa20ba47ee82c3004a5dfc74e8f3900ca11dc060822f1fae587c1ea910d0c165ccc2008e8b00c248047e387ab279108be05f82e11f960ba47ee80c108ee0b9c7e880252efe3a7479c8065045e0bec7e3424b9d3a3ce412f8fc7045f07ec9e840c19d3a3ce47e98427018202fc1708fcb004a0bbc11794f326263f1a117ce9d1e723f4c2138041018202fc1748fdd08ee0b847e5808b05ce3f441618025045e097c7e381211f9d08bebbf8e9d1e720316829923a818302fc1748fdd08ee0b84012977f1d3a3ce42e685df049603147eb822f1fa601041e5842701824d3a117d6812c3d03167ee8fcb05de3a7479c844d0c1e18b40608b07084e3f4c9e88fc7056e0a2c55d40c19d3a3ce412f8fc727a20a047e940bf80e20094bbf8e9d1e72))) (q (q (ReplayFast.packedGroup 6 0xddc1b6502f94663812815c5030a022e32608cc1115ae400e10d821d16d13f7627e850317513f6e6c7854714e93f6662284f7186d3f5e24686869fab1c9cb7287289fa713acb9e42c581160b148f64fd184fa5cca7e7c4e509ce40d27e6cdbb0c6a2e927e5c38114e93f26bd185749f8f0ea43384fc58cb21c927e1c6d30ab646027dcc0e90fe9194e32983b29f6b0874b8944558d7a11527d9c6bb2ba93e6607d92749ed3168c35b4f63890e116a7b0c4cf06453d5e12e84109ea7023c15b49e5858e03c4b53825d13c93d3e1d9921124093ce60198021028d3cde376835a9e6715040c7878b0f0e459c8b995709e5f216c69b4f298c62371a792d5f91b693c66387870d07c7172c0a983e29dfb04c4af04efbab161e2a26fd77109bd3ade22486869d631b443658cb49d5b310436e8cd69d533824721413d827a050c01b4ea7ad7245aa3bac54b0ee91d8e08187628e731b4c39c4ea38daa5a725f3c54917cd3a8631b975698b71bd462d4a1b81ba286a74ec54726f53a6e2a281909d2f11bca8342e18d4a0b821f9c06d07e50a9e1539188932b07944ca4e9581ce5de2745c30525293a260688e969d0f1394ba14e2b8c6e5cc2011c02f0045274631f89d09c0b152c9c34331832e0cc26f5c6372f2137a604397729bcb03e49a94de38dea578a6b1c3a52df91a5e35f869699fb18f4ada4c5b8d8257c2583c6352a89286e1cd96fa8047006c0114a0f8c6e5aaa4e8c37d2a95273e3188f4e937f0ddcb1645ad8a7e509a18bc3170b59256e2a68a1a91e3352c6b1855d1ab120be417955a91df1894315848b1f3123961bb96ba91bf08b411881fd2f2d22c607a9352913710dc963488f81ea400a445c05d2315043e0d7810e81370a3404d4889838a4f7a436c2e50c424d9a435c6ad29b5216e42d842d085210947da485b90b610cc2178fb890b7436421a8fb2906b5404864482d8a9e1642170c6ab0d660b82402c2e704a91fe62a689be8fe318fcbd647d58f9e0cba3dcc55d28111ede32f95268f5715bc98f47a78c7e0c142ef954a8f3b1a74197479b8dba1034b964799a32205623c9c54f23221e16a4c92eb09b51e0e37390ed062a0e8caf2477f8d76577a3bad3b32c3e4e1a3b5c5952e151d96362902e8ec7120400247618d8e4ee23aec3a929511d166ee92a882970df40a5473d810e019407395108e73166c32285d68e6b0deca78472f8d7a1afc6a14675850a0832337c2e704ad194e8c2832e8ca31b44b54447388e658820a9c63902a518b63cf82628be708742f145f1a122109484745ed90221b046f588668bd7011c1f5976d0139178e36088650e0620f43e485e28bcf18d411088390f82178ebe985ba8bbf08b4118863f2451177687592e08b8f0aa4b078883130516162f1969a8abf1b942b5866f0e4914b636691f288e70f1cb728726882310445894097812e0a3482a4411a6722c2a200c6592a4d0fce07d946e816f1fcc3a4840f016e01e21efc47b08b50f260858768877f11c49f341ab80ba01640d543b9901e1a542dc4343a4ee510c1b6433f8c765862034c37d00d10cde08a81868663045417dc1bb030d0b86994841a85bf121ca5542d79c12395a16ac21d04820c9a167c573059b07348d042818c7609f41bc82be84e320e43e094790b7509b63188da6849f1b04884424b98922b345b095211895091e32b89d0848b197497642438d2a4402117d69f045e1b3c3688ca90d920e8c3934241a88e16f211fc05d00a605ba117c22f2d3d08d67a9836c845f1b3c366865f1c09080e04a848527f5072638683c6837338142ae8e2a835b10342ed414b860a0f1a09dc637272e5e043124121ade607a4071410589621d12062c76b026d00961bd8024817f0cc4273886080ff0e14ab54025a72200946f140698c7e5e72012d6272d7900560e6857a802318ec13e862a801b0dec363932a80171be435f8de880131acc3558348800f11ac0dc8834800b0bac9ff4003800600240808f331f99000e0048003239e4faa001c003000e3f240028efd00123a7479c91af1f8e097ca0c4005800a01a43a387a51bca3f0c0d78fc50006001c7e480251f9a0da47e5925f03ea09b2002c003000e3f240058de51f8600240728e9d1e7201948e88005007e1ce47e383290019001e74e8f39000e3f1c0f9800901ca000c00880150e8e471c12087a5004a3f341368fcb048637947e1800b06d208fc0d78fc4800f004400480e5004a3f3400383af2b0600560088068800f00947e68011000637947e180091d3a3ce40058007035e06dc7e28fdb27d601a43a391c7002a3f5474d8fdd24a60ca48d985ea802b00246f28fc327d606dc7ed81af1f8a004406780c9018e3a7479c801500fe02fc2f88fd2817f01841e9803703e2090c2e692b080ff00249f58e9d086a3ce2034c00927d6039474e80691e71001e0128fcd002237947e1800901ca033c74e8f3900ca20d48f691d124c61d1c8fc800700fe090c210840d0b9a10747ea401180123a7479c825d2831002e04580891d61000e6f28fc3001203940678e9d1e7201947e881b500063f340828fd900223f24196931900163f1a008c0031f9a00447e88e9d1e7246b47e3803f0012171c6f28fc3020a3f640da80e500ca483cbb582051f96179c167874b29dd000e0088e9d1e72000c12f825d02423f1c0fd8fc88007) (ReplayFast.packedGroup 6 0x5d8c47a8e050b224a1435589390ee924d64aa8019092250e449a90570a9612e4386894f0a720d8c315494f80321244a1c893520ae253a4aac9551269259e1b3936a92ab12442a586c72305253e22c813d12730a1471549358dee35f4492cd6909f6354a47ac0190ace50ec3b188318ace1c92248c6f90dee357c31b892511ea356437e89390fb620c449a82ef0d0e12444a7838328c64a324a7c9390fb61be43d683b319bd24e637c89250d321a3443987cf0dde35848ba85fb07060e8c57f8d5d22ee31e249ac6f90f5a0edc66f492f8a121892492c6f90dee19646af48f58df21bdc6af865911ea1aac35786f90dee357c49280dd01c20e9414193ed006608d2492c019124a1be44b7892f0e5615b407186f71abe18dc9fe918a925f006449286f90dee357c47a87ad19be1b7c6b0896f0d1a0e0c1d380e3094a18dca9c8686924b1be437b8d5f11ea1aac9ba87ad019e0c2c75048f58df21bdc6af891111ea15ac9854911874a19b439348f580321be447a8d610f5a337c37b8d5f12de1a6434686590c6e4dac2fd8aff07060e8c1d38d5d18f2038c11d918b065e0bbc98748f580321be43d68cdf0dee357c4b7868d0cb218dc9b58383074e038ca9c918a91a716bcbad47ad8dee1be41cb87ad11a6159c6af936b00321eb446985670df21bdc6af856b0ada0e5c79e86af20a60a0c0f680e291a71be446986f71abe1eb447a86af0d561c748a6850927e923d637c88d30dee4dc46af48d38f5a0e5c79e856f0ae2234c00c91650cb218dc46bc34f0d0d234e37b8d69233a38dc6be486b826229623d6c3970f5a598c0c18019072e1cac79e979e8f5b1bdc37c928d1abd036eb1086a30d5a0e5c39583772a8e598c2a487ad0a65035e31d871080db1be4883401980da006443589710aae253c1cb957a804f0f2c87e401991ae259c4358019004e152c488402780da21ac4a788f501b6035c2ba9620803321ac00c802711a6180c118892524bd234e469886b11ea253c0b4806d01b6035c9d383bb29c5249603683bd0cf61a041e186a30e4e253a48ac2591ce924464dd923291fb3e1c7bd82591f35234e4d1886b136522e68c18192915340447a6825b2011227620380ac90d707ac03647438a92460a2e3c54b2741104e12d902685530e0c7e140d986f65492064d1c70e8e104a039c50f08b501c632097ac80df1b14320911680db235c037886b122a0d5c4e680710d9a171c036807280e301bc06c89c880df2454037807080e72454038d4df129d01be2e3886b122a0d5c3a186d900da537c4fd406d819201cc03684a108960f9c435891503be05a415489552cf621c443c88390fc20ecc1c1806f13e24244497406facf621c4038806f0dce4dac39483510b161ad418684db113a249491e8c22913b1f0441c9091064622e409889b48e87036448a94df13e9171e064886b0e26253c25081691312036c06b93a70afa20b2154c603019108e61c082b881b317f4064c2a911a62444064821d12e617dc48a8315122a0aa44698911019208744b986c5043223f4320820f00e201bc06c838306a21aac47a85cb2a6e4e1206cc86b122a0d5c15488d312ee2444064821d12e6086447e94df1306171c32186451fa225ea064c86b122a24441ab960f0552234c03980710192036437485f712e63964b7f897b0cae49aa06cc63f12220aa4b0789770c1259ec43887c1064e537c1bc94eb11521d844a740c990d60aa448a83572c1e25544888de72f5225cc06480d90616009c00c822b00e2234c179904b00de40840368f7100e6418444e83290bee25dcb3d85d30d9a08e443890670e861f0433c81b5064e4194a0281091321245649c82a9122a25fc49a891105520064013896d29a20aa4469807300e201bc30085fb12e625dc10e823b203e414280ed0d3206d3d861878f609e6f165416a4e3f816a01e24c4c4a10c0638fa49cd28110d5245679b886b9312245443586cf00de4074092807124d20d1c3678938a4d325541c1937e927354a449c486b934601c4037926910d65c9c89a5075a0ea41b2934c95501b2035c3039123075a49a42fd926f070a5842937c2a900e225dc9df88d2a4d716a42fa52698c0e56ba933c6e10de5498e1c293bea4bf01c403689eaa0eb174c83a5255850a0dca926c05f2dd9490e31d9395273148fe25c90f6a4770dac35b501d80da407291bc55309c148be07d959709c148863738193243b0e8c9b5521b8a022d72909c05101054846b2897d6a167183c859520f81225632900c5490a9e130a88dc7070b213fb61458fec801f5cbc007911a9fcf021c0468fe68a5714ac24294fca3fb0c5411a51f986f20db235fc6bd0d7e37c2758c6cf1d61027e23384952426027a8fbc08b010e02347fa51ed8a9e1382869c4e709d6434a8f5c13d09b9475635b84c1898212fc01b51d38e4e15f28e8d68914cd2cae27b85011655473e021930c930f261c4d351c988da126a8dec053046146de0e08590a36712846e547638e521d8c2c851b18022121c9ba51ad80b208c28cfd0f70d6d462e2528686a31318ec2d8827b0c4d46161bc827d245d4606360854702622a6a11ac23506e9418e0499062a2d702248e9510f89ce043a87dcd351b160fa46db50d98fa2079c00250918b2a08742de508fad32392a82ec55b0ab2355a82bc5af0b6204f2829c397206b)) (q (ReplayFast.packedGroup 6 0x12445c7880f22ce3034239959d18f9036e1bb86c70a9e036c8c189bf2f66079487b8187066e137a530c72f11720e5c36393310a760ddc53091a112f212443288b058d761244be28c7e8dff124460786ff172129861cc917c93f71b1cae148b99a7222e466c484d8fe221324e6c1d725d522e645c897906f226ce4fd8d3292f318bc39787611a6627ec6ab89f4917325e44d986bb0e5e22e45308d5b139a5e94582854516012c16bd286bb092235cc930838323422c126b9c491171a1bfc6b94d5b89221b3494285452d51298639788b9109a4b5245cc6bb0d8e12449c1853b0e0621643f088712cf6298427d88b9076529866f38d72939b124460592e1181d26ce4bc89cd1ac921363638553109925e639789b303be24e453097a51406356c954897923420e8c95849798a9e075c363938309222e444bc8b7b0d5a4baa6adc4910d9a4ae4b544a618922301c6048a250d9e1504b5449b38e5e24e46ad81df14c215044d952eb978204827e4d481059e3f22970d45b24c14b5651297a5140522e6a2d8d50903b207428f484d86f622e2239c6e706a611ca309c837109a184a969c72f14c215142a08d6512da356a95cc93925514ade0f480e2a5631244bbb96a892734e9c0a18938936712444d996a8a55b382c26d47638ec61c92954c5411a5d4a9e52c85451a6144860669120a54315b43945293a5262b1294fc3e7246d4a5626d84d9024a2e141f39032a527088455652878dbe1d8c105528598165ea45c65281ad1e13ec5c4527bad8e302a939d6411c09073e0b781cf02b149be6b384fb1aa149ae0f6912ca4d339642f94bb38ade1caa181c309060607648968bb301c545f68d086089c630e5c79e81e11c6207449b19063a25a1c9a718c3971e7a07840e8912d1a96514c39586ab08fe3a84be34d4b872e352cb104a658e4e1abc8294a5d94ca13dc52e461fa2be061c18e861e81b7159c06d4d4f8d9e5aa2397c72f1a552f3610d952105e638c24b4c6df178219649838d5726d6082c1d390628e5f25a46a78d3322fa1cbc2488bcd0922355c4fa8c030be62be2831c575019e573424b40198032418a907c019241d475600c91d489830064260476380321d8a8f5c01923d5436600c90d8911700644454fd580323f5209ec0190279239600c88e491df0064477488980322222239c01908e5177600c85dc840700641014dd980323762090c0190241091600c8244a3b700648ed525f80325d42002c0190009125e00c84969ce300647384dd58032375292cc01927e5373600c8dcca4af00649c44579803215e2921c0192f4148ce00c978aa3bb0064bcd51d980325d628d2c0192f1d45de00c96cca2cb00648ec512d80324e02883c0192dc9440e00c9752a1fb006488150eb8032563a1cac0190729435e00c91dca1a700649ae506780325ad282bc0192d75414600c946ea06f006492c502780324ff2808c01927bd402600c93ee9f6b0064a004f7b8032495a7b4c01926ad074e00c81d29e9b00649a64efd803244b271bc01922c9038e00c80e2806f006401b4e0b8032435a6afc65904fa357a6f3c4910ca135ce63d8cb71acd355e32c937504fa1acc3559309229214243924d4f92d235526a5d6d50e4d25a66ab85fb2322353c39789690ace35cc25584ad1a9535ce2488c0318e62be44e48d3492d30064105957b074e07a44b493809adf087457c4d61908a5c2a6a7cd5703be1b7c397849114c230349e991910bf631f45818d4f1ade0c3c49f86dd095608ec3df95d30f96166c197936d1ae1355e69c81df1a661cbc24889f11aae2164407887122ce2964a748c029abf234c3924d5793ea27ec6a3c6590c3a09f49ba88d30d561c926a0c5672cb934fe4a7937499cf159cbb18e0b0a6d2f362fd89fb170a203c41d8d352a421044a8b4affa9ae34fc05745f5a26217d24fdc635170927d63188d3693e3151c52c49cd89f6353a30ec6590ace20c430e928d0d5a38ac1b49762939308742ca830f2d1a57224ddc44d1bd526d631a8631172526ce3678d4e93470064b79935f2be526461ab912291a74c244698e2a931318dc2d48deb2f46446422d80351bed25ee35694fd0a564c2a3d6c4f71a591bf61bc92428923124437a8d3a8d2f09f48d280108d2b02c4a34805902a51a2627b8d5689231bdc248868912f61a546a286972af6159cacd8d688d2f1bdc3d6869519ce0e0c34b849112f61b0c3fc8a630d1235141d18c811dfa308a34bc97b0dbe12442b3883100321bdc34a897d12f61b7c24885490ec51a564bd86df0d12124434c86fb0d2a196431b873526d6180441883a318061a5c37e8d431f6a2bea37ec4f31a591a5e6a086fd0df6359452f8c7b25aa5efc34b893e92f71a2437b897b1bea35f24bdc68912f635524c1cd47179a35ca4bfc01909825d5401b497b892225ec30ec5490ace1ac435585330c3a20c24bdc4910a92159c32c86370e5638ac418835d2b5925de4a786b692e707c49eb49718b4638aa344c689274e124249ac557205d1a26248854b09721bdc092893509b20f9c4b38c230dfa1bdc34c86fb0d120c8c3e29167107a0ee43008d7092cf006436f854b0972050ca1c86c720ae25c435b89670a7125c600c854b09721364a1c86c707aa5ad47b4964092db1b7c4aac54b11e9253e00c90ea926b12440a18935127300642a584b90ace) (ReplayFast.packedGroup 6 0x5bc25e81d702b104361e780390219429e2a792d299c3153c26c84bb236644ec2fe92e6821b1b4437788710a9e1aec0868125274e13841f3923d2772429a086c6d10dde21c43e086f70d760434a228631247a288c42c83e70a824ecc5ff43cf879e3382853c6f72d2a21621e7c603079d293e49f8a4e879f00e49c986f70da233cc31896a88073077c67880390da233841e795da896f12e48b890a6879f317c1f3883928ea35c467943138da21bdcb54410da88a300200bc6d10dde21c43e09445025e012443787cb061e5d7442786f70d7618c42cb93a5247a085c08692d10ca2219c1898541079e1cdc00b84b70fde13f41f5410d80921bbc438884f0dee1aec2cb93a5247a085c433810d079e4acc95a53e7843a569a9f2c40d0bb14f7ea86969b0d0d4f76a8682552d3656a29abc25d26ad4f5ea228c1ea0ff41fcb0b821b16ad21461f38850a79f4aa451e537984f2531a9b8d37114d5060620d83dd09b100ae015818082470c7409140c38742030a8e7c0eb239d472607891c89d5b1b3c756409b81ce026a121c68d04851a5e1bc86969aeb036c6ba4fe781123f9a35fc6bb0d7d02fe36a80be8967044425951778dee4de21dcc6bd0771440e79e9102876b15141da4e71811e39c26b1c0dd1ac5090e37d8242812f0bbc04b4dcda8e2373235cc63b0d7140ae360968c871706d41c54fdf9fbe37a26eacf2b1ba92eb6b5c9176970f289c2a08c1a94f72e1c8158505175929e653d850114f14f2631f8760a77f46d46d646898d1213f42818dd6a773294c2a08d0ea0130e9c1d29008a74329cc2a08da69cbf397c6d853958d76203cb54883b0d1e1b3c36885b919594e267058baa98f731ec5855387a52a29ba8bfd17f17a14e06a5c91d126f715046c24a3f947e13dc5205377959e1404b255365a6ca28129b8c53d14d94d962a08b0ea6bf5424538535d944e151c60b535994e6151c6c64b058dea2c129abc2c72ec147fe1fc805d09c1326e8ff8c9aa69f31442808c2ea69b1b443668cc6a6975a0c7235347830614e26adc37d0c7e356c74553459ef60a7c0aa418186f200cc00e917720ae09d40c080e2a67328cc29b532f92563622985d30b1b114cb6b2b9608a65715b439552db8d9a4b6a0dcc1b90ab656ea2c0c5811b594ca66fc85011ca130c6b328c30a64f56cc60e5319991a150c6435315947a1514646531394ee151c6c8530f99d6151c526530d96221514502530b8a8e29ba984cc870a8e28f2976cb0b0a8e2812975cc1709ee3062970cc2f09ee30f24f8c9f1167d4b6e36786d1195d38c61828e30a5ab356c15c52d38d8e4e0a95cc0f505794ac65c286331a6d187e0e3861ea553150464552a18a0a13f46ca52958a82368a942c4fd1639498627e85031b9d46b62818c9ea2fb2d4437383ab024145761c08764a0471b3c3668c3e9f8f5ccc971866b08b52d461d48665295116861fa85a0965715448ae4a499492155cbba4b058dee2d42581cb2b160516862d083fb1609379e7058d77827a52126b9c54f091a16426b8c3f718bd29eeb1f8a7a9adf5b745194d5ba5560af26a6c5591ca135262d3813c8cd30b6c3344d43819e037c0f743ab8dce0eac9504ce5a6ee0362671c3f121ad337e2a4871099bb5084a0b82b89937423c7144c7d8d6214ca63dc543162131a6a5e8acc8f4f0df43d34c0d87560ea41a44bf98d8e1ada58fc6c709721ada582c6c71c1649621a4c49d0946038a0b2c16506912c0e58e84fb163d0e7e1cf83a101c52c062bd81c70a712bb615c91ad05792b6601491c293eb27d46994ac5af2a136a556c61510b11d1625c87448abf157c7e38a5a94c351cc246952694bb0c541c895e52bad00160f4800494b7075c95b48f58a9223d251dc3a301b1280e1c18c62827f04fc01b4473873211ca3a2c6c70e8927c627d8b2c939b0de4b8e49b5abfe568464d497d8a8a302a4bcd2a914b125d64f88d2a92db0c3ca2047ad8f5a34aa1a6c34d1a851a263448d4892d318c4b90496791e2156c2b08d4c926f036c69d492f8ab65362489c55b281117d652e8a5a8be717d49a340db81b646742f948b9a2525882397c2bd226646b22f9c0db232217ca061c3150396071c06183508dff070c1a845f381b61cbc37f86c70a964e0c4b6884d09724e9c0928967170a22e494a89b5140625a42f98bf89173338c5818c7d2046303237fc0db0e5e17ec24888b91226213449789370d7a26d450189690dfe17ce2a286bd09221c0c3f087c9076e25d417985f316b125d656c8ac52bba2ab249bc8b90e5e244c42680db125e12446718b8f16064b4c6b88c0d05e618cc96d491381b61b7c4e6930712ea244c49b897d1d72235245cc0db0e5e17ec36384910c7e1fc49c183790ec214ec4bc892f1a661af445c86ff99ba337c5fc8aed18d21bfc67248b98d7a0de431f85fb092225a4501926110ca0e0c8ba957b1c02190c33d96272e420c3461188b91aed280e5808c7b1ad23ae46054969940628ec5128eb914c524be31b8968917327d42ca8d6f2e251bfe25889c889bf196431b936b251a1abc355892f06dd036e69c88b90e5e1b1c1bb839714c2036c42684df0dce51cca9395d72f624f0226fc8b90e5e0ddc4bc83972342298406d84df109a4a9c24886bb101e21ccb3d86ff1609137e45c872f14c2036c42692a706ee25e41cb8f3d0d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e4c6af53eb82aa061a336d7330506038a335c66d0cd6038a2a1c543172d483632f85fd24194f9631b9424a7af1b6c11d94112a4119c61cd8670a79f18fc066830105c64b529e1ca750a8236a29dcc21b1c7935862cb97231ac14e8eb018df0a73f1ac431253958c6a365a971c2532ed6081c7154b0396062d0c54acb3309e62c92544ca9514fa13cc5444bd784fa433a50eca1d0a8a2f5a927c41d07c9260e4cf8982947f1af4927466f9f8e0f54971425784ae19bc51f53938d5638aa9bdc6270c5216bc22d53698d72015c1404d65a97235929a8c2450c4d4c261568dbca5ef00dc22c85dca5c31b3c3668e16a5671a3c71e52a98b2a175a952c4ad1b9d49ee31a8b9ca4c3566432297231121485eadb8dc49c871bd437c8e42a36718d45bf50cf86e6433c19b517f81ba0a1c86750e786da0eb4867c36d038a0dca81ed3b1254a189281dc0e104ad3d9e81d8f67084e40f23c2c1bd0f093eb687390cf085a3eb2873c433084a3eba7e0c17f0a9a12fc22c85388fab0384b1143e58d5a1aac1f247198dae1c643ea88929f7b3f0421484351f793f067e0842d21cd382637a96de837306e470451719b1218d45cb449389260ae24cfd17122fe37c2481c99f120545fe1f48dbaa2e30fa46c74ea98a8a368271ec6bd2c6938e690b8e389c435ba429a41b9837238f42ac8e209c1306e472842d79c120b5c75485591c4d44ee31e85ca8c1f183ca3351018b921822130c877240e098417ec2fd18e53d2e9d894af272d3d267a482591e9542ce2a983fca15718f42d385caa14b18dc32b85f2a0e35dac2c297329f1b3e347c04fbb9b3a37242b08da89f6f153c8a14f839f0a10947c14fa98042106a7d2d0731f52096c84e4f8da12e10ac84d49479f6e251c7dd4f878c4e18a404a894e9d630ff442d4e2fa0da10ac8384e0d8736125a307ce0d04ba183a706d0ab216642d26fdc433085a43023ddc7bb1f0e10a47c247bb885a10d485242fd847634d203bc2fd0f7601da6facdf51c4637ec27a8d7c92cf0a7ca2e48f192ce23c482e8d6c800700f401d8002906b10cc216934104be41ea211c8350846543c7d34dd9aa6a54b26b4d2e527f2082a673c54919cd108e9a884231f41354e6a98d4509e635a26bac79f04cd2a0e5418d929acb4dec5334cff942215045cd4a838a8229a24eccdcf0a8e2a0a45ed439117a15044ec4ce18d9e365225bc4b9096e0f5429c4a6d8a8229b2602d3cb1bb24962086d3b3024a0f9c9d19196802f005c649810d002e322427b8c8691eb5aa42fb92da821b3384602801711ea077c376810d279d338600b8ce12db61bdc67f96a899c3301467088f499ff1b3c6444ce18c821b145d1c54f270923d647a8017191d290667f8c86947f0ba439348f5947e301400b88f503be4c2247ac1df17461b243678eb111ea4aa45204ba3a47a0f9c9d993ce947f005c6028ce117461bdc0ef96a90d9e1a4c51f96bf289e3262670c017180a2e8c2a786f70d765b5c43886ef0d9e2fb47d9812519c21382602c017180a180c8794c05802e301498c931502824e9cb3e8c8c99c30f9c9ca4c2da5ee327a602c01717461aec37b880f10e61bbc96d85fd21e52e8e3188c8e802f005c61186d1180a1bbc43887c11746437400b8b1687731bbc438887310720ee2602c017180a338436886ef10e21f046168c2299c3429c6704d018b961ac426e4ce1802e1a6a616ca73127e363234dd3c31b61134634d84d0980b077c6024c299b3613dc6c64c059946005c3f88d8c9703024c04782be955b166c322970a94a318fca264a4f9be613dc70e4a25a6d21caa4c7d439131d00e601c850309fa30a201ccc0709ee301200bc039002e050e0a192eb14a20fdc670943c828701c4301927a80e31414b2140398072005c03886030285186627e8d82828717dc36886ef10e21f0443b8849028624fc30c4039802e01c451286d10dde21c43e09445024a1bb401c4a258da21bbc43887c1288a0494097820f144a29e449f9684944b28941fb939f09ba1c2c7174a25a54234b427d8d3080e3005c038863d0d8a5c224f8c50509fa383a038c38100e227c42a893ac93e31bb449cc6031aa9183e7d28fab0c1e3e320a1cd8b1a56360c0a1859b27c90f3e07780788287362c11d8b0a821b50e49d384b92766050c1fa8de72c3624e42fb86ea807350f41ad810c802f00e400b92e10c621bdc1e7935d0ca10f3e0ef834dace630a427d8c2c802f1b4437788710f82005c99681df1b1224fcb3541cfa4c20d3201cc6d100721bbc43887c10dee1aec0e789f117020f3c0ef8a25155927c636886ef10f21f84527917f242a27c2527c6f70da218c42cb923d2202005c32883e7242214f49d996c2839f1b1c5fe81ce879f04949eb41cf80721bb41ad83cf0da21bbc43790f90282077c5d59237097a0f9c0e7923d088e293a5fec54f27052e062a786d1247a005c1f384e119c2294660184fd183128969d3938692fb25f45124a4f949e557c7064a4f89fa35945288d74879f132400b90d5079d13262648dac879f1bdc3188650821b153c917913a807300e41e7810d149e1b4437788710f82180c66c8aef09fa2ff486e8b80949f1b4437788710f82429c6758d01149e2ff2680d0a709ee33aa086c10d00721b4437788710f8245c46008a53127e34028b8c6310dee4c3c328513ba90a) (q (ReplayFast.packedGroup 6 0xb0243ec13d0b8d18ce2a584b7830a12da2ebd439115a240c3bf420d862a153c25c84b717ce4d1c1b1820d049207a4a43434b8c662e64ad28ba0835b59145bf4127a87e05940a983f507f657641fb834b0dda1bbc43c87e1172a21f4093921500e2054c1fa83fb07ee2e5461d879b069606b4a0886431ca64a2cb4588f0835b168c4d5815307ea0fec86995d90dde21dc42483f72c4a4e9c01b81250cea0a148cb82372e661a7432185d7035a2efa63bc5a30c7231da5cac9ab1bce0a1463a9732835b21bc87c88771092328c7518be3035a2e52651cb8d035a2f4a63bc62b05be5cca609c6f50dee3892132cd4127010596362807102ca0994ab08b5104a21b9c18a8379074643b4b2e93830a4a1bfa132c265181f328cb42426582ca190403886c5181e5764377831506f24e0c66f853b04c9303e27b850310d7180c69642659b0a36440828d8282cb180c609816500e2350460786ed1a7a37d437b82650d9e1b346a885031ba10596301816484cb3594b54416582ca0e0c60786ed1a7a37d4344877f110619149af4165982621ac31e85cb0d561acc607834b00e231dc03a8165046e336c69e8dfd0d1248143bf887725da481c179826498ef31dc607863d15fe21ac3768063024a34f46fa80391bfa1a2437b8fb3240a4bb443882192a2531de43595d92ac2303c3768c771c824e0469e96a898ef18f42e586ab0d661ac43628cdf0a923c6497a818523a9314e95896a890d70f9c1a595d919b637f4344920510d658f443c4c138dda3552607c6030dda303c6aa497b92f61892607cc0f0c72168c1a5944c981f168c336cea103ae26ac63a81e90cd9301e5178f851eed2d8e9e095d728422d8a1a5c60306952e268d48d29091d1e6eafb879b1ad92056b68850525610d2e1a5840b8dda53aa1a5c40b060a01c41a5881506a618f41bb83912782575cbce8f6b16c7070c1a3481588160c1440a4afb9f3a5d9429a481588160d2c03893c12ce25b6485546198af6438c7eb45f586a60e440a5440b80e2102c1bb8391078d0d2e2fb80710b4617d40a983f513560fec86981eb07ee0d4c31c8815267618641a5903d281a19ec17f85731bb223c47d28126902b01c40a985f507ea26ac1fd85a306a6186431c86c5281a3a8434390d929051e6e27e8e1486970e64373952728e63f1c1a591470396006230cc37707224f041428dcc8beb1bb4a0e86390d8a520c0f585a30c7201c42aa85f50cf6189429495d68beb01c420583910fa1102e1a9807180e20bf6376941c85274a1457d407180e20a4c30186191a550a4e27b85030526180c63b42938526140c27b8603180d0a4e03886ed0a060a4c30185f485271b44b3642618262205449f40718c0601c2055d59701fa0b02038c0710c82304c4e888b101563402038c40b28ba01c417785f70526141427d8c3b04c208645c4426184c259ec69a429380e217dca868c13061218f4205945d05261bbc43887c118760bf4b6885a302a640f4acb8685191a43745c693f317a5102ea2e81279622141457c4071a8ba51a42fb812700e20bf6a3782fd0d1a1b34368931518a50bf637788710f824374aae93150d325aa2038d45d024e17dc60786cd21aa5aa4038849085271b343688cbe825b0ddc1cb84de824f17dca34945d05262d8c94085f70c7a517428296d1142a2dd44838bd30b46054c368830f2a5259ec092812d024e21c49d387c12b0a569c31282110c86102a149cc3b04321e6c28292b105fa41c434a904b05263faa3cdcc8d1b5e5a8c86e440b847621bc3e588771092176c3cd840b259151d6a1190dca8df2e742828491254e19445b54b6396b214145b15469a8ba518c58854658a96520aa31c4fb16195176609863d0d8a153ca41526b83b249aa63fc687236e07b41224c538ca232fc2828c7e981f303c2828c52a89f2a0c27e8978987730ec28296c6a87f50640a954278e1e0b02609c01702a6304ca0cc6b900b60a0261dcc3b09fa302a8abc1c701c5304e2fb8c1298eb075c0f482449827005c31c85a302a6180c83886ed06b60f9c4d586c5283255848ab9427287e5b24435944f14f631d4609945b843204baa27c7430a925134260805513d521ae97686ef10e21f04408886b0efe2be42818b26a89b58148b7543f8c3a3552a13d419002e180c0a99441287e41c4376835b289a509c976877f1635513600b8153287e5064a2096c90c0641c4376835b07ce1bbc43887c1102221aca13d42513d521ae3808b0b158e140c4359658a833509c9d3801702a60fec1fa85a3135604f48339418a84f005c376815328821b144d585a307ea0fec8339426a8831964a0844c1a5ee43ac26083630a7150fe33d9410a87b05bc0de8158a8671bac58f542b8df236aaa13d4191c1641daa12c0fb2b2d1bfe37f94c0a83b180ca755419a0e219d2a09d4212dd52bfe0578bd915fd34f695885031a7950469cb8639281a1a1cae694aaa81b19e48869396a81718d45b654018c6a2aba9ffc6f5240a21c45898d1b155d41a6b5b9068905f06dc41753fd9bf237cc5939521176d4fee33c885aa7eb14045d751d5a4ae47529f9c23b0f753e5e240847f0e552ece71b867717653e165178f8504b23e5a8a8c6590dca17f42f9c5a90be528968a88a24a7df0a5ca32956aa7db5c6c4e746138c2654629c9c63f0e421c8c4d14d5f84fa) (ReplayFast.packedGroup 6 0x112a086d20510e220e46a8810d274d21466a893b316b621446104dd18c6a2d6a6e6c1311ab536be5cb85471421356e7d9868d0d32465a6a8d2050efe21c467f85e7170d35262ca93d6999716d490b46758b6219d2536c53d14d9314637a921e934718fc4d14c4f8a7e332a4c4c657131130ae36095d28243075c09044b380ce12ca5d9cbab1aa920762a0881c972b0c146ad4abf8c6e3f224e4c6c1139125fe5ca897e84e3059c91740f781ee39c20e4c1dd04e20724239c9d11d160e5c13a97b31ed2198c7cb8d02839309c423981eb039209c40388abe959f086c56b4abf86ee0e5c26f8615157e5e94bd48ab709f62aca55fcabf159e13ec5654abf872e0ddc26f8c2323424b6c6278b5a899f3144267940a839309c40e4847386ee46fc23941c980e207ac138839706ee531426f91a10c2a26fc55f81c926592afe9a68e352d51072636383971e7a0ddc0c1854b2f3a2ecca7b81c884e330ac1388abf163601c46de8f292f4935063638d0084e307741384d3d84fa1ae4a0c9369003a00842e38b170d664fac9cc4b17802246c422d427184e20c140f5920510e21f0436586f5157e3d942fa8d3d0d8e4cc429d8b1704e22afc0f5830513a24a747b285f51a7a1b1c998853b00d2481443790f90d961bd4b54863f060a56f4745976b00e24d2c5898db91b46542c2ad86430c1a1a1c7bc9113215134f690288710f821b2c37a96791a7a2c5eb548631162e4f9c6494d3dacf21b2c37a80712d524d2c69e85012b7d34f62808dee9a535e94976877e957f2afc61342f78d8e0bda615cc2b04e115eeb13857a957f09c455f81eb1856308c902887706fa18fc18289690c8a30842fe8c3a994707541a44c2b860a3d9255fc071183d0bde31d8fb684e301c413882f718564c24bd497a5157d30ae17b8c2695af090c95996a8924b5ea45d342f784e201c417b8ad7124a30ac6b58b9c924b153c61586c7155e0ddc69e892495af0bdc1388b5b15ae2b1c651855306fe3502651d20510e21bd46514ad784e20bdc5ad86c7240a21c441c854f15ae0dfc6948ac69a831b1c9028871107234a6bd58d4095af09c417b8b5b240a21c441c86f5158e25ac68d83e727662e1a17bc27100e207746ea82f7185624942e0d1711d9604c450842f79aca481443886f51a362d6a138c0711b7a09c40388ad7173e0bdc6a485c085ef2e7c374920510e2207c3e086cb0dea0bdc69496a91626307c9c3955d061a2c7c9e085a92a9d34a637487010c2a30b42d48deb183e1134aae869f061a2c7caeb939b1b450bde17b8b1295af01c45cf8d2915ae35260f2884c9a5309c40388b9f15ae481443887c10d961bd469496a91626307c9c3821928ed34a6317837707225e741a98b62971f1bb43044ad780e2170658981dd05ef481443887c10d961bd498596a922e2307c53782192ba109c603885c104e2352456b427180e217046e6807103d609c42e086c70d761bd4365920510e21f046288b8f1856313c6118c1d05ee289c1bf8d018aa6460a651d0d51a352e3e03885c1240a21c43e08c510dea49a45ad45c1962634a46e8427180e235440f5807104e237445d3967f1b5d09c603881eb194609c490288710f82170490288710f8234045d78df50bfa2e3a6fac4f51779379ea2395049bab4bb49ff4dd198ba3334a2d8bdc9b9b2e9cbd48c269b5f5ea461b4d6dae02305a6b2ce5926b909c603882711aa3354456bcabf169a5ea456b4d51962635265578c2b158d35068c18c229a7b460c30a4271ad9201c413893091a7a400cb488c612f522f8a69ecc5d199a51d45ee4271a40a21c413881eb0d8e01c469e964d1a8207743bf97a521a9350603886c72c9a1bd435d81dd298a216269ed20510e21f0437a86bb0a7634a462888589a53481443887c1173e340660f90dd191d2dfe0b584e0924b5e945ad45c198a21dfa138c1eb2d9201c449290ff16fe09c49088d010a024ddc9fe8c2b156109c62e093bd18624ca49028871185609c42668bb09a03484410d821d2435336e10386269947160472c932698a318d4a0593e716b530b6a008b1297cf115c5194bd186ee38dc1ca83c6972b024404a853696ff160461686ef10e21f049a78b7f21ba1dfc5a64b7fa7ea2f42492d1710dde1404438921124f61f0461695a718a1240e6d1863517351e0e362943909724ecc18b85a08cdf50e425c925880e317dc30180708baf451c00c44938dce4872038c40b00e1027e075809e841b159422b8e0482cb190c8a541238df21bdcb178e2c81571b9c18a83a306f2375437f94130f0501c610680ab00e2059409184928b4b1b1435b8d4909b5124e37386c5062a3e2c1d1965d2952030c24685750972589458f961b23aa16941fd887c841b02ac03881279f1645f2091c07101561b9c0b286c51356054c2d183fb07ea434c35b8b1f1c160a1433740ab824e05940388603041a57643cd86f501562054b5492a1254d02ae301863d1e7e02ac2e590ab0d6216948f540ab9e7e0de418a83fb07ea124c13c8e0b027a00dc93c8123111e02aa1a5d61312490836301820d1b3e13f469d420d82ca180c0388127240a21dc42495d90a9e1b149c185d712060834a27877f256213f41a58d9a841b1b1431e8cdf07f60fd43198de71ade495c10649038c7a172c35893b682470de418a815724f2048c0b7888f202e))) (q (ReplayFast.packedGroup 6 0x21460498f528f4f338c8ec417d8a9a05f44bf4755901e4c5c71e46b99c1625da347c21d184519d601a95b08a5b07740ec44cf845a0722264c635277113060e1816e870f0f9c2de42f78b2a40aa13fc27d21cd0596a85816528d90996132853d0a822852132cbc70a8a284a124d4bd152107662da826504920764086820f025e04341078a910c5e5ea400b8c8d147a31ac5b6827f0a5a59ec1868879055309f41da426584920994368896d021909960ec8249021a083c64693152dfe324c13296811bd6195c11682a71a0614043d38c87004237741ef4265841e324436696ff1926140456b91f32cf6321ca05830d10de01a487c8c8b1abe4dcc1548c9683b30764124810d041e04bc00b8637021a083c548940b04ca09fe1238c9084cb0434107967b10e21f041bc83270ec21a3a0ecc1d9049204341078a910c6204bc64941d9821a18dc13296811bd6195c11683051a0609dc8c581d923b50996124810d041e2a44086820f025e04341078c91281659ec17b88710d1e544a124c8870492005c0868265048e08b2132cbfb17d61b4437788790fc221bc87c8877240e21c441c8017021a083c61082650b2a18bc6e885bd04fe12844da8ac7184e43bc17793e484ff300c1f48c1729422ff2124c88704fe04342fe8249007109fe1328beb021a083c3188dd1184609fc1238c2084ff59ec2ca86311846374417b8c1710e221dc41c88490b7a0fa460184a1158e340c321876a84cb0434107969118410926116837d27910836226946c821b01c408684c9021a01c4106930b270e0924260810d00e2083498593870492481443790f904ca133c6dc4265849201c408681c919e6481443c87e104ca2e7c90a8b1284930434038820d270e07246798c1f002e323c1c38d96841b01c40868c1f049201c4086820d1b7a26648be424980e2043460f820d1b7a072400b8c8f1b2e13dc6c486750a9e18dc30e86591b46092437c827e8ceb01c408681c9183e323c6de80171b2e13dc6c4862f1ec20494a4293a70cb20922106c1c900e204346798a6f0cea323c3bf92050c5e21c443787c1103e43e46cb84f71b121b1c2a7819518fa2e7c1068327043230b2106c76100e22664092820d290a368c25486b10ac255440b285188ceb3d8409281311b12365c9d38da30ac250222e0d2e12d51133e49a930b270e12e436388bd2b3236dc18b96531aed13066de86e712a90e1e1c3861d1b790e1e038810d270e4c2c1878385274e0494a2280bf0f7d0926358897a841b153c18a820d097258949d98ac5098219d41248a5a817f43e43e580be84cb0c547bc40f79eca03dc014874281ef03dc35c86b300422c5a111c5492705071667584f719d90436132810d099e1704bd281c5261a5e941dc8d5b07ce04942e396f10445071608685c12f52133c1328d3d038a2e742a283b91ab60f9c09285c7070d17060868886899f0434318869b04ca18d40868d3d1ad649ea111d6a90d9e2c32086c2650a9e1b1c2678071021a088c0ca87552f5217043738955124a4e0c67f45c18a9e29dc4d489250a8217046d547559846309c37b88508447043413284cf044634f43aa8493184d24961dc8cd31ab52146373895518322e1c6a74755af5224943738955070f2e643678c468447133c0388d3d1e310436132854f0d8e01c408681950efe088cbd490a7070d170618a854f0d8e12e49d3962527662b1409283e7180a27046328dbe870f1dfc72c8aae84471b2c5c38c23247a0f9c9d94195a7061852086c4cf0d9609940ca8d3d021a354425c9439062a153c3639625158a3014428419584ca072431787010c6a170469e8dd12366481443c87e110de43e443887c10f123d3c1db838705de06542a793a7290a13845cc8acf173506560928ecb064e065411180e90ea92b3e35895852aa2190c31245c19a7a0712132c2652cf217041a68acf0c621154bd28d5b099a2c2a567d5e91b19170613284cf0b82124c79245c184ca59e42e04265899e1bb46948acf04ca4c4a567cacf0dda4bac8e88c292f4a356c0988b0a985318c46144d29959e37d43808d2926b937d6902887110221f043bf8631184636342db8a72959f133c567935d2f5236bc63ec31501ed2b3e26780710b820c5407b8f19038a2b3cbd48d5b02622e5a567cacf158d07166fa8a2681ef0a0435c939926e63d9407b801d038a061cbcc91b10aca115c63e4f1989264c224d1c6e70756196498389a28b83133c0e480710d961dfc902863510f21f8418a8f191ed63de461685c116b53de69b991951ec916de09883270b6e59627b5cceb17f604c47658aee9e3307245268a1126e63d94738c3832a7135962d4925893472d444d18724899f3c642678e591ed6072400b8d6521aa2e1c5f586d10dde21e43f08e710c3a309a738c3852ad634f45ad44cf9ed63c640e48017099e1b44377887110f21f043f093e7159e3d94177867b1ce20ec2567cb5b1ba22b3a267c1c90dda0d6c00b8beb043a5e942678d3d26d21a3c8054f6b9e32072463586d117f6508c9f34f298c6e5a04bb591509e332b6c36881c9140a005c37788710f822b1cbd4893f155e34f45854e7187062732443c88718391a3e51e8131190d0ee635d83b90d1e1a34a174c47af5233fc6238b9a9c5b2b2c5af9521187d05261879445066604940a44df5af5228426ead29d26a6) (q (ReplayFast.packedGroup 6 0x8e24a3c50f0ae50d4e00481928613079c907400986a64f0414195d70c6e002431089470612483a4a3d1650d0d0d4e1a980090722115c52e4353a782002431197c30fa208b431b8283062a49c4aeb918d02f2078475081c9157a503c0cd8ed3290507860f080e2801307741bb93c1050a0c546f5894707222d541a9800896ab4f0418a8637050649c4aeb86250cb62d540c181e701c52d561c88a5d86a629723e8c35306ee4eb42d193c105060a1418a92712f86575c1c887d1061206ec0cd824517a24fdc1018be714b92af655e8bdb16aa31645b34bdb96962d545ed4c778e064f14b544b959db650fa430c6d7065e44dc4304b178476279686e82f32411239640887c125a216de2a385b68bbb18dc1bb827d060a3a2c8c28aed268619d402c820122aa17748d894cc8f4319d458b46eb870654e45764461af4e10d42148f76869f3dc42169060861703ec88e41538dde48143668d7a80df01bc28883df08b6054c24380cf01c218f434383530615054e31e86010c0653ac1a381c311ca548a037c22b0c0617dc31e8153041e17241a7806f234e0f7c22d80e1019e121c93a84612762108cac98af918e634d43d08d3a88c318f4375406f8c0227941ad846100dd27961a781530c02180ca75814b002e27949558a8894f319ec14f973293cb0d3c0a580170c0208ac30194eb019a032c067845b0066164e1bc827d0b250d3e0a985c9045617dc30193b10c020d3c067845b23ea1444183846113ca19e44e649e58c02052c144860329d6279494e8a8893cb108c6418d8119d20e144f2446183ce0d6a1a7c1530b92180430185f7276218f493a834f234e0f7c22d80e1090e1184375d40f0d0d11862118d38869f054c30192750b9208ac2fb93b10c0201bc1ad834f0846320c6c08b0919d2498c6bc434f8c061804a7592ab0d0a461422f406f8c02180ca75863d26de2e54182837d0c4256ac343806f069d054e300860329d618f4ab98153283218f4ab981530456180430194eb2956033c07083d508c21bac1fd88e52b560c2c9d681eb0aa9239606780e106ee591a375c0cf01c22394b2344618c02180ca7585f70c7a1b1423095730b46054ca558c7701be43dc375923a88c3171453c84610066061c06592ab1512231c5194a8986f218f47e8827d0cf60af2230cb1708c129e68d393552b02116a43ec229044e00da291ca79151108feaaa8d8e8457148c4b8901f03fa1724301936b0dbe4a3424286e70d5e025411593e526d61b7c32c928d0b1a57ec2ba941b10fa3552115c1fd053e4d548d3822b1fae5d6c4638571229a05641ad823ea03f148c2d18659203a180c4b8928d090a18f436285cb00e252aca8e85710ace407c0809036a03f4dac36f91a10dce43d480f948306b5407e4f5901ea043104c6ce501f96122ccc27c8b42a03b180c31e901d0b96445499d8686a03b477c88f86868a471b1451984852dee5834291938293cb3e7c85d90bf215e2794849501786fa35426becd791b0219146be50158bee180c9d8500b858e096480a497792ee585c60082191705093618b824d26f1400e68081df0fe2064a71dd29f077138e62968016980b30149494d018d8e32ee1bd8d00967b38ec65d823b1679326e71c8c9b1c393fae1168fd78c064b0ca75822c835706ac8ad4fcfa7321acc0084fc984424c0254dc6c115352fc67ad8bf120353e1695e93d082cb21c4437881f21f205927aec5e127f11a2634496c49eb7119c87844f18fc6406a23ac771238a13c423a970f1ea93d666de8c8f070a33ca71ccc9b1c71104e2098f5d1eb209647c284eb1eb53d667bb84eb1eb13d76517825f04ba407a7a7c1bf038255ea209cf4f09d640842098f5c9f8f3f3c80e4fb785e64fba7cac8351e9e10947ca467d8cfa47727d9d14725453e96bb5950d056d3e6ea4f845a945b45fc0c38a2c9ef3033497f4f6b9c1613727a9c4291f353d3e7c290609e4b2014b4d91749e334b949fc87249d970c648b04ea9a8460c9a710c54d1c41383e84b8475213927de310867293e31af44f8460f812a024c479860f13ed37d61c1814a9b7f367427a8d389ae75e3420e93f928b135ae7b482c098671904a1082512ece033496a4947a842522c1b6442b9866251c215843121b5169e32085a7044e172a48dc6b11236382a6a8d2b925a91b562ae86d49a7b470cae6857c9a5348fc19b948499ff4b94bb4841b07ba14ca36ac6d52b322254ad24ce38d9e30f263fc4b918fd334e36786cd1c1d31fe3638ddd2751169625c93b3158a0fd486985a491df120c4774c7d8d822b42634c2512dce1d6a62bcb3f165a13cc590492583f624925b1cb430a8a283252ecb630dd22972623c131164930a631b854f0d8e12841e18c7e8eab18d43aa4c05843a086c5ac4bfd843a5bfa5efcc69297a086c5b04bc78aa605149269792970f05141fc979295fb19147044acf862a4dca53fcc572ada30d22a1c5431739221e373888694db16d487d4a5b893e35cc3434a15862a0e8c9b94a13873e00aa4f8c45522725cdc611822117bd1d5637a8754936b1af48dc49999bba04323aac2210ea925fe2a2853d09f629fa4bdd37114da3aa23aac6bd0ea90a4e14984f70a062bf24bbc5b520fd25b631b935092ab27c49374935a84a05ba492d283283e1a1a333d7b50c56199ca7e48bdadfe308a443c3a32a79) (ReplayFast.packedGroup 6 0x11c84d82f11856425c84a93b311365a9c3a8880d1eb61fba6bcc2f1000e484a6acc007085e10d484a8f8100be020a6a2c0472136351421a815d1f013516023909b05e230ac84b8d59213a160c0a091311a89356696f93b32289351684c909d1c0a35640e1974e9857011c84d842905e2135669d8d2c85e3011c84d84d5212a4ecc6a2909708960bc46154d4588823e04b538751101a226c7ad9119213130ae26a93b3212a1084023909b098a30ac84b84411f025a9c3a688191136141a615c4d5008e10246e544d58842011c84d84c5000e13541f8844708723e0484b8c2b1fde2eac97d4c2b9a763a543a688190e8e1dc463d85072132160c84e815b08c630ac8144ce9ad963252338c1c1251e038c33881ee9137160c8a7909c8fdf44c484c43ebad4e0f3478e4047800e226c84a8047258e4a8c84e9097084a13946964047913642546749099079a1314003842102824bec7f7804707d61f943f791c50ea23a547c0843f02ba425c7e9902899d3001c23d84a711364ecca7e911909b2425c6748d3b89d631a2674c1a91fde425c2109095089219e47c0909f1d2a11dc3a391c5297d226e221889a8a175f3c285489b800e226c84b84d700be3bacafd8f792546476c84e909909ca4b14a0a8fef18f6335e0418f8098f710b44364c2b821e40fa436d2651d2921a614482911fd64132404c2e52115201e07597d101391606236846b213e441c84e4007900e160484a80c7019e001c0669027211a03ec7c08c2b0206426c74a91f10e8e1d441448291051a1f8c406904d211647049b3909f0c161884a0390988b03031c0678007019a409c84680fb1f0230ac8f8828905220a34826908b00c24aba178c4eb02ba40a204fd75f2131001e081909b213a160c081909b213a11ac61580f51fde03ec0808f81211a00ec2c09099000e027c17894f48b0303ec7c0803b020242342c08103213611ac61580e5092a53d440489eb23de21a4144828d10d931a60ad90288b03427c2c0810121191606081909b18564724405874b01f61602403c0f51fdd001e7c0803b00ca42340438103213611ac61580e5013e12541468807211645ac003903f06d2424a615c1032136033c210842f08524254960909697c319e484f4a49918e40fa022d1f1008a0a24146904d10db21b484545819d2a3e022a1c36921150f86b57952086ff0f8463d837f04324c9a1bfd32707c20dfc6158c7b17c259e4380854326320dec18a817f01b20dcc1c182691f6d150e1f0837f185631ec1798be12cf21c0486e902d0f8a0e0c3d9837b02fe53e41b8437f8b0214ecb3c837f0a864aecb1445438c6e0f8414481932cf10f861f085430a7659e49d596290b032f84b3c97cb0a5a4c642c08071041e04bc99343e1acf229242a1962917c231a451d80d924060e0c446855727220f84aab4c6997c22924b1485432cf214ec00b8c5982fe1bf2615d61d19e129262a196790a764eaa38bc53b0e02292438b4be7a02200648e94bdb8702460a5e8c4ad026230aa5b3c6b309be0d9471543e187c2554a531c3a72655204e13a82bc805700ac071818704ea3c820c2c18525ed134640984d09307066c998483f9d62036a3ccc6db0da6335a0a9c6bb0c0617dc0a982dfa562482a001c79905be000c41687ac8f331644001855105be04344168bdb000616442a882df021a3e644c142df800616442a8870f0e1620b43218799041e0b7c7cc8b670c0219eca14822d1aa209a441f93d30c262f445318c751a89298e0988c7514c520fe0018799105a3e645b38c03107e34aa5b3cbdb130520fe2c8870b00061e647cc82df0aa214ec387882d107e2d9c5edc5c907f92d9e4c186011a65260e7ae93fa907f083c2da883f07d2124452c9181045a27d433d827d1aa120fe2da83fd0bf6083c41f93f11f3250a433a8c75295e3cba3cccb670f3236ec5b38799130630925e8cc751845260e416800316ce1e6469c898307fa2c6410e906b20fa182421484350bc205b47bb479980062f6c69680030cf6446c2c88f5d17b62f442fd85490e1620b43cc82eb18b22be4209816313d51e66001867b0b223d745ed8bd10a921544387879917cd31669ef86e318d12f9e2fd91912d36104c57c4799837a070c3cc801d0066415a5e8c5910a921544387870b17a12f6e2c880031eba19ec41683fd0a921544387870b10b62f4607d929d01060b040eb816d003e006c00e82450de61abc5164b678c020b7a5aacb19184a08645d242df905a000c6df8d8e80072d9c2c8854916aa0b7c2a888b117a20434387870b105a15fc33d860305824a24303811f088e392455e8f7d210e420c844800308de277a5b3c5910a922d5416f855111622f44086870f0e1620b45ed8be7021a15fc30192890c0e047c2238e49157a43847bb8b6721012f9e2c8855116aa22c45e8870f0e162f9a5edc4210afe13942868817238a11d4b9e8bdb17cf19ec1604bdb8c06181c55e902520dd2d560f481d70b2215445e8810d0a761c3c385857f0c062f6c303844b1baa05b433d82c1157a41b4839906b09ca2d525edc60303d204342458bdb17023dec07182e51aa12f6e3038abd134e31d46dd96ff1b892f4633d85910aa21c3c385882d0c0619d411685fd1e2635440fe823100a65f742254b678006277a5aac4251d0e1fdc40c850c94bb01cc0ba42398c7e)))) (q (q (ReplayFast.packedGroup 6 0x3e040738147212e10b474a815d207e062c1e4809b0026045484a415d81d61134159909d0a5e44ac22680eb056642742978f81028e425c216848501ce426c00981892e7644a417c9028828f113407582b3213a3e041ed81f902b903ae17883db22160bc424180012026426c009818b207e058481480eb293a4272075c0eb08d6139c0a34337800e3b92178c001212e0cdc84a8117213610a41784337a12e058481484eb0002404c1e58425066e0bc4a5f847717c10cde266804329f61fca198d745227e3a1a178d0970002404c84d801301d606240c5903f02c240a417c8509213a160c17842f98afe0bc484e852f118e00ccbad42f188d211d492e42b39f02039c0a6d0990002404c7c0803d029a26bc84d414d8002404c7c0803d000e11ec0a684a7084201e43a391c50ee21ff4ba29029088611ec84a8e87212e593c3058095000e49f4161865d213e11e48a9864e832f030484b414d9f02065c0009013007a425421980790e8e4714743814d212d06869328078832f3e040cb904d000e1a1433c908d13d6427c07682cb2e2e1d3c3de879505f23fbc1449296832f110c000800700c2172424f817307fa3d1495e92ac82e7129c2a783fc82b70f541599118818b10a40fc90968027426c07580012026010c0ad9095085e1334ab385eb0eae004c062415ba13603ac00090130086001c0ad83d302e64264233809d100e1d642108435101a3e0424c805510f6160c20c909c82e7056c1e9909b0002404c0218173213a160c23589df1f02446402a843b056505ce0ad81f907a6001c0cb815d812a3a5488c84630a1e026c81f415ba13600048098043212e10a42348806829f05848144147810e00048098007021206dc3fa82c3241d026e00090130316042c3a387490efa47bc0ba80012026062c00381b303624274849848520a23ed404d4119a232425a08bc3d500aa111481c41158a1e4432089ce872dea4ad2022d6a724623d6a000cc69022a425c77580010066045c08c8045213611f421e85e4808b059c7c08001022a425c08990951dd6068423685ef213d00060899095000e000421084330fdd00060b98001000e051c84e858d2136059c7c0804509a9051e0a3903f000215fc273910f0ef644f440d874d0a0e131433881731d2a053c7f7414780ce044c84a815b213a139c0db81671f02051c84d846b0341051e0b9811306624ecc0b38f810a1e045484b800708fa483c0a382c3000215fc02b805d1fde41340438e9501ce1d1c41587a508f24f34404909e82b705cc0e388c7066e42642878113212a00042bf858d02ce426c5f88f80822b044c84a8173000215fc2128115098a153c26c811902b640a4275977d102e47143b884752e7a043c84e8a4921310456003817325f63fbc0ae909b081200040ad9029022a1634707411582e6044c84a8425000215fc27592ef0fee44f440c810f0a1a40fc0868115299105760899095084a00042bf846901d6068424a8f81101605748f497412051044e2b1909b05e2425c88a8f81085a158c84d91151f0205cc6f28fef05e2425c02f8e950e8e1d343b888190b0213140a38113022a40a481f84eb021d1606000857f2efa31a22b1c2f1212e05cc00384290ac6202c3a592fb1fde3a54338456385e2425c214846902ce3e04000857f01de1252178c3d305e23e0421d815d205235ec2b1909b1ab234b22b1c2f11f020f4c88542f185e2105c84d42f185e23fbc022c4351d2a1d44406874923de039c000857f092a11b4233909f2132025402285812119103e342908c85e3001c0b992fa834300042bf856282e73bac00081731fde001c02b889c832f3b947c0409ba116026c846417382ce06240cb903f18d205cc7c080e70ea64fa20b9c77d02e505362509130800305340c4800105e210840d08fef08921a147c0908d10d222121e7c34d14fd06860a681a10001053600392fb00020bc40a684491f0105367f78001029a425417884211d2a1d1c8e2843d212e19e484f84771a7652fa0d3c6850cf2423484f82cb0f29068602b93db03523bac0d3414d8002110c1784047891a038a000c1a1212a426c178815b2052000423480468003068484a82f1000213ac023c439212d00060d0909500be011c0a69097000206bc81f81972af105360d0909508720bc2000d09b05e21084000814d0e8e059c1e78f80829b47143b8840f002605322b1d6a70ea2203487841a1a136068484e846b0b06056c81484e7130e06dc81f83310a1e158c0b388291f021d2cb5349878342427484d815b2052443c89e874d2d4e19c60b38f808343059c003804705e20f9c84d8f81089606842448c2b2246261c79c867125cd135697d8fee834306240d092d71fdd0bc60238d5505e24254003912309aa302c84d9213185715cc2878f812d4e1d1c3f1901b2132121494744d589aa42723f7d2131f011356178909502ce056c7c090290866139c69642f1800e017c178909709aa427427287ee89ab011c6aa82f1212e302c84d842909a9302e891847f251d297e30083fc8fdf34b42168cd685e3011c02f92be808f0494262804721360bc461590971a8a40a46ac8d791f0203bc3f783d31b0205046058a5f1af6141c40b88190ee21d340878e952f1245a40c64d7b89ce35ea6c0cc2b212e1fbc1e9804721360bc42c18d7ba5ba42723f7cd791f02) (q (ReplayFast.packedGroup 6 0x5847c0842d0002404c01e80ad01de425403c874923de039c9e3903f239e0282073d097008602740b08f81085a0004809803d01de01e43a3874923de1f8c056909502ae028402181bd212e013c84c80012026473c81f97831d2d030684b84e5213a010c027909908de15fc2c6909b08520abc0009013007a4c42050c8b11fdd027604e8f810312425c000842d09ca4274074801d287a077c0ee80c123320282060c01b008606f406080e71fde426c02d80ad212903a684b84e5213a02747c080e903be425c2168043037a004ca4c8043023a0004809803d031206f40279099212e0f44035808d233203047f7808f0332039c81f909b021603bc0568079212a1d1c1eb872d03e200da009c1891766448c60585730026057471040e983ba027484b81df0312010c0de804f000203a4a4c8159278e082408380eb0a9a14e2075c4e5213a138c2748f81085a0004809803d009e42641e8806b011a3ba477685732256448c84d83cf01de01e43a38749238a1cb48dd977b0b3e0c4409b873f10ce13cc27b87bf0f9a052466140e9808606f404e909709ca42740ef8f81085a0004809803d0312013c84c83d100d602340ab80a1233203047f7808f033240fc08580e72136112c07783d700f225cc01b40e7a1c60ea47a640c1808606f40279099212e0f44237800700263a5423f912b21c61d1c828850f0e461f8ca3384528143425c272909d0312010c0de80a11fde004c89590e30a9a4bd45a88f4c8143000484b84e5213a02747c0842d202600f40c4804f213211bc0cc93d9207e14e4085912b213603bc03c87490ea246ec406813709e6125204ec1610087425c81484eb01ce000480990290212013c84c909707a211bc035808d02265cf407587730ffe47bc74b84510c16043c84e8515207e03040c481991fde010c04e80e901421cc4846828903e209acb38908a818306ec0db800120260424027909908de02341988429212a426c99d8de5018242347dc8fee821f425c027909907a211bc8148113082a03ac3b987ff08a2166c3058e970a1e1de43e991ef0b9a5cf400381c1021e006484581170232051c849814d207e061c00e803306ee2eb20a6c3af0c86013c84c8ee91dda145c94d86db06561a820a3c48d0e46510a08bc189022e48ac81f41178312000480980910332441c7f7908d008603a404e410fa12e013c84c83d108de40a4089841501d61dcc3ff84510b363a5c3bc87d32e7a1084073800120260424035808d000e3ba4776909f28ce191c2e8860d0c8a49d482680490e6207dc0878513207d043e035804f21320234000901302120f44024873106d2424c0da810f022e046697e84292135045e0009013009246ec8f78189033204d47f782150141043e1d7838c81d7013c84c90972052044cb9e842107a211bc073800120260424035808d000e3d5408797bb213a40fc8499275209a0124075845110021ccc0fa854281d7001c0488efd009e03aa089c00120260424027909907a211bc00387f30fee1ffc89e84511eaa043cbdd909d207e424c0488efd01d70da4a3340e7a052425c02790990002404c7c0803d0226039c075973c81cf044c00090131f0200f48148109009e426484b83d108de01ac04684211f1a19e484f8117213a06dc7aa92cb0ee61dec0f887ff0ff6114420a860b28ce191c3fa80ed01ce42347f782a32ce1045e00380c4822740a42759096815b013c84c96a701de02b2075c7f70ff644f43a88e3f2ab503162c692a28183024400382c301c6120484f82cb081d02d699e8fee815f1f9c3ff901b07da143c2da80db0ae502b63a8880d2ebd026e5808572809f000404d8fef015e013c05a80ad212a10ec0ad40ad8182062405a83db090603ac81f80ad213a06cc000901302164ad43b3877d14b9030604d8fef015e013c00391ca816b026c7f780af009e001c8e580ad213a425c27280af0002404c075903f021606240899095022e426c06284471a5902be056909d01363fbc2268eeb1f0205340a380ed2136423406092f1212e10b405781a503461a0a057c4e50002404c6f2810d212a13342858e86815b1214000901301d640fc085809b1fde001c08c909502ea02bc05696cf031200847c092b50792116c3b380b50a1e4b620bac0012026046484a804b01d640fc085808901363fbc003828902ea008402780592dba3e04826860b00ca080c1618277211607d413787a90e961cccb5383cb032e426a0bac119212a1214000901301d640fc085809b1fde001c8e58189256a1d9c3be81a5033a47d42878175016a06bc3b49029055f05847c0419d87023bac06b411981363fbc0038eeb252e5474bb28bdb26a503ae04d8fef000e067484e80eb03124cfc46340eb81d6426c0ce909d090a14bca5590950002404c157902902124ad43b391c52e820462157c19d213a026c7f781992e75067604d8fef0332026c7f7844d01d6426c94e81479f0203bc0a640eb81363fbc22680071dd611ec075909d028e14a40ce8189253a472ca6b8f81029a0084076845d211a18ec1e182af222e55d20cec1470a5200049d3800701363fbc809819d29ae37949559095021a133453e81f986f23af20cec09b02bb06647f7414781363fbc0cc973481d7025429781c708c6117cb9a80210b5e0674056863b26ea162433591fa81370254000901301d6) (ReplayFast.packedGroup 6 0x17dc0a7863d026a04640ae81650d0e180c2c8870f0a76152401e8dc100962e040b78f7a833b37146e48cf90c8a1b4cabb416faae6123c5c482e10b95012e612863d0c061a1c2fb916f01620b6c0b7816d203a012c1708b5520e905be8b782db263a05bcaf7835a82df57ac720816f032f070c1b8416f82de0d1c0928ce882cb057409a800282bb04640eb81e903be17dc0a7858b02ba059424681470032038c17480711b8258e4af5960d275a190c2ab9251023a06748af83612d62068ca678fdb1c1237220aec0710bee37040f581350c7a180c343858b0aae04640eb81e903be053c36292e502ba337c2b29037032e45bc98e904505b657acb06819d22be0d840d096b103474ecc1fa8d7683430474a678fdb1b9206840d18d7d1c11068e20681a30c8a37120d1d0cd02da3ef20d0c11d15fa388a0cec6111f39065e0eb81e90c7a0c047bd920f003600bca1c83ff07c50576362857d2706573208ec6d30db2389a08cc13503d6075c0f485f7029e18f408c81970c064b940ae872729521aac00b93df06b640746e08dd90002027408e8b0882bb04d431e81e903ae04640cb86870ad605747da4197a25a057603889a6823301c408c87290e4a4c7c4d38004823307ac038813503ae07a42fb863d0d561b9c2e5860327be46a41ad830b023219ec89689eb11e504661ad80010bee370404e907504b6046209ac1eb0bee18f42c68071026a58cc35586e70b961a1433c835b06161cac402815c826b18f40a781df03d601c42fb8dc10b1e163424f81d703d21b140cb8135222e06843ba94cf1b921a1433c8cf91fb6053c73286c527060d8c1af8b192bd60bb411b819c83431b1431e81df026a445c0a781e903ae07ac24f858f00e217dc6e081971cca4f0c694938306c60d7ca6795eb0d0a19e41768cf9163208dc6e4819d901e216442387d90e7248545f24135829e01c42fb81350b1e163499c4135893e12846e48dc503d2075c0f5858d1b82065c0698cf90c8a36a409a8899192904d669c978d1b3a572c8d28134832f269c0714175ac6241ca0b2c0d301aa19ca0a7c5a3029e19b20aec9eb1631056e2c781578b16000c343414fabce168c31e86c5029e0c1428886010bee19ec17f81572e660074004837729061d0c900806f072e550a0abd5e7060a14442d1863d0d8a055c67e854f0785055e33d973314f248920a7c63d0b4619ec9ba944c829b573475041498b16000a09ccdc1166610345844135873e553208ec25b20e904666ec8b08822f27bc5608aa904422b8a089cc11169a2f7410c8c5c821f28d45518a9d14963ae4506410b957a3b4a084c3450eb5041e31f817f0a9a4e0c87693630d5200a43d5895b2e56402492981030d0d03be43e807081d7168c00882270452342c22c803681d312b40b240e7a6f61f544e640c18c86184a05bc3a323f902d611d8000816357348e19036815f158468740ad8d024aea050c0a70579027e7d5825d21690276b928faa80fb0df43b281e703aa44b43958d030c0611fc9f040798a9a3162035d3bd10821f2419086990bc5016621c91a8809f10cc21a905f0aee4192022cacb04362d7a021c3e7077100f62a8810c8027178c45e40078d9a1e62000c04b1f02001c2108001202600f40218013212a10dc84d80ef00f21d44406804f013d004e00384210002404c0258f81007a010c0279099099a0fac21e909a800f012c0218001000e01ac8a0802f00660f74022909b00b201f484e81c10b1a438c00981ef248650f202cc059212a012c2198f8080fb011484d804300d6450401080012026012c7c08eeb00fa4e3c74a80ed1fde423499293db23ca4be4058407d809e4264238804300d645040198059212a0f34000901300963e0401e87470e921f8c3f383ed089e0efc2da850f207e036c0dd818703be23c2022c04f2132016484a83cd0002404c0258f81007a03bc21896a7008a515c3a387490afe16d43f180af01b6406c82e909c80d7016484a804b1f02010c027909908fa122484d909d08625a9c0228d2d0e8e156427840598002404c0258f81007a010c1e984172282426c232848910064272025c043066e010c22080012026425402c909b099a10bc6959095009e426402c909b085e0004809804b099a52cc287804323da226c6984059a22a053c84a8043087e001c93a904d016a0004809810900ce13340279099079a012c046805907de01ac39d87370f7a1db409c821d034d01ae0279099079a000480984cd009601641f78109042e084c09c876f0f7a069a02cc0012026042403384cd009e42641e6804b011a1fb43f287eb0f7a1cb43b681390422069a021c04302c23e0402c842d212d01660009013007a02b40508189013a013c84c909707a201ac0468eeb10da5cf405b8fef0ff646ec0cc8751207e01f49c7810b01da1cc409a908d042247948268059056102b6056804302c23e32056d09b008602b407782ae815b013c84c809d212e5cf43fd875100860004809938f055d028604e8043212e013c84c80012026028484d81611f023e3401e80ef0341028604e8043009e426484b83d10002404c0b08f81007a31ec2168fef016e37943f3838f2129027602181bd212e000404e84e5213a0304050909b2256438c9d391230a46221c0de80012026001c0ac93c7003a40fc0c591cb1fdd028684b8043013a))) (q (ReplayFast.packedGroup 6 0x80406d40ab82a60f8c05580ef041e09341a583d70c6238ec08640ef81560f8c60e93a70246054c1ea827681570f8c60e8315274e048c0a9807101de083c13b96d11e7e08a411383790c063dac2d083f519a602ac377879b1b2a04146d043e38a0a13ec696860309f614146968153049a0d1610783e2849b4e9c09186c702a604340c992371e7e0f9c1fc87a7068a093471d85c087c7366cb7f8d9687c308645de434582a60d141eec4fb07ab5a0c6d843459b3611546cb40ef9756154c9d3812302a601c46b8820f187609dc40a83812d6612f425d80ee855f34cc100c50507ad073e373837921da0e8c872965d038e175c393415d9c0e13dc6ef415382ba077c0a9415d839e057410086cf0dde21c441c8345274108060ae8201039e28a472c8a06839f05740e78a82840315046c941cf82ba13f44bc8603270d0576100815d1a6e13f46cd415d84021c040ae8597039e070cabf41cf82a606b43768689274e4ecc09283e718ca567c91e415d8402054c0d6815d009634cc27e8e1c82bb08040e793a7024a12e41578017240a21c443787c1109e43e438b815d0f060f820aec15d1a6613f470b415d80e2083c0ae42af83d6054a0e7c1530096073a100c153035a14ec10086cf07aa1b1ca1c93a709724ecc092805f07ce0fc41fb810d096e222c35582af07ba48f41f0cc1f021a083c75f43dd821a083c6118db90e022a42157c7011b7a076491e82af1382398a1eac15307aa012c98543d582a606b41ee420182a606b410083d513b20f76380810d26b24c4c10785972afd0f56025815284031b1ca1c93a709724ecc02f83e707e20fdc0868633006e222c10086c91b2e1c040ec923d055e270470f415382a60f7428284fb12fe0f5469643dd82a625ec0a9837f0a7650e49d393b3024a0f9c1ea834b183a3d848798c6507ae01c42d2820f0d923aa21eac37f27660f9c25c93a728721b1c1f883f71cbe043431994c511161b2491e415386fe5a841bf83cd0a760f541a5814109c20f9c670923d02a60f5eb308d3287ab0dfc1e6837f1ae2317c5dd8ce107ce48f46d643cd8a7a13ecb508d92879744b4071872705ba1a1a1e4c8a91e92097c12e9006878709647ba43bf861e5c641c294ed04b221821dcc703147e1f24be943a9aa32308a1c6d3412a550d8e1bf886486c316549f3821d28910d1e2ad8c4e868b070ca8c433b87c255aa19bc67508350cd610e832705aa13443e343318c622862195c839043a131a18cc12d03250bc6b2a82f086230dec2a984b9286e4e440bf83d52dba1bf4b7742ff9e9e07ba075c9ab01d502861c080a085f3024c83342f18c6a3f22174d4f31f490b2e18c96ac85873dbc4b640c582060312159c98f06fd0ac62b69392855f1b1c33742a38a922bea130c54704c10a4e33c8fb30e4909fe0258d3284ef1aec63b40c9807e0324805420984ee101c1bc8209279e4dca13bc27d0d52532c104426fa686061a135ccbf1ca20e1468c42359c9e330a10ac2150c0236ca10bc5c926a6274210acc1d0392083c0978c8c842708ec108c14b100a0002104c37904fd080e7178f7283ef54849dd8aac83eb0de4180881281d703ac5ca41f18d9a3aa20e1c20f021906f610e82f30bce35d20d9c7c127cd06be8cd8359126a1ab426e41ad835a06bca1d8663000906b630e85670a9206b441841af8c3a159c2a48729035b1ab45198532834f216c9d991a28347198c896857124650686004852c833b5dac8d782b8832f1b745e8416f809618220b2d2cf1b1d05761938c2082a71724038414f8c02507209ac645155a2254aff411d862a1bfa08cd25122221a1a025c04b0c063e64300814f0c7a046438785510a92163c2c580030d0e259c0f5811d0e4a1abc373835b06e6433c260411d83d618f402581190b1e162c0018687029e259c2a885490e1e1714300811d06b6075c09a86c5066a0cec8cf8372826b053c08c804b0b1e18f42c580030d0e075c4b38152823b07ac31e85f7009604642c7858b00061a1c0a7896705de18040eb811d1b8204d40a9c70f06da0dc418e9798826b0e0c0ce411d829e012c3018f99023215442a4858f0c7a162c001868703d604044b3870f002e04749f18e67062a13048a4411d829e07ac00b804b0b9204642a885490b1e18f42c580030d0e17dcbb389670e1e065c1a3411983d6046433c86850b1a129424f804b0c063e642e485f70c02053c31e86c52c725a1c8d3932302ba04d47a3816909c2533c0a995eb1b823f6c58c8cf9023a399442c87d9108a48545f48be52b4a2f0a0a9d5d90dde21e43f0815302de0594149416f835a1dfc67d41658dde21e43f092151fb9054e9878daf242a4bb209ac603092234e409a81530eea25e20aeca630e560e8c8d583a506b6005c30780e282331b149c1804b0c7a046434386031f321724300814f02ba469c7c486650cc6077c0f481d727f6483c896849111aa4ac44a988ff19ce260445682f31f7d057631e81190d0e012c3018f990b9218040a7941d234e3e249fd84911a7204d40a993b312f104d6a0e8603026904662c8804b029e19ec9d682ab263a05740b281190e4d05960ae804b275a0aac69e415d8096053c2e486031f3217dc9d682ab0c02159c67f93b3283a216c248813592ea054c69c41198d5e259c15591c3263a4d5411a404b8c0207ac0eb81e903be) (q (ReplayFast.packedGroup 6 0x2b6300822d0c0e06bc69981eb015a484410c84f9177902b63008607035e34cc0f580ad02ea06548c681c3061e08ec777843320d5070e6998cad09f232f20d7c6f30d5a02b40f5833f0c02181c0ba819524ce448c8c681c328c20934157821d064a06bc3aa952110821f24b058c96835f06bc5b584f916e106be0d78b84864b0c94a908b75035e2e32192c21d10821f24b058c8c855f180412683d7061e0abc5158ab7064a18d487442af9636182c3008755055e0d120e1d12307ba2c6c1ee918d2246499c379819502ea181c0f586ad015a0cfc1a581c316221b043aa83e306fa0c141578b310c6219144b4954887c72acc36a8aba87bb463489192670de606540ba860703d61ab4056833f069608740d796ff192506be10e830f0476000477781af1bf50d2e57c834b190235fc11d875504222e4a1a5c21d0d8218c4a8c8841107a1f24b0583dc83871bcc35680ad03d60cfc30086070d8205d40ca926722464634317870d2a7618fc33f86810c6e07c40e1834b15f230146a993bd1d7220f41eed54919090d2e116834b08222c144f8434b843a27ac0b3900d085e403a0e1cd3318ae02d40ce40ad82ea499c891918d015a181c300830b235234cc0f581dd2ee250f472484d7069608b40e1870d0cfe1a0431b81f108c227ac9088113165a0b5636a8b488387463418586070c025dc4a1e81dd1c92135c42b419d995a333465e86d5199102b616a85b5231a181c18580ad06fa070c0a583050c7e06741eb8f8513d50f5e56e82af15c102b6933860723524634891830b05aa05d42ca85b507ce1b0c11681170b7a20dc87c837703e202b44f583c715ba2bac57c838308c21c6c33f911715c102b68c682d50c0e448c1859267235216d41168117032a0ddc05686850a761184642875516d50d2e1be8ebc85ab0c3c0ba859507ce065419182d50f8a20f42dc85bd041e16d4933860706162be48d48dd9185a0df475e89d1216637921a2cab3049a2cc214fc37d078e0a7c81a41b99f0610cc21690a2835f106c20e8035207505d630086f30d5a07ac0dc833f035e06549339123231a05d4144822d068a334472d8113061e18d476a917a868b1d546db433f8a7613641bf417583d6499c0ba8b41055e2cba0bac1eb035e499c891918d02ea25346578cd1198e32fc5bc821d049a333ca8c883721f237d438d417583d606bc0ca9267068a0874b0587c5107a54640ba89e717a63934126c5dd067d05d60d78345043a0654b0587c5107a54640dc86f30d5e1ab49339123069613cc0ba8be31cc637e41be8bab09ba4ecc5eb4175835e0d1410e81952a2622441a584f3037207ac93386f30e363a8c1c1814b045a2ec412681748697499c6cc434583d6499c70b8e4509f2181c699424da76644ba0dcc1eb035e0654933918d07ce06e43038601049a0d145df84f917210d160d781b90c024634933819503d60f9c1268607206634cc27c8e16862710b4836424d997e39145e9830f0442290a0dcc6010372181c1fe41b986fa499c0f58195224609343b2854b09ae15cc0dc9018849b0c2c1be918d0c0e3af4bb884d72879070e36193310c7e0c140ad41afa4ce30820cad267035e065461041af835e070c93381951b15070e0ca9267026207745384195832a1bcc3579267231a070c18981af049a2c720d7c125035d0c4e09281af0625093611d824d00010c4e0e186f30d5e06548c69267049a000411d81eb1b0e0abe27c860715f1093687a8201900a40d20f8c8052a1a0f1a0e1c1c303e204c412681eb0401093689181dd151508060f881310386448c27981dd152d07c60e1912303d6307430384ff1829070e0f581c3183204c40e186071a5a13fc0ee8a808387181c0e1819509561bd427a8af90c02272469941c389e630720cac125032a06be30086f30d5a181c26e9771231a06bc0b0943c832b4634643918d1912181c8c684f518e505767da8fd482a71af463e4123809608b2055c0ab03d603be05580ef02a6012c0ef8345021903be00b80ab02a6048c0ae8d4f01de02ac317876106f60434025942922f905760d686f90dee27748be412381de054c09186cf1a9e1a6472095692806465a091c0ab01de153c363804b032903be0ae84f71b1a03bc055815d09ee048c0a986311a9d03be055815d09ee048c07781531bde56fc6a7415d815607ac0ae80ef0156054c00b81c31b3607c410089c72d52157c97042018402247cb54855f2045080622a8bfd1ab6133458e41c382ba03bc0558153038638647128dd31846481443881df11ca2a1a0e1c1c30efe07c63188d9683873f645278dd70c6211542668d5a82bb02ac37c86f7182606b40ae4123993a06b43cb40ef809602ae60780ab1c72048c27d81c31c8e1bdc36780ef02a65aa20e1c071041e02ac09184fb191a04bc60e412381de02ac0a9812319560c4c708412381de02ac0a985051a5a070c4f4812311e9070e07780ab1c72054c65683131c3103be0558e3901de141427d8d2d0c06365a077c0ab183a3234097820f00e20f52055c0ab024a05040778d9b038607c2077c0ab0282054c07781c32dfd03be07786f7015604940a9820107ba365a100d6a91ab6338a077c60301dd07c627d86cf1d523072077c0ab024a054c1a58c3b1ab618c41578071041e0c9c3e48879240a1e6c07780710bee083c0f8895481df) (ReplayFast.packedGroup 6 0xbcc06b82990e0206443c787df2429035e3d987dd2429021610c88ea8023021445580d7134a066c00883f701ce27544af93610f1e1f7c1d983832af65c1c89440e787ee00440cd89a501ce02340cf896112ba34144109167232224cc46793e70c02258a0cfc0d70a8200440cd89a501ce0224046819f138612c428f882122ce46444a488e727ce18044f1419f8a82022404693610f0e1e3c8b987df2b0e1472073c089011a021c49080e71239066e4d2819b0a7607e20cdc9a50d861ebc5d18089011a066c3c5878722ce45cc0cf89a50022021445a8921136204c4a2291911285066e00880850112021c0cd88b512423a744d8419b934a0214044808d2322066c45188af114a22849ad882122ce4f9c218419b811202340cd819fa6b6147c25889ac833726948c8882122ce066c48c88dd127a4f9c1ff419b8112021c21b40d781ae0214460801113c2022404680870595039e258881c81af088c4c9819f0336039c20a88270f220de4044808701ae10de74e8916882b022404685211315035e4d286c301ae153c4c2419b81ce0044046808b0336215441284150096067c2a0957d132d1056044808d13b614844e5419b934a0234045819b1339039e1118085116e1054411885301ce22fc9d28431809622ea073c415104a102407344158022021420a88b481cf0214452863b07ee229c00888972bfe09f432180e6882b02240468521116510268c889a484470d9c0088089011a021c11189e10597207425889d28447022404693610f0e45cc9c5819f931a004600882231262088c0d68c1d06f20b2c0cf891884470fdc044808706ce102411183790596256474e81311df5088e1b384150f5e269411184090d860fdc9b0878b0f1e459c3ef95a7076e0ecc10782ef070655ec1bc938527b20b0220ac223035a264a111c40906ce004420a822313d910569b0878b22ce511449f8125274e26f2204c01108120de411189ed059626f427989d284470de44d287af044510264d286c3035a10244a4837907e24e0a204c9a50d861ebc204854b270910263d789a50d860de49c283f1127a13cc4a043f1a1da1494b2e42cb8f5e5e720cfc4f3123900460bc82cb033e26941b393610f0e43e400843ef84fa18ec1f740118c761b0c13e9383048e266c36980110d660fbe9cc93730a520e0ca28862880234dd400886430a4e57fc89a893a86cf021445542cb833e18ec4d283791326088e2a492ba8337568c0cd419f933a2694361819f0446264a0cfc08507e21bd40cf88ab011a022c9b0878d0f22214c20a419f934a18c4300899682f30fdc4ab4085934a0fdc20483ef131a021448b893b02f21ebc0068985011202349ad882122ce240486e88d8810b0fbc0bc81930d861b8c18a8437010a0b2c0cf949f06cd067e0468087033e0d5c7fc419f88621ebc1bd819f257510c6044808d08620b2c36183150dc6527c04283ef02f2064c21b83678c46130c89a42cb8f5e10dc0bc819301120234043801d02f60b2c358835720863f8c310924506cd0b2e0bd82ca810b05e40c98437050a0c5437186c3010a10ec86b80330d7110ee21d805b18bd10ee2a9843702f2064c1bd808d010e0d5c7fc861b257510de1ab831506f60dcc043808b03323fca1f7c37b07dd10c61ab9042882b185c345870287db412482085d3208d0d9e3438a0f2445066e2fd899a82f34eac0bc841503363f9a0bcc3ed02f209f421b417987da10546f4817908760d9c2188437adee28ca1b3c367086e5b043ea443b810e022c1ab8ff2886f1b0c8fa8f9b230a1b8c36f8cc088630a0476d89cd291a1e8220cd35b136d1056361863f23c9103e7f890010ba63ffa204c37b0f5e44121ffc04b136d0fde05689a487e3151445543ef8d861ebca7043ed8a9a4eaa1f5cb5b00f2306a1f1cc0f079b07641bd85530d8e460c71c40e98c760e0403c8cef0ab603a43598c4e869b16d4116402586f612e47e0817f004a2f1c83343118622171a021d7a907d60f8c27d8a2907d618d41a68c5f079a010a1f5d7a918390f8e1f1820f031204321f1d7a90c6a2b5c2a28c1c87c33f3458c8dbb19f22e9435e96f883c307440f0439d873a0c1431f8e0c87bb09ec11843d78aa61b1c99843598e5e0ae21a5c4610f76096412d8f53180d0d1691482c0867f0d6c6e08b19016a325213dc0350c7616c413d8296864b18fc182901685ab342411842afad26308a14bc6271ec618aa126c01d006248d2109c5950991011e0e08046842331047568e2684031be40fbc4b11391070e96e85ff25cd06be6f395dc833b43d4a7f8200808b06740228c3c833b08741f040ad86b202b20bac2c100a6237a056c1750c0e02b4300819d187a1654565918d17da08ec696891f2246311437986ab24ce06bc1168b5f008a38b40fb86351a9220dc4208c2310861ed431b970b0c86189c13490f5052e0bbc21289eb0616413a0d7c37d060a18fc1268c230c8a35820cec0ad158e067437a86070c0202b40ba81eb03ba30740d781c30b2a13e44be84c916b1070e27c8d32835f15741be83050c7e29441268c230daa4984699419d8c0e1804056817524ce448c8c68c1517ee3174206823b1a9208445b44195816a2cb2056c6010c0e05d49339123231a07ac0d78d33032a06740e182130159070e5a68b2d05aa2cfa0cac601035e1bcca30824d1626))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec6b48e0104921b7c2da828f019e0e7489182950fe20bfa14ac16d107d0a3e38981fd084217ec6b482490b6a3dec31f85752e061084361938306f20a3442d8f851ad50a3699e817484cb1084132426d8cf2082a132c679018a082a124c7130c7e07f421086c30cf2082c7d983790b1108be13693bd1b49088e19387010f8a20f4b3741fd9b5607f411180db0c0e36a2115c2cf2901088e3018d2e83fb07f4111822b12de30242fb8d5d0d9a08bc57c967b10de1f2c2fa8c79061e08ec197838300f908be4b78c0917162be410c812f248631e2115c1fd0c06088e11181dd1b4614b4373839916a210043db822b06fa0c1408e863f19b908ae021826516c22ad45fe8bca8447012c06d804b072e3cf4921852d1c0613dc6ed8c29015507f60fe8d2f0c06088c00b86ed0c6e17f4116835b25c604341158bdf07c63b4cb43422b997238cc05a8b388447124c30a8da30492306a0fec22303fa08ac1bc86e7074643942fe942103be0472115cd5f002d088e06d804b03fb357c0e7801683f304c4193822f284507c611d81b3043a18b20e4c28d052241620d1c1a3051e0a4477c41a39d9e0a347684097a0aa025c147905a833f0204755419d868a46f20cdc187032b0ddc0b241918ade15c471b41658d5e05941b7418d988e2b520b2c6e70dbe02e40f381d50dca3cf4896872b02d24e9c0ee83c502da06b43518525275a4cc411681c9033a2c641e481650a4506162b7902681730f1c79e83030171039e7228b3f047632f205ecdc1167a08d42ac80ba81731b7c0738b190dca1b9c36f81f10002052c05c80bd04761b7c07381798dce3252073c6e50dce052c36f80b909f61b9437381f102961b7c05c80bd01ce000411d8c8c81cf1b94373814b0dbe02e427d8b10817b1b7c37386e51b8214b437286df1b8213ec27e8d670c06391205cc1f1017237045978bbf187e516c65740b9800202ec29680b9161a08ec655850510d502ee65980b5166502e60ca8cac8167068c393408dac42352c1bb9626811711fc8ab40898096485a015d6b90055021e13e818527310216a108cdb04a501be362918312e25c7c1ae822a8023004403788710dde1b344cd85f7010a004403788710dde1b3c4e297a912390216008806f10e21bbc3678905010e02e450a801100de21c4042408780de21c400895fd010e01bc43880bd12a1021e05c801100de21c4b3d8f291335021690286ef0d9e274a037c91700de207c3e087b101120234043808b016602ec073820f064e0c84092869f0b8e240414d80851319039e05980110f62021c04580e6817702cc00887b1010e022c05d80e780e2265c583890081770f9c10786910b92265a059c0b900de00441bc863b131613ec3b0899280df01bc4c240858e02147a037c06f011a022440f935b0f1202e4043898d122e3a7403c88aa80df021405d8901041e1ec4037808701160a5417988d8810b265c3d8806f010e022c4808b07053a2322037c01100de0214059819101cd02ce008818d02f201bc4ab852d0166481406b89f8831b255c00881a1010a01bc008818d240a27ca0c6c011010a18dc4ab8377025a1d844db84f7138905e6042801112ae05e40378957002248140c8818d01ae24c20c8c01100de4814042895701ae27ca0c6c20f043a0884008806f240a255c47b8473118502160378085002102f600886cb017905e6296806f01cf252c36880bc81af100405540bd8dde0042042c5f72cf6266a037c95710e201bc06b87b1010e022c07386c700d2152c05e892712120ddc8c18615010a0a6a05ec84f0f62021c04593a5017a2c1c31a952f0535039e4278789132e4e94008852d0112021cbe581a1117e308c74e89b881af21c440f80110112023406b80e702f214b420c89d682f3023404380092782575c153822d268619d46b781bb1d32260c0c340e790e2004407389970a5a035c107884f10724e941d485e72bae242c9a187f105f5039e43880d7041e1f0400480110a5a252cad3892681af0724008406f8022035c03780e701d602aa073c871103e1b1431e94830a7605e40088071041e039a0bcc089011a54cc49040e7903e1f04044808d2b4e250cb00851e80df039c2d180110dda5074362863d29060224043808b0d2a05e4288806f052e14a47f0406f82f20044376941d0d2a1b1431e94830c425dac2fb9015031a0da4294806e831b02240438fe51fbe3fa20bcc0110dda507434a85a30c7a18947f3865d0cb60c22073c0e700221bb4a0e863d009605e40c6807112ce4d9c07082e50c06235a0c6c63d011a021c0458ff50bee2bfa0bcc5111add039e00886ed283a1b1431e948300960ddc1cb812d137e0044038956304564d548fb836b03fa28942928a2c81af1f44008807107224f041bb89672ccd02f600881a1121502ee0388010817302ac00840b3aa324ebc9d2401182f2004406b88f90022035c461801101ae2694059919111f502ce00880d706ce02cc48393610f16459c4d293e70c022422059c0d70022269405980bd017202ec0258909232223ec2fd830f1186266c9f3821d04761b6c2ca87c50f7e20f490388490f9659bc84882630bb20ccc37d84270ebe13bc4e440d781ae0d9c044808701ce06440c685410a8e049447093a711b9039e3c5916701ae102446689a51192577430088ea81af0d9c04480870116) (q (ReplayFast.packedGroup 6 0x1b7c3728dc1033607942558d8e83cb1b7c6ce419b93921bec1b041798dbe05e20cac6df02cb303c11f40b9872e5ecc79e81e720c60e5c0ca83971e7a079c0ee81eb2f6602e40b286af20a6453450d818701c600c47cb8215050d05961cb8f3d06ee58843938d63008d053e37c887e812f415404b8fed1fed02e60a7839706ee02e49b5414f87760f141e0936b27ca4a340b2912a8167053c03e814f05fa053c0f2819b072e1c9cb1086c506ee02cc30f914d16ce26fa0f2c19b072e085cb108f3d06ee02cc0f2856d1ac607b4071419b829e012c0a7806f01660cbc3578193072e26fc829828700625ecc0cd414f83ba053a10bc729091a1c9a10ad12d1a05053e267814f0166043410b83971e7a340cbd9866324d6085210bc39706ee3e5c25197b3005508568948d4b2686066cb31416b872e440cbd991a4829f2e3c1cb91a081670ddc1cb947102ca079c059414d95d2012c5a1814d16a62a54096800c829b05aca04412d80fa17dc300814d01d6053c14a94f30259053e0258379042a085c18a814f00fa089c6a1857a844f03ac3008603009640bc6aa4217829a03ac03e85f70b92089c0a78379186618042fb812c842b085c06785f70c06031c20e80eb23ea012c3008d55029a089c2e48214842f17dc0a685c9044e053c1bc8c3301d6180c300807d042e034406f91f5025a0e84509811d249e21f210bc14f00fa012c0f7421592360d148f540eb829a01f476d80eb1fa22a246858d5f0cba4aac065859283532fd411d8ad4829b1804038804b1b66180403886031a721804038814c82d71574599407d8bea05ac68181a9045208542d3814f00960a641be94310c821b14388807d029605a419f407d85f20a6403e814f0c821b141be871102d6340c0d485c5042a169c2fb8601009650c41b28555123641da0d4c16b1a0608540a7804b05320df432086c513a2172c3588711035213742aa4215829e17246f289d082d705ac2e489d10cf201f40a785f70c82085ca0c937c82d7180c1998641029e0a641be943100961b142d3821502d64cf44e882290e220cfe7b58554842b180c10a85f727f24fea199c2150c820c1403e82f90bee0ccc33c814f0c060df40a5836906ca3f3c1a18bd90916085c2118f99267a274210ac6030c02012c10a8d2d09f634e2199c2e52b5627da17cc3050c82053c80b42998c061804034804b1aa901f6a18839700f90a3e3f8800c84570e148f341b38df24c1209ec221045504e62ca86db03661f34422917929ce5c2a05dc35b051d02de5a886e701c6125c53095cc811b0ccc006c6030272180405d808d00de18f402585f71ae60a6409e935518fe0a4c34389250cca5644006885b24ea032c05b812d802e0cfa006c12d001a25ea09ec63d0bee02346b9806f143e0a641a2860100e2172c85586b109ba269c09e4299811a180409c85f70c7a35cc8808071009634e46e08ba51632053460e8d1d1c26086414c414d89f2367209cc0bb011a01bc31e804b0cf6287cae691c30e4e1c942ba854b09725e741af8538825b34b424892b11a9e34e205dc63d0dca02343018d7300de1b9c00b86df0d5a012c50f812d0a9614e470293c70e424f741ad8dc1017600040a68139081a08ec641414da0625dbc64a412d80de023431e86e50d56180c6b986e70dbe0d6c00b804b025a1b9436f8dc10dce1c74b4d8d390176000420680bd219504b631e86031ae60d6c00b901d025a53cc19f412d9b82367469c8b19081a41b47d1825b04be0004a8690b0811b012c09686ad0d6a12e4046412d825a170c1fd83f50d8a053435b82f906ee0e5c5d6414d80960534197863d13f601bc35789bf20a60a1c01881d5030d053631e86c528c904b631e86c528ca012c197806f025a198c31e959102990d1625d9298829b414c35788b8825b01bc31e804b065e56441cb8a6480df012c0968333029a51042a5806e829b0cccb8f851112e2168c89d814d244a377422d43338c02012c49c432f81ba03841cd866528a503662fb84cf1bfa08b408680d90706035c43c87e110e20cbc679956b16250cbe41c85e71ada25ac563430981ae21c435d88590efe50aa181c5051b0d035e06b86ef0d9e48146cf40d781ae124c07742ff845a043213bc2770d1a1a648f942fb877e461c27689c88023004496542cf802212ca166c0110fe90b2e0089240854f004439d429d8b524292057c0af1a490a6e2b58be6852b012c1bc93ad07e2073a147c0bb1b81092e2ad8561195508ae31a85e2809f16d4115822d0bf62f7c0278713233a08ac82291c32b9a07f4125867d0dbe1a041e580fd08c1092e38981fd084235a2027d19d04561c4c0fe85b50bf60a3c5ff8b61045a2f7c1258acd10820bcc3d1804f04cd0a3e4c8822b0e262f7c14781fd052a18d49de88410f9216d411685fb233a10846b495dd18da2b7c654829985e61034830429593221c4c1158ab5051e16540fe8b7303661b6c0f8823b108a10b42ec428f8bf6312c8ce822b0e2607f42da8d11179208841168b3b037a0bcc027c075009e0d3a124c6352e2908be166948084570924389822b1e9e1b7cb79863f03fa10842da86c327060de42fd854f14a235a441f8f7b051908ae147822b161e357c60d821d045e0e9c1bc88412af61f24ac49626851f26441479307124625144718eb913b90a3e38981fd0842) (ReplayFast.packedGroup 6 0x10cc91c978d053a05a40ef8ef101563abc53a825d0319089e0af9334833f057c06d86c50d8e0ff4143415f82be003a076c00f02be00a477f8081001e1b1436380db07fa3c3c2138f1124723d5c000407781da01da040ce8305b639bc2738081056239b20afc6c30d8e12840b2415180523c2473b82b51e0d03c624592cc801f00a438286870e0e1b0c363859102be355421085fd1606089c0cf8ed31dc63b4412f81b709ce4f7ca10833902360544770846b01e2003c76e419f82be1b1c38385910d8600a46aa8b030bfa0f3c362819f0e0a1a1c33a97dd08965edc1f38d9901023cda0afc02902be0b2c78080f11ced057e383859100521c1434386c50d861b1c7618f3502be3acc04084e51aaa3cb42fe848b083e21d433a8ee082bf057c78a42cb85ba10d416f82cb10161d2cb539789271e0be40b481631d3d0be636286c71e1e5f2476942df9d8a058c78b42dd9cde0b6e0b18e788597160c23586c50d8e126c2108435085e3c2a158c1691cf1097e158825f1ce60974766425f84be2452158c0291cee3b4412d8ee6853300a436287090e0a07ec14c41a38052068c7488e8d05163a3a14fc10320a10a1e0148e7708663c0a013ce7b1cfa39cc0138e74809b0a1c73d804d1ce50a66576822c852b0d545744287808200fc76c427f886a036a10bc42501b5067e99693a2805309fc01482dd05b6085c0b3c6a30d52491a0b0c1610882059c75d8f1109d6067a13fc3bd078a1b14354827f1da60a7c116427f83d6089e36286c30d8e0f3c5818a85043a4cb470d4029805245ba085c6c50d8608b4085421780522b64361835b0d8a1b1c1168ed3157a25dc08b80b51982044c1c28f0c820304040f742058d8e0dfc36286c3021a2af473483e081b708142fd80da840b34d410b8937044e081466c422795f2300c69680db0c0234cc248821d05f631cc8c880da844b1b4c11d830f070a194a10bc60101b5081605680da82df02940538acf062a0e7c9cc91b102f6253a06dcd3901b605bc102827f0d7612442da8e3901ae21c44fa8858840b34e406d816f040a34cc71c80d710e220e410b83a9041e077c08642179a72081414a8d32840b012c0b7c16f1a66085c102853b22ba4a9c102421781b608140c992a6840b34e406d82050d76124410b82df01ad085e69c80db092231cc3688c52840b05bc0968d3282df34e406d8e3901ae21c42da86bb092227d442c837f109a4a9a06dc2051a7218dc0b780db0d8e1eb20b7cd39040a085c11282270d76035c4398491050e203c14c89b3048e05ba14cc9b314b234c469c80d710f218dc18a827d076a336214ace5915f10a1e5c2853b25a625d2114c2c901e20b2a113cd39040a068469942259a720814112821701ae21bc87c8b85126e34c4567824700f20e0c69a8fc31a5d089610b8b85080e1a940148f6500f21e8210bc0d710e234cc2f38c02840b34e410280d710f21f8410b8af90fa2485466c4217809634e40969280840b34e46398071041e04bc601411d913e24ba06dcd3307c65a1c0ec40b58156036c059817900de089405a8ceb1bda1b349b6937e816b01bc059811d044a085c376818501b6124c1ad8227148a2a645298a090476279405a8a17100a094c1029372844f14040988cbd2cee3912112c1850926076210bc0b30dda061403780db023a05e49b593070706182461886cd0dde21e43f0934f03b230349f282ef07622fea06dc5f7023a17f40f180da839f0c6c92a418582f2073c11386590e4a4c1c5e08217030a3d349f24217839e089c0fe8179178204741f1822700de05e432c872513124d340e9d65703a507f603c8d5e839f124c0e741e38a060c0a0e7c1e3023a02cc1c08107039d078e08e819283a71aec37781fd10e1047608e817903c6035c438821716a205e4b79804b070229440e941e3ade606b411386590c6e1c949bd856d03c62f9a10bc2171072012c0d684930c2a089435d96f110b10896b528cd512560a1ca8c4217809606b435d81fda2e207f442c86f91b0907f6b52932f0bce2e5a0f6c59f0b3a0894153412383b241e208ec10d024607b47c5863f03da2d440bc96f3075606b47bd80e32316197c0869417074604720f6c1ad02f2089c9b596f3260e1964392856d0562234c066901082f30654025817883cb0dec8c14179845218dc0ca803902f21b9c351968703b2307a0bcc1ed007305e401c8195035a1b9c38982170a0613dc0fe86f90a7e079414a97a917310a5627b8bbd195a4e5432841e583ca08a2143d32f0a7e52f20bcc195009605e2114c6df0dce089c61282870452065435184070dbe1b9c11381ad0dca370410b82152d2e378401c902b0f7e24fc08742878dbe1b9c11386e51b82085c10a8195035a5a5c6f08abd045240ac11fc7bf2b4d08a636f86e7192a089e0598016842f012c0ca4039832a012c0ca81ad0dbe1b9c37280391b82378461a8ca51be2066c59240398dce02cc00b81950d46085c0ec855117b6089c6fe97a90071089e0ca86e70166005c0ec85510d462f6c8b881ad0d921c4c21081fd0dde1be443896a90f825a94b828a40842f1b9c0598017032a06b4351932f193e30bc6ed86f9025e19441079171007a2f6c08641e58d561abc0f242158b2a166c72e41ed8dbe30920f2d3730e3e4dd2037c12d00dd05e60bc86df1b7505e60bc86df1632))) (q (ReplayFast.packedGroup 6 0x1065358c1b0082043410781f91b090106020804d03b2035c438810d041e306c3e088392a260c84092869d070e47b2026c04100ee01040268041009601042a78005021a4a5410782772706240a03bc04b189101960029382809b012c5464041808218040268c49009e01945f78dab007e30743dc8c3880cb4644020404d808201343008da2809b01048c8804d0f821f64020804f1b5600fca358c8a809b322c020804f1b5600fc9f38b3716525022020c041007f00fc67740419b4236a402680650082035c43c87e107660e0c56784fb1c06010c5dc40658c06141406d404d807e03ba020c03f001e076465c403f808236a40558009007d01068c6803f807e02b46d4403f98360434107812f191500ee10d95ec8067176c2ec87150f3900a65cd812d1b45009e1d0826e803302d400c84930746596ca5486e70186198c08681270aea00142a593830e8900660868017016a0064116400f86520764679800f016a0bfc1948017021a00666ab86590c7606b49e482ab054a296c9bd400f801e0ca40ec810d041e04bc62e400f8da21bbc1158878800b00140078029004e036c00280191e2a00cc7888425222a3c3a019c0050032195478a401981b610a42178f1100323c3a014c0290e0a3ada007c00f004f05b40024019800a1b143638f30801f19e478a8019001e3c4200cc005023e11047878015885e036a007c0051e2a10a40b080da800b1aa400c870906de003c040800509423a24251847f003200a438386c50d4a1a8c38486c30d8e1c1435381cd002a303470690110aea0b0c05a85392cbe00d41ad8aed0215001600c800f00521c1c38286a70d0e001429c8026800b003c01487050d0e123404a803300761994391857101c63da40148019009a0014361816703ce5f6c1ad8f151dfe3c3476480011e223a4c16481b104ba11a439e403b8076003c01487050d0e1234947403b83d2003c019856900521c143438081000a025400c86a7048a0a8c2254033801e00a43828687004f1234948800f00521c1434380190d521c24391836e8033003c00c852f090a071c04080290e0a142408c84a127ca47d200cc0810082006400781c70d46009c23f84a3094219e4444872721c5009e002844b0101006636286c72f92013412f83e7008209a404085fd001e00a4363870508861a1c321848d0032019405a9276803300a4382808108861a1c3218027009a097c0028421001e155c00c8f051de63b74163803f2ec20a2401940198052020422193e50c16003c0e380410e0a1a1c00c80271e0201dc026825f01021084007808b00760f4403d403b807600fc746407b88de01ec3a387e32326143c229408b809a097c040842100523c1c77a8edf1d320b1c01f82912ec101de02d888e804f010400781c70122001404084210d4a1c1473e8e7f08de0f44013860b0c4a091407284a31d8e3a02013c04d04d202042fe800f00521b143638705004e0f9c22186870c86123493b80b500ca5f2412f40658d8a1b0c5a789cf1695009e04086c3000a01342fe8421001e1b1c73d806504be009c742848d24ee02d458c4065800a39f40148e770d8a1c24913822d1cd6177c144933300ba1d5c73687e9071d010600780810d4a17f435487090e0a18ac020814706d9010600781c701220204002804d0bfa108401486c30d8e1c1434384430946022c1768065016a1d741cd8e612fb60d6c020810b1dfe0004144935680cb020401487050d0e1284871800e809b1b1c040804d0942128c007847f00521a8c38486c30e0a019403b80b5241a095c87a801f03f60ae492281a3174901de02680810942003c23f86a90e1215ea032c081009a1284251800f00521a9435187090e0a01942fe94210c4e0a6415c8e89013603740e6872700ed026e05b90e280ef020402684a1001e11fc38386a704a200d4b2f809a80cb19e4026c00501021084007855700521b1438486c70e0a1a1c2fe927f0c864a0c9ef94210572007c01a80331ce63b847688edd280a3b3c769806508d20cf419c8eb51dae06d4162874b080a5ce2019c6c50d861b1c01940058102003c2ab80290d8a1c2436186c70e0a00142fe843d0d0e190c026927f284239cc15c8033957a02d4019404d80521c14040843d0d0e17f400784890d8a1a940e0804d05d6051c7b48f6f048a07a487e81e7230a08b4102404d82ce003c0e08005010210f424480290d461c14bed812903d6079c1e58618800b020421e80048067394c0894005810200a421c85fd0e0a1a1c019800f09121b1436186c701e2046cbb4802f0cea097c58180291e020204210804d04be01ec3a8880d0e0a1a1c2bf800500ee0b447934077810210840148f0104be01ec3a8880d0e8e471c36286c302a25d7c77b8ee11d860b1c9ab9321019201dc144925b157900167608ef52692001478f4033801e122401486c50d861b1c38281cb01da1a1c078811b0cea00bc019825f02b22c0c002816681db10f4040c15f010203b20afd33501b603b4007858d00521c14343811f2f8103b607680db001e1b1435186c30d8e1c14bdc8e7b084a39f433c92e5247217cc055899e81db036c01487050d0e3a04214842f1cfa047c73d408181b61b1436380ec801f1b14363808102be036c00780ed87fa10cc2168f22801f067c0af80db01da020400786c50d461b0c363822707fa) (q (ReplayFast.packedGroup 6 0x2d42da831501360f546e3855b189e363207cc03d021a0e0407c41418bea00f2021c5330051009651d8024807b00f40214081805259d45e740438b6a0bfa01ec0ab010200f41bd81a7016a16d4021837f176e45c43bf408186f605040ef83e303260c4424983e301ae21cc4388029062a010c35d81b301021c040828b98836706cc5ce403d898a1aec01e81d901ae21c4086820f0486095c6e8935d10b1095e0ec80d710e220443e097a9142208de2db85471b9900f61bd834d04ae00f42a682370051095e055837b038d08de1f1831501ae13141bf80b50a1e0c24156834724f508ae6638d1f0456396a106c0b500520c2499796a50a7e3964585420b837e3ed46b541e5afaa28d20e4c4f501b5070e2588ea317aa22440b8881f041a3f3a0d3c551038d048637c84b1245a1b648b6411f9f9603e631f81e481e3087406d9115082e03c42da80db01f2445420b816306ae047c34285fb180e104c6cc842d03e2322208fd2bd0bf6094a07cc5b50cf21a1430483e7065621c412b879f043a105c88a80db01f210b48368169023e1634a3f908307fa49cc7dd411f9aaa4e9c895947f05ae420a07cc2631ee608dc0b1902081e30c4c7b940a985723dd2047c0db005e153c41691b704e2069a017c11f0c0e09b412f80f1005e26440ef91231e9e036c2c2867b011e0a1c36f816d03d20d2c054828f01f22314896411f8c0e18044c885fb1e4a036c07880ad03be448c0b6820b22ea0e0c0478287035a00a437c858d263a11841a5897702a630b49b2921e81f33c6c21a842d1ffa072485c408f805e047c1e981c3041500be303802f011e19e48ba408f811e1b7c2fd8f18811f036c01791230d0a0a1c14c808f0dbe048406d8299005e448c3428287011e03e407882e704f62aba07cc299071a0a1c36f829101f2163c943828f054e0ac415a828b057310b483d42b5885a42b2158c433054f0a9c155828b084a3e42153cf7505163e3a148c38d054e0ac47ba82911e810ac61558291084a3d0a155c4251eed0a9e219842d012741ec1488ffa811f0e340168093011e473413d97491e7610b421981c91ff509b62c6826c805f0a647a7825f053615ac0e18f5d005e45d41d292b685470a8c83e842521010a8e214842f20f50a1e96180f1850e082c0d6912b01e10a7622191d6850f19e4078c29d050e0a8c33a81c301e2082a151c5f90c0a35a214ec299050e0a6c2e4827708423e1214dc85b0896036a14cc16d22450a1e1438307050e1b7c3428f4f0c0217ec30396f31ef63d1478c80db0036020c42d42878dbe214414382b704de07a43b1828f835a15b414d4287850e1c2c38782b910a2163c7a780f5051e15ac12f428f81c64044b864287839621440d686df250e15b42b58f6906f2358a13dc1b9180e3e5441a8425078509de30380da84df1c2ca13425f8006082a0d1c4bb0b56068a12ec22105e1095e06b800c800b00147524251800a0d62084c0050211089e0029162844b00147654205800a1d6a0ffc0051ac907ee002949e83f3001466f41e5800a53820f1c0051655073600287f88397001420341c7800a460a0dac0050ced06c60028668834700141a0419f800a47920c6c00526610616002970882cf0014ba54161800a5a1a0afc0051ca905460029652828f001418b412f800a4e12094c0052285049e00293ca823700148f14119800a44ca085c005222d03b6002871080e3001435b403f803e00842d9402b86fa079c0ea83950055003601f80db0096078c01f863d0dda036c076800d0bee02ac2d18071234e3d2c085949110c648940ff9433052d042e2e491a70b4618f42e38297244a014c42d80ef8cf20f7c9cb40ed825a00fa064d21516d9020661385e7174d013e46d82a6807f005c1f181df03b1005e01f804f002e323c680800e809f00fc02780da80f72f74ab58b4c809f013c00791ac809f005c1bd800503c615448c1403f899e00fc29680db009e01ec086820f0a0a04bc65e407b81b6013c1eb81e2809f001402785512661013e01f852d021a083c0978c8e807f14b460f4029810233bc60d803f0052013c6d580c900f60894587407b80f600a2072c6f50d82578a064c0292322322a05bc0412bb9026e0b7828081170c3c1c294dc807f368c3008029807e36a435d80291b56061414787f10116026c65c80d710e6124c4818e35101e077c9df409b983600a46d4803f1b5606143f897a91735022e002803f005236ac6d481850aa6020419481e5002d00a60028081011600fc6d48029002e50746878cb9070a18dcb438e2918c6380a045c0051b52020401480170c6e00fcb4383e28053022c01482890c1600fc0ef819280532e6c045812d013618c4014409b800a00fc31f96871b521c4c04d8e29236a0c2204dc08b1b521bd401f900306fe0cc2045c0050136022c6d48713007e02dc6ef97090c5e335418440b7800a00fc04d808b1b52035c43886f50d7618dcb43837f283a240c42c409b813636a404080ee8137001465d803e81170014045803f0aa60e048c18da6811700146d480d7010200fc203808b1a2633ac0748d0c811704b46d3827b007e0e0431f8da90d9609f43758ace8103077401f4077800a17749984041870a1f0a01fc0411b5200fc8c8860100ee2c3c2fd8c8b1b4a089460d407b8bf6369203bcdab009e368a026c3e901b5) (ReplayFast.packedGroup 6 0x2e92073c005184903660028d9c81af001467c40c3800a36ca05ac005134102ce0028a74815f001461a40ab800a2d4a043c005176902060028dc880f700147134079800a395a03bc0051bfd018e0028c66804f001458c4025800a2c9200bc005242d003e37383a32cb6030c8d0831506f25304096806522be0fc41128186801b00146e24009897200a2002c00d01560dec0028d410169001600286ed283a0032002c017001200341bd80870156009400286ed0c6e057c267835b001e50840008f5101ce21e427d822b047632b2007c00f002e009c26786ed001202ac006835b045a00141bd863702be021c9a6802500c61ad435786b302ce189c4f58447044e52dc2a681d280c70dec1b690e706e61f54175817f26f5009e00b84cf015600340118009002e470c6608027050657348f08feb2da61bb4002802506b63d6483440278012005c8e18cc1015600341bd863706da1accaca4017801200341bd80ab04fa005c180830521ce1acc33d9374802f09f431d8f65014201e41ee4009801a0dec05581a7015618dc06b8871103e00341bd8315015600240078087004a001403b802728420a14141807b0a9a05fcb9581ab07060e8400b855702fa14dc926874108ae4c747b4806302d227aa03dc07b000a02ac006800f01ae21c440f8077062a002464d80170706540c0b880d907f2317a03dc0050156003400780d710e2207c03b8027050a0dec8df83150012326c00b83832a0605c49c480d8802f035c43c87e1000a223400b402781ae21e43f08871103e00140558009062a003c006837b004a0dcc1b6817102f605fc1c18029004e190c31386291f0e1ac42268b8726b62ebcab58cea80ef0dec8df831500f209f40b79399005258ec8c2817102f63dec32d91b11a7e18a43588b87089a4efc9ad851d1be6156c6c3400f810e1bb40078608804f035c43c87e1000a220c00bc07b1a49003e205800d804e003c0558077142a0032007c01700ee02cc0078005195a13ec65e401780ee02d400680ab000a06b42a78081002e04348ff83dc8103003403b89a3015501de055800d010250c403b4081800a02040578a4e8103020406b8879000a02ac006863b04fa0c541bc80af153e34941da93c91c9502be0558081001a2b3c1c18379062a09f406b88790fc221bc87c8005010e4b8431d8883111a190c8c48aed05de0ec468380af07de071a040c005001e00346568123193e0de427d93c9197900f699e911f0339009e00680eb0155003617f814305fe0094040821901f2003406b8877240e00f408691a70156021c01281c505e6099c03a802708423d2c974838d0d0a0a6a01ec10d234e02040128219001a035c43887c1064e049401e810d234e02ac04386031e96168c31c8297244a018402980ef053503e6055800900190206025810d0102180c53d4081841e021c055806f1ea221c43e08327024a469c3018f4b007a180c06d806f234e168c31c8297010215cc91283fb00a603bc21540c9819231aa074c4131c390366014837f1936146c91692a4810f021c2fb80050bfa005a043c31501d217dc0558637010e08b40b0810c810f1ba42d480711bd614ac7e2844d0952035c438881f000a036458f8029277e021a06cc6e90b5201c46f5852b1f8a12a406b837f01f217f406c40e981d202ac31d85a90dd201c40828667024e072c6f581c7021a07ec1269200820b18ec0829680824f0a941c0810c820b072c0fc82a5021903a605585f701ae16a43748071095203a405a837f01f237ac298939881f321c440f80050052326c4dd851881d316a437480710952035c438881f000a2c7c01493bf1bd62afc226808799361462006c60300190096a318024807b12e499b93b2804f180c06d4025804a0014589402580962c4200cc12703fd0016002803d004a00641bc802703b2043406b820f10e220e4a8c93c9010e33ec6768cf719e2280c5674087800a00f41bc802703b2043410780d710e220e4a8c93c903421a6a013c0050fe200f200cc00501660062012c005075e009400cc03d0b6a1fc400c4025804a001401e863f06f21d846cf84fb1b6900960558005007a0f345678383111a220c3219189214e009401495b92dc1009618a8f3f004a26640434005807a009c71c83e3000a0762013c03d0c7e03a40b0810501d2035c438883901f2083ca8c80271b190416074803d0396035c43880f9041e20e4a8c80e9020a308c013c03d0c7e16d41bc8315004d041606b88711072083ca8c8243007a18fc3e085b511ca0c84539830d06f2009e567939903f2009a074c0d710e220e407c820f2a32050440887c1016a00f40d9810519f62fec6788cf7046e03a4526410581f2083c06b8871107206cc05a951910221f0401e81051352309c6e38237064229dc349816f159e39c48c2410581f206cc1bf810501f2083c06b8871107206cca8c803d0c7e21e41068691099a544a106c315183a308c1548a26820b083c01e838101ae21c441c951905120c540828c1d18460d1c1f54105862a00f41c080d710e221e43f087c106421a7c6728029020a2a942ad8d948367050406b8871107203e41079519007a18fc6758d8701ae21c43e08879016a305c6c88d8d06420c34567827d07060ed4adc8a6700f200a207cc10d03be03e401e810d25e616d4014820d0c6200f4086838101ae)))) (q (q (ReplayFast.packedGroup 6 0x226023808d0c0e089c1218493001a2d4437380270c86184c13483a3062a5974aa6915f040a221c0b1835080fb1b9c8c78608808f011c0078d56808f04b431f8027001e011c35786e7032a1b7c009822b001a00141219615042a0de403294c123f25e7429d817121ea00a405d835b021e000411a81a9017a48640908f3310420c7c41d9518808f019400780890aaa1eac013807d06f204b431f815d1aa2011c009829f07e6181c6b4883e808f18fc1bc8065001e02242aa87ab00fa05746a8826901722f0409680270e4e1ca433c804727b203b4160820f0cea3c4c050841f27f609da044c3790c7e003cbce808901263d3c6a54093801e024c33d83070e4e0e9c0f74093801e18fc1bc979d0112181c14980db004e35a4032812d051a1a1c04980cb1c024fec04d80c106ca2bb2060c4d3023616cc5fc4093801e18fc1bc979d0c0e0a4c3438663178201f404981c101c5022631f83792f3a019429d812d004e003c00986090e4e1ca433d8089228e09a496a409b8c0e4af2049c7250e520e9c89640898c86009c303822b001a585410a801722ed01f6096837914a101a6041829a8073046416a4027a3420e5c2fb80270bf6004c8d04027801e009c159930700d100ae04990b6804f17f401c85fb045a00ac113865f2342520400780db004e01f4343870b061609c40d9906a80fb3de493640278bf6089c116802b2902031406d85fb0406009c2f489ea807317ec65b835a805717f4117948100fa17dc01c81910ade3dec2fd802b09263ca2015c1a72c2a46841c1800f001a1bdc0e6802a80731a04a4085f701b6003c2fd961500725e8c00b80c309fe00a437c91a107061b94117800f01f221346a5802a807301f42fb85fb2c2a003c0af91a100521be41778383045e3dec71b81a7007101f62fd812280d317ec006824303425bfa007c1ad005200bc06c84b1001e03ac07381230096090c034800d0b2e1be442f917d01dd003e017804b048601a40068597035a00a437c81cb01ce02cc06c90a701f2065c00780ee80d3351c32c8637035a00a4017804b048601a43b080e701b2124c07584b101de088403e96f326d60d749bd407d835a00a437c802f0dca08ac17b823e80d305e47e281ad005e07fc01486f90096090c0d380e701b2124c07580ef0442244436e830f131226d41154039a212035a015c143243e035a009c383000a18fc0df802b06f2004c660806500fa01a408593c90292162c01c872480d3019429d837905de0014080812d020e07f40b7801700d101f61bc8301060e001408680e300fa040442683ce80fb5bcc9e481788027039c0df802b06020c1c79f80e30746001417783830026040403e83151e7e18fc13e824523124e648d8809b0c5205ec4a7805308f6497c241829a80fb04b41218005001a05f4426863106fe01a612780d680270de4002863f009605840fc8243043207ec0348013043a009a034c63f06f207e40b0804b0b264d0c07b40138112004a015c069005606fc002863f06f2512c03e912103de350c07a820b057a461410782690143003431f812d04860304343407d805621340b24069805606fc002810303de0e04a258069069221346aa4069825a0e0431f82e303ea08e40508199263500ae31f837900ca042c0ab4005800a0c1431f815b0251001601580051aa900ae2fa837d279201a4002830500fa18fc01580f30d0e182432f85e1031a534c1be828d01b6074c0a5842a81e7040c182807d000a0df431f80690fe200ac079818d051a00342ea83932862129c96392d50902182413c814b02821ab43588df68297135cbb883bb287905068f583e5034500ae0ea87f100d2001406d837d28620c1403e863f031a02e41928279051a5dac30481e7005650b42e686611a064a8c96381d3028219d49a1829d030e449c8f54141860a0ebc4e89353037209ec7d6838b1ecd049e09880b2800b001400680f386fa071ca18807d0bb903b60798174800b001468180ed03ba0c92076d43104ea328a002c0ed00fa090c321837d0c7e17f411583052e462114a1881bf03ba07ac0f392d5225a0e4413480070c264aa411a8005024e06a2076c1e7029618fc182860b0bfa0504321807d04860df4076848b03ba4b54134816d27d903b61be9431060a18fc0b581e1033e03b4172979682d70df496a80b924ed05061be83050c7e12740a08d5104ea05ac93b414186fa03b40e881a5234a5e5a093c07d0486165c2fa857f024e00a40348164824f15fc0a0807d024e1bdc12182298d7a036492580ee83cb0ebc006812d2c2a090c318884d016b1bdc0a188591122220441987030fc2020405a80c301ae0364751871b0aba0edc324838909f208a42c34005800a0792121c0051b75047e002811e846f001414a4215800a08520d4c005035102ee00280ba829b00140a64089800a022205ec005017908460028210846b001411a410f800a043a115c0051b81089e0028abc844b00145b14219800a4f0a106c005143907fe0028de083f7001472141d9800a332a0e9c00505ad07160028a56836700144cf41ab800a3f6a0d3c0051f990686002890c833b0014549417d800a39920b7c0052d2d059e0028a8e82bf00146914143800a573a0a0c0052b89049e00295b6824700144d3410d800a24b2082c005188503e60028d8e81df001464a40eb800a) (q (ReplayFast.packedGroup 6 0x204052806300321abc18a90670b525a046f586572e9a0f6c6fb4019800e0224121863503be064c053807d0046020400780a500c608cc4a3807904861af41138deb20e611341ad806d09520062011c22b03be01f405380070326022412186350d7a0dec00786370046020437c888104262094031803b004a12b405586d328aa021c2d6830d0239021e0ef8089010e3072031c031006a16c4063403b83be01f41218089000e029c04086f90046064c86b85af00c600ec60e40639c16154c5bd403b83be01f41218089000e020437c8d1b112218d435e8881104a064c031803b0ab6190c312844d291e0412053c1df00fa090c04480e7000e0d4c0c9800f109a18dc1088081033a01e407786f90c6a1af4187806d089a37aca2a822a80fb01f41bf4095812a029a03ec007032603fc159807c818f00dc1428f870c56121c0394089800e03aa03ec37b011200245e3855306f6022403e81cf027e492205cc637032502be00380eb010f020429f86f9283a090c31a822100ef041c2668a9a804b001c04380810df200940b0941d00ee0dfc1218213045501de0078077000e021c04086f9030a0584a0e8deb06fe361c12186bf089a156c31a80af04421c0c626806c8103022404040a5932a008a040c00f00e2020404a80c701a2034c06a80230172078c2bc408182c201c40038193010243f405280b9014e12349cf408186f65d341b983710d6609ca03ec07d0136029a005c5970c621bdc1144007801e072c0968243001600342cb800700e2022435e837b03b2004c1b787f10d6a0dfc053844d2c0d002e003808906f60202003c37b000e002c040c27d00260dc2005c0ff000e0204096824303b2001400994c301ce035c07280ee800f05c4040812d0486030c2ad800703b2213400580f8800f156c00982470d2e2734567822b089a190c00395f5271502e604480710171037e06f80cf01aa23ba086cf5f01e640c2085c67500e504260378042820f1af41dc4101801201bc26d407b88f601ca03cc16700f2156403d40ff8a7a030a07bc0e701d6020437a813c81eb03cc51740db8852036a079c42d01b503b621980da8193103406d40c589f2036a05ec50f0af900a629a8028817314dc01440a78a7200a2052c457005102860c180288137116401440938a5200a2046c565005102260bf802880fb12fc01440718a9a00a2037c54b005101a62a4802880cf17247c240478c02026a01ec03d100900460338010807b0b9c084403b9d460412015c143035600f410c9439097200ec0a3802b1aed00ee07380ef061e00ec10c81ab02864e9c092832303d6010406b403f870a4f5201ec143009608ac1218595043200f40d5870101d6039c11085bb10821f24a3b403d8a76019201dc143043206b4040402b897e054200bc00f222a46442249125003e006c0108051015a005c8f68c5f09c247ac38795fb0d6a48fc9da4017a22a464400b85fb01fe1a1422491df224a007c0568253267a036c3008075007600ac01e80db0c0213d401f8cea807b02b402384f519d60bcc01e4047881a59a44f79060807b2dbc5d781f116b900ae06d803d081a13d45588411005500f627a8b2280772c343009191002e17ec34291150892477c056803b19d600f401fcbb11bda086c1798a6d20bd00ee3009191002e17ec34280ff0892449400f80ad04a600ec6db8bbd01b64454656823b0be20bcc679403ba322005c2fd8449224a007c056825301b60fa46cc8075007e502ca8b88410f4633b401d8b70807f08ec0b68000807b373c5d48bcd1931009e6768b35070a2b7200bc6850892477c99e826f00c9003e023837b00de005c3008a510dbe2f0400795c121f9003e023800f109a005c300860701b601bc03e83af06f6041c13286df1aae294431f83fd1782009c04481db21fa5c1c2448069003a008401f84c300e20d9415f803d05350226023806f002e003c3008607109a0ff401380a7014a020c6b4829a80df005c36f8bc1008e01f41d7800f032618dc39a806f22de4f92037c0170dbe181c0078292802f011c0c4800f06f621340bc806f0c7e04b408f801303fa090c0b78727001a005c321867b12d2533c1b1406f808e003c013822b0326022403782430b2a0284073407d80fa035c023800f000a0c6203ec047001e01f4718807d008e1fc430380db001e33ac27f8cf08113011c007922080fb1804116860701b61b7c0238027001e0dec18c8193109a2f0426f8b672c5625dc7e283fd1ad20222023c093011a01f405c8047004e02ec05e80c181ce180460f40bd817a180411580eb162e03ba05ecdb7173e2c5c64740bb81ae180467940938126023403e80b9008e009c2da8609015202f405d8cf5027231aa05ecba102722db205dc08d004e011c03e80b90152024c06d85e7037a1f640648433035d02a65fd8c2117d62f345ad409380fa011c05c8027001e180c30381a7045a08ac0a18243044e0d6c2ca8ed51c790236049808d158d024e05c8aee811b01f4046814d008e01f4046800f0172050c0d38092814303ac12480ee8127089c1ad822d1daa08da046c08d00fa011c3008adb162616541248aae811b009c58a4089811249b41514089815210cc155407d8112011c046802700f902262498047011a009c0078607045600341218227011252a4a9396ff070608340e2833b0449) (ReplayFast.packedGroup 6 0x32d45fb8ccd0126032410e81bd16fa18fc3438f5d1f3241b202ac055003a19e4012807a80ab039c58d89eb00aa006400e833680ab000404f809d0ba65352021c043002e01ec02a805781b6005405180d301ce430402880f702050156185804381ce006401080a3004a1ab4069807b0cf219fcbc680cf27ba3de402a95fb257a5dc400080af00462b148718159046243ac02b8043021a016c4f5832d01e62c6c12590ca807b023407389eb284200f4174809700ae2dc41c28bc4804b041c06d80590049041e00a827f1f41040e06d90c10916122486290c70b0636d207dcf9300f503b60118784819f033c7d180ed2181033e10b80f31f4100c6018827f01b63eba018cfb101e64342016c031005a007c4a782850c4d02c613f80db1f4501f600680b0806b00d406791410032040c07d92bd0535017603e805c820b03cc840405d980e03cc47e403b80ba00ea05dc05d017502a602e80a8804f017401340ff80ba082207cc05d198103de02e87d481df01748904005a7560012075c05d12ed039e891800481cb01748b740e380ba573206cc05d2769035e02e890e81ab1bc400240d38dc60012068c6e10009032e02e8d20818f017457940c580ba2342061c05d19d502fe02e89648173017452640b580ba2fea059c05d19e902c602e8a22815f01741d640ad80ba2b0a055c05d1801029e02e8af6814b017457a40a38de60012050c05d16ad026e02e8b82812b0174555409380ba31c2048c05d1a49023e02e8d26811b01746764009801227fa034c0690b2101ee002860700f502265658b2d04422aca043c00f163501ee00285fb010e022403d8fa68113021c028841b019e2dda043d0c901e63e9c10b830b218501ee07691a92185019e0068a36808f03cc858402b804646a40c0400d8012003c6134009803a002460c80c5183900260028021003a0034004858d011d0026002805d0c02008400e800d25ca46442a78f45257a094c01591b704e207a43c980470202002404681692ade592416a80e307b2283c0328c2300ce02c456393030002345412d805a80cf27ac5634047800a017400e854f005646dc300977100421c4c006919100c602f407087d5091a0174032916f0d0e1c3431b8ea68057008400e858d001b00142a7802b0202002400684d90c025922015c0052322153c13881d70f2620b42a0802b09b22b14a4283e7022a05a430086790d0a04ec95e8c230462094c4f5845515a100ae002854104e25e3435686b109761bcc03d816909c2019c00283e70c0219e4342867f008e18941298c23055e00ac0438de308aa2fca043c05d19da104c561402f9b0600bc0438d86805f00140178089164e001402e8081005e02246538d8319d630dc30085fb1b1237e41b0819b179a18bc2588bb700d204ba044cc171b06022402e8ceb061e0e14a3580bf0fad010602093e6811302046434087803a0312040d191000901f606d8c0680f300143008b2080df00645964061809a0cd200bc0170009017e2ac85611b690176056800480b73d7c7d1809d0805015e7cf80f301da42f48d490ba80ab297c0024051800a17ec20e402b8d7a1b040a984131879008e0028607000a01bc2a7800f232217ec3008051015a008c02e802b00f10146002854f183a46440378005015a003c2fd860100a2015c02a8cbd167e423c1df8e4a80ab1be402a84b11b29015e0058e5116820efc65f4055991a272458840518df233b468b8af118de07dc68c404b800a420c07980db1efa005c844402b8ab65222010c5fb000900763038004803700143038005158a008400d84dd00a200ac2fd841a803700142fd800500c22b1402d826f00aa006c00e854f0aa601bc1fd84d705de012c379870b0e1e0afc16c80ad235206c4007867b2322058c6a1820b00c6015c011805d00be156c03cc0c519da5024644405f800a251c056805f19da32ac3bb945e80bf00140568fc70ac209ac1f6840f0316401202ec05d1ca2331470a8b450402392a02ec0c51b3d008e60e80230ab2156c6224023800a02b40114057800a251c0568057183a28845188a23146e28a42ae90a080af0014056894700ba015c53b405d99da280451c8a530402295202bca691f8e0e1451e404b800a1b8c378943c8057017c02e805705361a1413740198c020016002804b0032036406280c28033180c002401381220252002c019000a003c01580f7048500360048108800f08ec38c4005801e0014003400b9b3215846a640078016004c096824300fa003431886bd000e02d2009c06900c9002e0058171025a090c03e800d0c6205f435e800700560de406b87030f22039c00993c903c9004e059802b00f2063a005c07d001a004c0968243000e00aca61800b01cd01f6009812d000e0de413e8697139a0dc432d808100fa042c050407d939a196c79582451ef601f48c240818cb609f41bc82bb05020c1c0da809323960084039407d84fa47e418e837906e21a5c06580a32f06026c8334079824e03e2036c30f0dae194a031c1bb2f0500ee4bb92110226244c08b402584fe3e8a011cbfb184e50245f540198112001c1bd824303be01f400c8023001e020401282270c6a051435e86f9101e20ec2df8079028a154c0a78171249a48da012c023004a02bc0734023800e077c05c401983be001c0c98637000e077c0c98023001e))) (q (q (ReplayFast.packedGroup 6 0xba006c3852bc1002e0f9804e8013008c004801704e1002600e804300122134011801900ca08b4010802b001e020408089470076012c02f800b0042003c04080ef04aa039401b800d0cf200cc000802d01ea2c6a006c08100ba009c0184009801e077c010802b0046019400c808101da010c0f481d7020252148f680150d621ad425d92bd01b2094c386803914b602f4039882d0cf2189430a8035001a019c5188c2300fa002409a8a20806b08b400786c1006a0044019811701d627f42a08de28073020407c80e3206e0dd201acb1b00ba03c40748b1a80673dfc07990848023008400880011b6d00460008b15000202cc00880010082308200dcad3014a02dc55c40138042331a008c00100423242000c01d0032191400880811926173400880810002004c02286430c6e021401a8023038e2b6c00d822d00720a94a3e401b8046071c31b807501ea1a1414d80332ee2045c15086271f0e1ac400d40358022020456d80810e26190c01a86430b9a020400080130c6e021403a80f50d0a00f201ac22d2852016a019c27f0209004e2e6801d0c8a00440408012800300742e68645002202040008013992618dc01940018032004c000820f0102004432287130c8600fc57340138032000404080110c8a00d4009403f80b2045a01ac001041e02040088713022e190c02c40018002191400880810e26324c00c9429045a190c02d400181020044322801d000217340168f7721ea094c12a80c9040e00d406e82c3196100ce20e82e101bd00b67b685d31eed004e3478cc88023007400980110c8a308c32180190156035c1948713015a00b402d80a0805b3524064808c802700740088013003200b45688acb0c6a00cca4b88911072545c1f3804d1592317c00440338032054c1c2855d183a077c628800925d900b636996e300fe2f3411d87db187a1f3c42380c90065004e00886450c86004c194871318460064494805b16c9004e00886450c86004c2da83290e26308c465805b154d004e2ca823b0b6a0e1400883290c8a1b4c38986430026007406485d923ce212a009c91f1846016c5af40118da61bd4360830f002216540098385008d004e0088013033600b42da83290c8a1c4c32180a7012a031402d401380220c3c3228643095200fc0618023011a136c26c84b1024a0f9c009947b0b2a16d41948713212216f4075805b014d014612095a6808f01549ce940907661f6443384ed00ad00fe255808c805b011c008c6450c8600fc0088019019618dc144830f0652173400e822d01d6031c190823b0f8a481c131938d05de1a1c01682d304a603d2008c385007e0c3c360864b0c9a1b4c37a80510b9e08f4031939d00a6459c42e95a7288a087c03494ed07621f643c484ed036e0444167955b059a00443c08773095e12d40bb91bb026e20bc04c8e9a80d300fc369864d0c96014402985cf00c64e7437a830f0d82217408882f5281206dc27682cc80a70e140294063870a015201fc6450c8600fc11d805100320ca438980bf0196026c02dc637139a4dd41bc827d00b203dc35886b30d564d1412840599eca27349ba827d01f21acc0aa403f807e0064063403f80de0e1418786c10da61bd402a9159273a173ca0484ed10ce00fa02bc08d00a208ec58640558f9e014e3ed83b280a30e1403640478b2a0922000c16d0001011606a8000808705a4000403d87fa0a6a01bc1bf015d00a6a048595070a0ecc18786d70d821bd43ec87db10ce1f3c9ce84ed140d009605c808b144d007e5138a05043a29ba00bc0010046111c5bf40158046136c25e8063020100160268dbc800701c40024001803a000c000804280071a1400a4001803e000c00a868500425e3402c80250002032400c8017045a033c1fe92bd01da094c2098b14800300040468003002a1a1405186ad00425e3402c8019002e08b40678f93007a2b745598acb016e2cb2012c003002a1a1405186ad00425e3402c8047004a006400b822d007a02248364025802a0084bc690cb01461ab402c800109ce1584818858f278e00a200fc58d002b008400c807b003a009402880a30d5a000c01b8015008a016400080e7022e03ac1c2801f08220ff485d80f701b610748604045803a01ec012804500a3010cae38056808b01ec00e8003004a00dc00a80590002006408b80eb008a0144b7183bf01522d9201bd275286a469c9aa8053006a00da00ac0db002a41b48d4906a80a3155c2b08068803f008c41684db09b2155c09283e728122b045548ae504ba2b8a001c01d0042014400b807b000603f4ae380db002a007a001c01900aa039c001804280ab49d402980350461000e00b863f0d0e000c246933d10a20adc63a927680a30084012807b2f1a033c00c86850c7e19e4021918b093e05cc0324047a67a033c05880fa8003007400080470d0a01ea023c0210002005406d802501fa571c00fc0831f524302000c00101a2028a000c019003a039c0008c61011e2c6c72d80a300861abc0698cd11d72398c00f82f301fe2f8a00fc01d01461aac07380011cb62c6c63080d319a23ae47318ea100a24f9c3e29207043a011c133400181ce2c6c000805501c2033400c801d00a2028c0698253257a007c04180ce80ab015412a805981a6028a02ac0e716360006000823b00aa01d40738b1b0032007400b80a301a6) (ReplayFast.packedGroup 4 0x400b8a0b148e0104550400980124d7a014c009194100960048dec803f00245914007801237e2002c009005e008c00b8081000e003c009893f003e1efc00290f9002257fa009c0010025007e000801704c212ac0108d98800f02045228007003e0092013c009000200bc00b8b1b14162b94098800c8047000401080b28003000401380ba800300640004007801e2a7a000c081002e008c01380290002001c6474029804e003c6de40238056009c00b8029010e0064011808115c5008e00c88e9018e000414495ff21be22443e0893f288a2824024812b000607b42568022805702040158087004e005c00c800f17ba024458b8ccc8057009c0158019162500ae00c802b004e0204647402b8002009c00b830f04765ca405d4007861e0e140034029801201e4013c009005e020400b802b0262009c51e800f004e325c00480010dea00ac00b8029043a009c016837f191a01acb7f940b1926000c0e18c88805b058431784cb00ed00ae00b802900560074030402b843a088a014c02701022b6a013c01d0b2a005c02681af0392009c000802b011a2acc01184ad001a000c098802880570cac422876a804f01342ca800f1636087402840238002316c62a4017958e03040078c27010216d400880b500422facaff8893108e1dac61040158012)) (q (ReplayFast.packedGroup 2 0x20400b8023000200440018b4700260c3caa090df04b25ca2001c0810022001400b8023009a000c02080011921000e37a8081002e000457288ed061e003436b95412bfe437cb94801b026604ac16388910006002c29f84ad0b3217b2002c01700460004002800f010200540108009005604c403080268057) (ReplayFast.packedGroup 1 0x1d0032008400b80230002000c012800f000e020400f80410051000e00780011b86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42060 : (runProg 6 (evenMask 217) (s42060,get4 s42060 0) p42060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h80 h84 h90 h93 h102 h107 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,Z7035,(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z4908 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u102 102),(R Z5346 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z5789 u107 107),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u76 Z182 76),Z3874,Z7547,(R u76 Z182 76)⟩,⟨Z1062,(R Z5022 u107 107),Z1062,Z1062⟩,⟨(R u71 Z2013 71),Z5450,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6010,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4211 u38 38) u102 102),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u120 Z1212 120),(R Z5131 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u44 Z2254 44),Z5611,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u62 Z3191 62),Z6498,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u93 Z637 93),Z4508,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u126 Z1546 126),(R Z5238 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u44 Z2455 44),Z5707,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3445,(R Z6808 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3737,Z7204,(R u65 Z23 65)⟩,⟨Z882,(R Z4937 u90 90),Z882,Z882⟩,⟨Z1818,(R (R (R Z5368 u38 38) u90 90) u102 102),Z1818,Z1818⟩,⟨Z2761,(R Z5810 u107 107),Z2761,Z2761⟩⟩,⟨⟨(R Z272 u38 38),(R Z4051 u84 84),Z7602,(R Z272 u38 38)⟩,⟨Z1104,Z5050,Z1104,Z1104⟩,⟨(R u120 Z2073 120),Z5468,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2948 57),Z6106,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4283 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5151 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2321,Z5639,Z2321,Z2321⟩,⟨Z3256,Z6590,Z3256,Z3256⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4545 u38 38) u102 102),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u93 Z1591 93),(R (R Z5263 u38 38) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2535 121),(R (R Z5725 u38 38) u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,(R Z6840 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,Z7329,(R u1 Z39 1)⟩,⟨Z938,(R Z4957 u107 107),Z938,Z938⟩,⟨(R u116 Z1854 116),(R (R Z5386 u90 90) u107 107),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2816 126),Z5834,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4119,(R Z7741 u28 28),(R u7 Z315 7)⟩,⟨Z1128,(R (R Z5073 u84 84) u90 90),Z1128,Z1128⟩,⟨(R u121 Z2128 121),Z5490,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6210,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4335 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1378,(R Z5173 u84 84),Z1378,Z1378⟩,⟨(R u62 Z2358 62),Z5665,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3328,Z6723,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4594 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1644 80),(R Z5281 u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2586 u52 52),(R (R Z5745 u38 38) u102 102),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3564,Z6877,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,Z7515,(R u65 Z71 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4996,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1922 u102 102),(R Z5411 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2857 120),Z5864,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4159 u84 84),Z7818,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5095 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u108 108),Z5591,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 Z3046 121),Z6382,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4443,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u93 Z1479 93),(R Z5200 u90 90),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2413,Z5685,Z2413,Z2413⟩,⟨Z3386,Z6756,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z798 80),Z4647,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1703 65),Z5305,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),Z5766,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3619,Z6920,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7084,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4915 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5355 u90 90),Z1765,Z1765⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z5794 u107 107),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,Z7558,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5027 u107 107),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2934 57),Z6034,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1228 120),(R Z5136 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z5621 u107 107),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u126 Z3206 126),Z6514,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z652,(R (R (R Z4518 u38 38) u102 102) u107 107),Z652,Z652⟩,⟨Z1563,(R Z5249 u107 107),Z1563,Z1563⟩,⟨Z2482,(R (R Z5711 u38 38) u102 102),Z2482,Z2482⟩,⟨Z3452,Z6815,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,(R Z7217 u28 28),(R u65 Z27 65)⟩,⟨Z909,(R (R Z4943 u90 90) u107 107),Z909,Z909⟩,⟨(R u44 Z1823 44),(R (R Z5373 u90 90) u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2769 u125 125),Z5817,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z294,Z4074,Z7620,Z294⟩,⟨Z1110,(R Z5058 u84 84),Z1110,Z1110⟩,⟨Z2083,(R Z5473 u107 107),Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6122,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z447,(R Z4292 u90 90),Z447,Z447⟩,⟨Z1341,(R (R Z5157 u84 84) u107 107),Z1341,Z1341⟩,⟨Z2330,Z5648,Z2330,Z2330⟩,⟨(R (R Z3260 u125 125) u128 128),Z6626,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z696,(R (R Z4552 u38 38) u102 102),Z696,Z696⟩,⟨Z1597,(R Z5268 u107 107),Z1597,Z1597⟩,⟨(R u121 Z2544 121),(R (R Z5730 u38 38) u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,(R Z6845 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,Z7396,(R u1 Z43 1)⟩,⟨Z954,Z4962,Z954,Z954⟩,⟨(R u116 Z1863 116),(R Z5391 u90 90),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2839,Z5841,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4127 u84 84) u90 90),(R Z7749 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2147 44),Z5495,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3018,(R Z6254 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z493,Z4343,Z493,Z493⟩,⟨Z1389,(R Z5179 u84 84),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z5671,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,Z6734,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),(R Z4602 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5287,Z1659,Z1659⟩,⟨(R u116 Z2602 116),(R (R Z5752 u38 38) u102 102),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3570,Z6888,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R Z7522 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R (R Z5003 u38 38) u102 102) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5431,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2864,Z5899,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z337 7),(R Z4165 u84 84),Z7831,(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5100 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2197 44),Z5596,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u121 Z3059 121),(R Z6409 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4472 u38 38) u102 102),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u93 Z1487 93),(R Z5207 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2431,Z5689,Z2431,Z2431⟩,⟨Z3413,Z6772,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4666,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1726,Z5312,Z1726,Z1726⟩,⟨(R u116 Z2649 116),Z5772,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3635,Z6931,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,Z7096,(R u1 Z15 1)⟩,⟨Z866,(R (R Z4926 u38 38) u102 102),Z866,Z866⟩,⟨Z1788,(R Z5359 u90 90),Z1788,Z1788⟩,⟨Z2740,(R Z5798 u107 107),Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,Z7581,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5036,Z1088,Z1088⟩,⟨Z2030,(R (R Z5459 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z6058,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4266 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2296,Z5627,Z2296,Z2296⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z6542 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4526 u38 38) u102 102),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u93 Z1580 93),Z5253,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z5716 u38 38) u102 102),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3458,Z6822,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7250 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4947 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z5377 u90 90),Z1831,Z1831⟩,⟨(R u62 Z2777 62),Z5822,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4086 u107 107),(R Z7690 u28 28),(R Z298 u102 102)⟩,⟨Z1118,(R Z5063 u84 84),Z1118,Z1118⟩,⟨(R u57 Z2095 57),(R Z5477 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z6142,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R Z4311 u90 90),Z459,Z459⟩,⟨(R Z1364 u28 28),(R (R Z5161 u84 84) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,(R (R Z5656 u38 38) u102 102),Z2339,Z2339⟩,⟨Z3319,Z6650,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4559,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5272,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R (R Z5734 u38 38) u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3528,Z6851,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,Z7494,(R u65 Z63 65)⟩,⟨(R Z966 u84 84),Z4984,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5397 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2849 u56 56),Z5846,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4140 u84 84),Z7777,(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,Z5502,Z2161,Z2161⟩,⟨(R u57 Z3022 57),Z6358,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4367,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1393,(R Z5189 u84 84),Z1393,Z1393⟩,⟨(R u126 Z2390 126),(R Z5675 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3359,Z6741,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z787 80),(R Z4618 u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u1 Z1672 1),Z5292,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,(R Z5756 u107 107),Z2630,Z2630⟩,⟨Z3609,Z6892,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R Z7526 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5007 u38 38) u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1992 7),Z5442,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2869,Z5966,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z344 7),(R Z4176 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1183,(R Z5120 u84 84),Z1183,Z1183⟩,⟨Z2207,(R (R Z5601 u38 38) u102 102),Z2207,Z2207⟩,⟨(R u116 Z3106 116),Z6418,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5213 u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2443,Z5694,Z2443,Z2443⟩,⟨Z3422,Z6795,Z3422,Z3422⟩⟩,⟨⟨Z811,Z4690,Z811,Z811⟩,⟨Z1740,(R Z5320 u90 90),Z1740,Z1740⟩,⟨Z2658,Z5777,Z2658,Z2658⟩,⟨Z3642,Z6968,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R Z7134 u28 28),(R u65 Z19 65)⟩,⟨Z875,Z4932,Z875,Z875⟩,⟨Z1814,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),Z1814,Z1814⟩,⟨Z2745,(R Z5803 u107 107),Z2745,Z2745⟩⟩,⟨⟨Z261,Z3886,(R Z7591 u28 28),Z261⟩,⟨(R Z1100 u30 30),Z5042,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5464 u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2944 57),Z6078,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4275 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,Z5633,Z2316,Z2316⟩,⟨(R Z3233 u64 64),(R Z6566 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4532 u38 38) u102 102),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1586,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1586,Z1586⟩,⟨(R u57 Z2515 57),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,Z6833,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z7265,Z35⟩,⟨Z924,Z4953,Z924,Z924⟩,⟨(R u116 Z1847 116),(R (R Z5382 u90 90) u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2803 126),Z5827,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4098,Z7713,(R u7 Z308 7)⟩,⟨Z1124,(R Z5068 u84 84),Z1124,Z1124⟩,⟨(R u121 Z2115 121),Z5482,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2965,Z6190,Z2965,Z2965⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4326 u38 38) u102 102),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1372,(R Z5166 u84 84),Z1372,Z1372⟩,⟨(R Z2346 u125 125),(R (R Z5661 u38 38) u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3324,Z6713,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z725 7),Z4575,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,(R Z5277 u107 107),Z1637,Z1637⟩,⟨(R Z2581 u52 52),(R (R Z5739 u38 38) u102 102),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3546,Z6864,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,Z7505,(R u65 Z67 65)⟩,⟨Z971,(R (R Z4991 u38 38) u102 102),Z971,Z971⟩,⟨Z1914,(R Z5403 u90 90),Z1914,Z1914⟩,⟨(R u120 Z2853 120),Z5855,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4147 u38 38) u84 84) u102 102),Z7798,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5090 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u108 108),(R (R Z5587 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3032 57),Z6370,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4431,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1439 76),(R Z5196 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2402,Z5680,Z2402,Z2402⟩,⟨Z3380,Z6750,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z794 80),Z4628,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1695 65),Z5297,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),Z5761,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3615,Z6896,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3864,Z7536,(R Z163 u12 12)⟩,⟨(R u93 Z1054 93),(R Z5012 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1997 7),Z5446,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z5990 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4191 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u44 Z2247 44),(R (R Z5606 u38 38) u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6450,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u93 Z628 93),Z4496,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5217,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2451,Z5700,Z2451,Z2451⟩,⟨Z3428,Z6800,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),Z4719,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R Z5340 u90 90),Z1753,Z1753⟩,⟨(R u116 Z2694 116),Z5782,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3649,(R Z6995 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z7046,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4909 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R (R (R Z5352 u38 38) u90 90) u102 102),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z5790 u107 107),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R Z190 u84 84),Z3875,Z7549,(R Z190 u84 84)⟩,⟨(R u93 Z1064 93),(R Z5023 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2016 71),Z5452,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2920 120),Z6018,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4212 u38 38) u102 102),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u120 Z1217 120),(R Z5132 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u44 Z2256 44),Z5613,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6502,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4510,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1553,Z5241,Z1553,Z1553⟩,⟨(R u44 Z2459 44),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3447,Z6810,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3738,Z7206,(R u65 Z24 65)⟩,⟨Z884,(R Z4939 u90 90),Z884,Z884⟩,⟨Z1819,(R (R (R Z5369 u38 38) u90 90) u102 102),Z1819,Z1819⟩,⟨Z2764,(R Z5812 u107 107),Z2764,Z2764⟩⟩,⟨⟨Z285,(R Z4059 u90 90),Z7605,Z285⟩,⟨Z1105,Z5052,Z1105,Z1105⟩,⟨(R u120 Z2075 120),Z5469,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2949 121),Z6114,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R Z4284 u90 90),Z436,Z436⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5152 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2323,Z5641,Z2323,Z2323⟩,⟨Z3257,Z6602,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4546 u38 38) u102 102),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u93 Z1592 93),(R (R Z5264 u38 38) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2538 121),(R (R Z5726 u38 38) u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3515,(R Z6841 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R Z7356 u28 28),(R u1 Z40 1)⟩,⟨Z940,Z4959,Z940,Z940⟩,⟨(R u116 Z1856 116),(R (R Z5388 u90 90) u107 107),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2825,Z5837,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z4123 u84 84),(R Z7743 u28 28),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5075 u84 84) u90 90),Z1129,Z1129⟩,⟨(R Z2131 u107 107),Z5492,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6214,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4339,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1384,(R Z5176 u84 84),Z1384,Z1384⟩,⟨(R u62 Z2360 62),Z5666,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3333,Z6724,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z742 71),(R Z4595 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1646 80),(R Z5283 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2589 116),(R (R Z5746 u38 38) u102 102),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3566,Z6884,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z87,Z3830,Z7516,Z87⟩,⟨(R (R Z994 u28 28) u52 52),Z4998,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1923,(R Z5413 u90 90),Z1923,Z1923⟩,⟨(R u120 Z2859 120),Z5865,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4160 u84 84),Z7820,(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z5096 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2191 44),Z5592,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u121 Z3048 121),Z6390,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4447,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u93 Z1481 93),(R Z5201 u90 90),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2423,Z5686,Z2423,Z2423⟩,⟨Z3388,Z6757,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z799 80),Z4651,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1704 65),Z5306,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2646 116),Z5767,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3620,(R Z6922 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7085 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4916 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1768,(R Z5356 u90 90),Z1768,Z1768⟩,⟨Z2719,(R Z5795 u107 107),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R Z7568 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5028 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R (R Z5456 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2935 57),Z6038,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4239,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R (R (R Z5138 u38 38) u84 84) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5623 u107 107),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u126 Z3207 126),Z6522,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,(R (R (R Z4519 u38 38) u102 102) u107 107),Z657,Z657⟩,⟨(R Z1574 u29 29),Z5250,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u80 Z2484 80),(R (R Z5712 u38 38) u102 102),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3454,Z6818,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,Z7220,(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4944 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R Z5374 u90 90),Z1825,Z1825⟩,⟨(R Z2770 u125 125),Z5818,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4079 u38 38) u102 102),(R Z7633 u28 28),(R Z295 u102 102)⟩,⟨Z1113,(R Z5060 u84 84),Z1113,Z1113⟩,⟨(R u57 Z2086 57),(R Z5474 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z6130 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z450,(R Z4306 u90 90),Z450,Z450⟩,⟨Z1353,(R (R Z5158 u84 84) u107 107),Z1353,Z1353⟩,⟨Z2332,(R (R Z5653 u38 38) u102 102),Z2332,Z2332⟩,⟨(R (R Z3261 u125 125) u128 128),Z6630,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z703,(R Z4554 u107 107),Z703,Z703⟩,⟨Z1598,Z5269,Z1598,Z1598⟩,⟨(R u121 Z2547 121),(R (R Z5731 u38 38) u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,(R Z6847 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,Z7490,(R u1 Z44 1)⟩,⟨Z956,Z4964,Z956,Z956⟩,⟨(R Z1866 u108 108),(R Z5392 u90 90),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2842,Z5842,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4128 u84 84) u90 90),(R Z7751 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2149 44),Z5497,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u57 Z3019 57),Z6274,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4347,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,(R Z5181 u84 84),Z1390,Z1390⟩,⟨(R u126 Z2380 126),(R Z5672 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3353,Z6735,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),(R Z4607 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5288,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z5753 u107 107),Z2611,Z2611⟩,⟨Z3572,Z6889,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3839,(R Z7523 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,(R (R Z5004 u38 38) u102 102),Z1030,Z1030⟩,⟨(R u7 Z1986 7),(R (R Z5432 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2865,Z5954,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z338 7),(R Z4167 u84 84),Z7834,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z5101 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2198 44),(R (R Z5598 u38 38) u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3069 u107 107),(R Z6410 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u76 Z586 76),Z4474,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1490 93),Z5210,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z5691,Z2435,Z2435⟩,⟨Z3415,Z6774,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4670,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1734 u38 38),(R (R (R Z5316 u38 38) u90 90) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2651,Z5773,Z2651,Z2651⟩,⟨Z3637,Z6946,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R Z7097 u28 28),(R u1 Z16 1)⟩,⟨Z868,Z4929,Z868,Z868⟩,⟨Z1790,(R Z5361 u90 90),Z1790,Z1790⟩,⟨Z2741,(R Z5800 u107 107),Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R Z7588 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1092,Z5037,Z1092,Z1092⟩,⟨(R (R Z2051 u38 38) u56 56),(R (R Z5460 u38 38) u102 102),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u57 Z2941 57),(R Z6062 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4268 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2304,Z5628,Z2304,Z2304⟩,⟨Z3211,(R Z6546 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4527 u38 38) u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u93 Z1581 93),Z5254,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2507,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2507,Z2507⟩,⟨Z3495,(R Z6829 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z7254 u28 28),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R Z4948 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u44 Z1833 44),(R Z5378 u90 90),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 Z2781 62),Z5823,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4087 u107 107),(R Z7691 u28 28),(R u7 Z302 7)⟩,⟨Z1119,(R (R Z5064 u84 84) u107 107),Z1119,Z1119⟩,⟨(R u57 Z2097 57),(R Z5479 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2962 121),Z6150,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z460,Z4319,Z460,Z460⟩,⟨(R Z1365 u28 28),(R (R Z5163 u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2342 u125 125),(R (R Z5657 u38 38) u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3321,Z6654,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4562,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5273,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2556,(R (R Z5736 u38 38) u102 102),Z2556,Z2556⟩,⟨Z3531,Z6856,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,Z7501,(R u65 Z64 65)⟩,⟨(R Z967 u84 84),Z4985,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R Z5398 u90 90),Z1897,Z1897⟩,⟨(R Z2850 u56 56),Z5848,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4142 u84 84),Z7779,(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2167,Z5504,Z2167,Z2167⟩,⟨(R u57 Z3029 57),(R Z6362 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z519,Z4424,Z519,Z519⟩,⟨(R u76 Z1426 76),(R Z5192 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2393 126),(R Z5676 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,Z6743,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z788 80),(R Z4619 u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1689 65),Z5293,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z5757 u107 107),Z2632,Z2632⟩,⟨Z3611,Z6893,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R Z7528 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1050,(R (R Z5008 u38 38) u102 102),Z1050,Z1050⟩,⟨(R u7 Z1993 7),(R (R Z5443 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2877,Z5974,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z361 71),(R Z4184 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1193,(R Z5121 u84 84),Z1193,Z1193⟩,⟨(R u44 Z2243 44),(R (R Z5602 u38 38) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6422,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z620 u29 29),Z4490,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5214,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2448 u107 107),Z5696,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3424,(R Z6796 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),Z4691,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R Z5321 u90 90),Z1741,Z1741⟩,⟨Z2659,Z5778,Z2659,Z2659⟩,⟨Z3644,(R Z6972 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,Z7153,(R u65 Z20 65)⟩,⟨Z877,Z4933,Z877,Z877⟩,⟨(R Z1815 u107 107),(R (R (R Z5365 u38 38) u90 90) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2755,(R Z5805 u107 107),Z2755,Z2755⟩⟩,⟨⟨Z268,(R Z3903 u84 84),(R Z7592 u28 28),Z268⟩,⟨(R Z1101 u30 30),Z5043,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2055 u56 56),Z5465,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2945 57),Z6082,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4278 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5147 u38 38) u84 84) u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2318,Z5634,Z2318,Z2318⟩,⟨(R Z3234 u64 64),Z6570,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4535 u38 38) u102 102),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1588,(R (R Z5260 u38 38) u102 102),Z1588,Z1588⟩,⟨(R u57 Z2518 57),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z6834,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,Z7269,(R u1 Z36 1)⟩,⟨Z926,Z4954,Z926,Z926⟩,⟨Z1848,(R (R Z5383 u90 90) u107 107),Z1848,Z1848⟩,⟨(R u126 Z2807 126),Z5830,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4099,(R Z7733 u28 28),(R u7 Z309 7)⟩,⟨Z1125,(R Z5069 u84 84),Z1125,Z1125⟩,⟨(R u121 Z2117 121),Z5486,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6194 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4327 u38 38) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1374,(R Z5167 u84 84),Z1374,Z1374⟩,⟨Z2348,(R (R Z5662 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3325,Z6717,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4582,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1638 80),(R Z5278 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2582 u52 52),(R (R Z5741 u38 38) u102 102),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3547,Z6866,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R Z7512 u28 28),(R u65 Z68 65)⟩,⟨Z973,Z4992,Z973,Z973⟩,⟨(R Z1919 u102 102),(R Z5406 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2854 120),Z5856,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4150 u84 84),Z7800,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u108 108),Z5588,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3033 57),Z6371,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4434 u107 107),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5197 u38 38) u90 90) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2404,Z5681,Z2404,Z2404⟩,⟨Z3382,Z6751,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4635,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u65 Z1698 65),Z5301,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2638 u52 52),Z5762,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3616,Z6898,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,Z3866,Z7539,Z164⟩,⟨Z1056,Z5014,Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z5447,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z5998,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4195,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1206 u56 56),(R Z5128 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 Z2248 44),(R (R Z5607 u38 38) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u62 Z3181 62),Z6462,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u93 Z631 93),Z4498,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5220,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2452 u107 107),Z5701,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3430,Z6801,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),Z4730,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R (R (R Z5341 u38 38) u90 90) u102 102),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2697 116) 120),Z5784,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3651,Z7009,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7050,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u102 102),(R Z5353 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2706 116),(R Z5791 u107 107),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z194,Z3876,Z7551,Z194⟩,⟨(R u93 Z1067 93),(R Z5024 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2018 71),Z5453,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6026,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4219 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1223 120),(R Z5133 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u44 Z2259 44),(R Z5618 u107 107),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3204 126),Z6506,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4515 u38 38) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1560,(R (R Z5247 u38 38) u102 102),Z1560,Z1560⟩,⟨(R u44 Z2465 44),(R (R Z5709 u38 38) u102 102),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3449,Z6811,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,Z7209,(R u65 Z25 65)⟩,⟨Z887,(R Z4940 u90 90),Z887,Z887⟩,⟨(R u44 Z1820 44),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2766 u125 125),(R Z5813 u107 107),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z287,Z4063,Z7613,Z287⟩,⟨Z1107,Z5053,Z1107,Z1107⟩,⟨(R u120 Z2076 120),Z5471,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2951 121),Z6115,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R Z4290 u90 90),Z440,Z440⟩,⟨(R Z1312 u28 28),(R Z5155 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2325,Z5642,Z2325,Z2325⟩,⟨(R (R Z3258 u125 125) u128 128),Z6606,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4547 u38 38) u102 102),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u93 Z1594 93),(R (R Z5266 u38 38) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2541 121),(R (R Z5727 u38 38) u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,(R Z6842 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,Z7370,(R u1 Z41 1)⟩,⟨Z942,Z4960,Z942,Z942⟩,⟨Z1857,(R (R Z5389 u90 90) u107 107),Z1857,Z1857⟩,⟨Z2836,Z5838,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R Z4124 u84 84),(R Z7745 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z5493,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6222,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,Z4340,Z484,Z484⟩,⟨Z1385,(R Z5177 u84 84),Z1385,Z1385⟩,⟨(R u62 Z2364 62),Z5668,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3341,Z6726,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),(R Z4599 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1649 80),(R Z5284 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2590 116),(R (R Z5748 u38 38) u102 102),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3568,Z6885,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,Z7517,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),Z5000,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1977,(R Z5414 u90 90),Z1977,Z1977⟩,⟨(R u120 Z2860 120),Z5871,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z334,(R Z4162 u84 84),Z7824,Z334⟩,⟨(R u71 Z1171 71),(R Z5097 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2194 44),Z5593,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z3055 121),Z6398,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4448,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1484 93),(R Z5202 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2429,Z5687,Z2429,Z2429⟩,⟨Z3390,Z6759,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z800 80),Z4654,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1706,Z5308,Z1706,Z1706⟩,⟨(R u116 Z2647 116),Z5768,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3632,Z6925,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7087,(R u1 Z13 1)⟩,⟨Z859,(R Z4919 u84 84),Z859,Z859⟩,⟨Z1773,(R Z5357 u90 90),Z1773,Z1773⟩,⟨Z2722,(R Z5796 u107 107),Z2722,Z2722⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R Z7578 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5030,Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R (R Z5457 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2938 57),Z6046,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4248,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1235,Z1235⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5625,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u126 Z3208 126),(R Z6534 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4523 u38 38) u102 102),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1577 u29 29),Z5251,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u80 Z2489 80),(R (R Z5713 u38 38) u102 102),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3455,(R Z6819 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7222,(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4945 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u44 Z1827 44),(R Z5375 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2771 u125 125),Z5819,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4080 u38 38) u102 102),Z7660,(R Z296 u102 102)⟩,⟨Z1114,(R Z5061 u84 84),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z5475 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z6134,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z457,(R Z4308 u90 90),Z457,Z457⟩,⟨Z1358,(R (R Z5159 u84 84) u107 107),Z1358,Z1358⟩,⟨Z2334,(R (R (R Z5654 u38 38) u102 102) u107 107),Z2334,Z2334⟩,⟨Z3317,Z6634,Z3317,Z3317⟩⟩,⟨⟨Z705,(R Z4555 u107 107),Z705,Z705⟩,⟨Z1604,Z5270,Z1604,Z1604⟩,⟨(R u121 Z2548 121),(R (R Z5732 u38 38) u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,Z6848,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R Z7491 u28 28),(R u1 Z45 1)⟩,⟨Z958,(R (R Z4980 u38 38) u102 102),Z958,Z958⟩,⟨Z1871,(R Z5395 u90 90),Z1871,Z1871⟩,⟨Z2843,Z5843,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),(R Z4131 u84 84),(R Z7753 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2151 44),Z5498,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 Z3020 57),Z6350,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4352,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,(R Z5182 u84 84),Z1391,Z1391⟩,⟨(R u126 Z2384 126),(R Z5673 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,Z6737,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),(R Z4614 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z5290,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z5754 u107 107),Z2613,Z2613⟩,⟨Z3574,Z6890,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R Z7524 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z5005 u38 38) u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1987 7),Z5435,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2866,Z5958,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z340 7),(R Z4169 u84 84),Z7847,(R u7 Z340 7)⟩,⟨Z1177,(R Z5115 u84 84),Z1177,Z1177⟩,⟨Z2202,(R (R (R Z5599 u38 38) u102 102) u107 107),Z2202,Z2202⟩,⟨Z3071,(R Z6411 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4478 u107 107),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5211 u38 38) u102 102),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2437,Z5692,Z2437,Z2437⟩,⟨Z3417,Z6793,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z804 80),Z4671,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1735 u38 38),(R (R Z5318 u90 90) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2655,Z5774,Z2655,Z2655⟩,⟨Z3639,(R Z6949 u28 28),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,Z7100,(R u1 Z17 1)⟩,⟨Z869,Z4930,Z869,Z869⟩,⟨Z1791,(R Z5362 u90 90),Z1791,Z1791⟩,⟨Z2743,(R Z5801 u107 107),Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,(R Z7589 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),Z5040,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2052 u38 38),(R (R Z5462 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2942 57),Z6070,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4270 u38 38) u90 90) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2310,Z5630,Z2310,Z2310⟩,⟨Z3231,(R Z6550 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4528 u38 38) u102 102),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u93 Z1582 93),Z5257,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2509 57),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z6831,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7258,(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4950 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u44 Z1836 44),(R Z5380 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 Z2790 62),Z5824,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4091,(R Z7696 u28 28),(R u7 Z304 7)⟩,⟨Z1121,(R Z5065 u84 84),Z1121,Z1121⟩,⟨(R u57 Z2100 57),(R Z5480 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2963 121),Z6178,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4322,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1368,(R (R Z5164 u84 84) u107 107),Z1368,Z1368⟩,⟨(R Z2344 u125 125),(R (R Z5658 u38 38) u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3322,Z6678,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),Z4566,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5275,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2560,(R (R Z5737 u38 38) u102 102),Z2560,Z2560⟩,⟨Z3534,Z6858,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,(R Z7502 u28 28),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),Z4986,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1908,(R Z5399 u90 90),Z1908,Z1908⟩,⟨Z2851,Z5849,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z326 71),(R Z4144 u84 84),Z7781,(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z5505,Z2171,Z2171⟩,⟨(R u57 Z3030 57),(R Z6363 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4426 u38 38) u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1427,(R Z5193 u90 90),Z1427,Z1427⟩,⟨(R Z2396 u102 102),(R Z5678 u107 107),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3373,Z6745,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4623,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u65 Z1692 65),Z5294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),(R Z5759 u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3613,Z6894,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7530 u28 28),Z141⟩,⟨(R u93 Z1051 93),(R (R Z5010 u38 38) u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1995 7),Z5444,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z5978,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4186 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1196,(R Z5122 u84 84),Z1196,Z1196⟩,⟨(R u44 Z2244 44),(R (R Z5603 u38 38) u102 102),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6426,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z621,Z4492,Z621,Z621⟩,⟨(R (R u93 Z1499 93) u125 125),Z5215,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2449 u107 107),Z5697,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3425,Z6798,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z817 1),Z4706,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z5325 u90 90),Z1746,Z1746⟩,⟨Z2665,Z5779,Z2665,Z2665⟩,⟨Z3645,Z6976,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7155,(R u65 Z21 65)⟩,⟨Z879,Z4935,Z879,Z879⟩,⟨(R Z1816 u107 107),(R (R (R Z5366 u38 38) u90 90) u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2757,(R Z5806 u107 107),Z2757,Z2757⟩⟩,⟨⟨(R Z269 u38 38),Z3927,(R Z7594 u28 28),(R Z269 u38 38)⟩,⟨(R Z1102 u30 30),Z5045,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2062 120),Z5466,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2946 57),Z6090,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4279 u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5148 u84 84) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2319,Z5636,Z2319,Z2319⟩,⟨Z3254,Z6574,Z3254,Z3254⟩⟩,⟨⟨Z686,(R (R Z4539 u38 38) u102 102),Z686,Z686⟩,⟨Z1589,(R (R Z5261 u38 38) u102 102),Z1589,Z1589⟩,⟨(R u57 Z2521 57),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,Z6836,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,Z7275,(R u1 Z37 1)⟩,⟨Z932,(R (R Z4955 u38 38) u102 102),Z932,Z932⟩,⟨(R u116 Z1850 116),(R (R Z5384 u90 90) u107 107),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z5831,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4100,(R Z7734 u28 28),(R u7 Z310 7)⟩,⟨Z1126,(R Z5071 u84 84),Z1126,Z1126⟩,⟨(R u121 Z2119 121),Z5488,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6202,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4331,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1375,(R Z5170 u84 84),Z1375,Z1375⟩,⟨(R u62 Z2351 62),(R Z5663 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,Z6719,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4587,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1640 80),(R Z5279 u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2584 u52 52),(R (R Z5742 u38 38) u102 102),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3550,Z6868,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z7513,(R u65 Z69 65)⟩,⟨Z976,(R Z4993 u107 107),Z976,Z976⟩,⟨(R Z1920 u102 102),(R Z5407 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2855 120),Z5858,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4151 u84 84),Z7809,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5093 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u108 108),(R Z5589 u107 107),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3034 57),Z6374,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4435 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1475 93),(R Z5198 u90 90),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2407,Z5682,Z2407,Z2407⟩,⟨Z3384,Z6753,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4636,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u65 Z1700 65),Z5302,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2642 116),Z5763,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3617,Z6900,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3868,Z7541,(R Z165 u12 12)⟩,⟨(R u93 Z1058 93),Z5019,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2010 71),Z5448,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2914 120),Z6002,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4206,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u56 56),(R (R Z5129 u84 84) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u44 Z2250 44),(R Z5608 u107 107),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u62 Z3182 62),Z6474,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z632,Z4500,Z632,Z632⟩,⟨(R u126 Z1541 126),Z5221,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2453 u107 107),Z5703,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3441,Z6803,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),(R Z4904 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1759 u102 102),(R (R Z5343 u90 90) u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z5785,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3661,Z7017,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7082,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z4912 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u102 102),(R (R Z5354 u90 90) u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z5792 u107 107),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,Z7554,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,(R Z5025 u107 107),Z1072,Z1072⟩,⟨(R u71 Z2019 71),(R (R Z5454 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6030,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z387,Z4227,Z387,Z387⟩,⟨(R u120 Z1224 120),(R Z5134 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5619 u107 107),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u126 Z3205 126),Z6510,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z647,(R (R Z4516 u38 38) u102 102),Z647,Z647⟩,⟨Z1562,Z5248,Z1562,Z1562⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z5710 u38 38) u102 102),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3451,Z6813,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,Z7216,(R u65 Z26 65)⟩,⟨Z897,(R (R (R Z4941 u38 38) u90 90) u102 102),Z897,Z897⟩,⟨Z1822,(R (R (R Z5372 u38 38) u90 90) u102 102),Z1822,Z1822⟩,⟨(R Z2767 u125 125),(R Z5816 u107 107),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z290,Z4071,Z7615,Z290⟩,⟨Z1108,(R (R Z5057 u84 84) u90 90),Z1108,Z1108⟩,⟨(R Z2078 u102 102),Z5472,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2952 121),Z6118,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z446,(R Z4291 u90 90),Z446,Z446⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5156 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2326,Z5646,Z2326,Z2326⟩,⟨(R (R Z3259 u125 125) u128 128),Z6610,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z695,(R (R Z4548 u38 38) u102 102),Z695,Z695⟩,⟨(R u93 Z1595 93),(R (R Z5267 u38 38) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2542 121),(R (R Z5728 u38 38) u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R Z6843 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,Z7380,(R u1 Z42 1)⟩,⟨Z943,Z4961,Z943,Z943⟩,⟨(R u116 Z1860 116),(R Z5390 u90 90),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2838,Z5839,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4126 u84 84) u90 90),(R Z7747 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2140 44),Z5494,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6238,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4342,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1388,(R Z5178 u84 84),Z1388,Z1388⟩,⟨(R u62 Z2367 62),Z5670,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3351,Z6731,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R Z4600 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1654 u128 128),Z5285,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2598 116),(R (R Z5749 u38 38) u102 102),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3569,Z6887,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,Z7521,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5002 u38 38) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z5417 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2863,Z5883,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z335 7),(R Z4163 u84 84),Z7826,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5098 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2196 44),Z5594,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z3057 121),Z6406,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4470 u38 38) u102 102),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u93 Z1485 93),(R Z5206 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2430,Z5688,Z2430,Z2430⟩,⟨Z3412,Z6761,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4656,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1712,Z5309,Z1712,Z1712⟩,⟨(R u116 Z2648 116),Z5770,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3633,Z6926,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3703,Z7090,(R u1 Z14 1)⟩,⟨Z864,(R Z4921 u90 90),Z864,Z864⟩,⟨Z1787,(R Z5358 u90 90),Z1787,Z1787⟩,⟨Z2735,(R Z5797 u107 107),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,Z7580,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,Z5034,Z1082,Z1082⟩,⟨Z2024,(R (R Z5458 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u57 Z2939 57),Z6054,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4264 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z5626,Z2295,Z2295⟩,⟨(R u126 Z3209 126),(R Z6538 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4524 u38 38) u102 102),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1578,Z5252,Z1578,Z1578⟩,⟨(R u80 Z2495 80),(R (R Z5715 u38 38) u102 102),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3456,Z6821,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,Z7224,(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R Z4946 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u44 Z1829 44),(R Z5376 u90 90),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2772,Z5821,Z2772,Z2772⟩⟩,⟨⟨(R Z297 u102 102),Z4083,(R Z7688 u28 28),(R Z297 u102 102)⟩,⟨Z1116,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1116,Z1116⟩,⟨(R u57 Z2091 57),(R Z5476 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),Z6138,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z458,(R Z4310 u90 90),Z458,Z458⟩,⟨(R Z1363 u28 28),(R (R Z5160 u84 84) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,(R (R Z5655 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3318,Z6642,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),(R Z4556 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5271,Z1606,Z1606⟩,⟨(R u121 Z2550 121),(R (R Z5733 u38 38) u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3527,Z6849,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,Z7493,(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z4982 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1893 u38 38),(R Z5396 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2848 u56 56),Z5845,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4139 u84 84),Z7769,(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2154,Z5499,Z2154,Z2154⟩,⟨(R u57 Z3021 57),Z6354,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4366,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1392,(R Z5188 u84 84),Z1392,Z1392⟩,⟨(R u126 Z2386 126),(R Z5674 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,Z6740,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4616 u107 107),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u1 Z1668 1),Z5291,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2626,(R Z5755 u107 107),Z2626,Z2626⟩,⟨Z3575,(R Z6891 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R Z7525 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z5006 u38 38) u102 102),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z5436,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2868,Z5962,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z341 7),(R Z4172 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1182,Z1182⟩,⟨Z2204,(R (R Z5600 u38 38) u102 102),Z2204,Z2204⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6414,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4484,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5212,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2441,Z5693,Z2441,Z2441⟩,⟨Z3418,Z6794,Z3418,Z3418⟩⟩,⟨⟨(R u80 Z808 80),Z4688,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1737 u38 38),(R Z5319 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2656,Z5775,Z2656,Z2656⟩,⟨Z3641,(R Z6961 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,Z7121,(R u1 Z18 1)⟩,⟨Z873,Z4931,Z873,Z873⟩,⟨(R Z1813 u107 107),(R (R (R Z5363 u38 38) u90 90) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2744,(R Z5802 u107 107),Z2744,Z2744⟩⟩,⟨⟨Z247,Z3885,(R Z7590 u28 28),Z247⟩,⟨(R Z1098 u30 30),Z5041,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5463 u38 38) u102 102),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2943 57),Z6074,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4271 u38 38) u90 90) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z5632,Z2313,Z2313⟩,⟨(R Z3232 u64 64),(R Z6558 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4531 u38 38) u102 102),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u93 Z1583 93),(R (R Z5258 u38 38) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2512 57),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z6832,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,Z7262,(R u65 Z34 65)⟩,⟨Z917,(R Z4951 u90 90),Z917,Z917⟩,⟨Z1845,(R Z5381 u90 90),Z1845,Z1845⟩,⟨(R u126 (R u120 Z2800 120) 126),Z5826,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4095,Z7705,(R u7 Z306 7)⟩,⟨Z1123,(R Z5066 u84 84),Z1123,Z1123⟩,⟨Z2105,Z5481,Z2105,Z2105⟩,⟨(R (R u121 Z2964 121) u125 125),Z6182,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),Z4324,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,(R Z5165 u84 84),Z1369,Z1369⟩,⟨(R Z2345 u125 125),(R (R Z5659 u38 38) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3323,Z6686,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),Z4567,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5276,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2579,(R (R Z5738 u38 38) u102 102),Z2579,Z2579⟩,⟨Z3545,Z6860,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,Z7503,(R u65 Z66 65)⟩,⟨Z969,Z4989,Z969,Z969⟩,⟨Z1911,(R Z5401 u90 90),Z1911,Z1911⟩,⟨(R u120 Z2852 120),Z5852,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4146 u38 38) u84 84) u102 102),Z7795,(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,Z5508,Z2180,Z2180⟩,⟨(R u57 Z3031 57),Z6366,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4427 u38 38) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),(R Z5195 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,(R Z5679 u107 107),Z2401,Z2401⟩,⟨Z3375,Z6747,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4627,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u65 Z1694 65),Z5296,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R Z5760 u107 107),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3614,Z6895,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3862,Z7532,(R Z162 u12 12)⟩,⟨Z1053,(R (R Z5011 u38 38) u102 102),Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z5445 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2908 120),Z5986,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4187 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,(R Z5123 u84 84),Z1203,Z1203⟩,⟨(R u44 Z2245 44),(R (R Z5604 u38 38) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6430,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z625 u29 29),Z4494,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5216,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2450 u107 107),Z5698,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3427,Z6799,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z819 1),Z4716,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1752,(R Z5326 u90 90),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2693 116) 120),Z5781,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3647,(R Z6982 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7202,(R u65 Z22 65)⟩,⟨Z881,Z4936,Z881,Z881⟩,⟨(R Z1817 u107 107),(R (R (R Z5367 u38 38) u90 90) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2758,(R Z5807 u107 107),Z2758,Z2758⟩⟩,⟨⟨(R Z270 u38 38),(R Z4050 u84 84),(R Z7596 u28 28),(R Z270 u38 38)⟩,⟨Z1103,Z5046,Z1103,Z1103⟩,⟨(R u120 Z2064 120),Z5467,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2947 57),Z6102,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4280 u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,(R Z5150 u84 84),Z1296,Z1296⟩,⟨Z2320,Z5638,Z2320,Z2320⟩,⟨Z3255,Z6578,Z3255,Z3255⟩⟩,⟨⟨Z687,(R (R Z4540 u38 38) u102 102),Z687,Z687⟩,⟨(R u93 Z1590 93),(R (R Z5262 u38 38) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2522 57),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3509,(R Z6839 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R Z7322 u28 28),(R u1 Z38 1)⟩,⟨Z935,Z4956,Z935,Z935⟩,⟨Z1851,(R (R Z5385 u90 90) u107 107),Z1851,Z1851⟩,⟨(R u126 (R u120 Z2813 120) 126),Z5833,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4107,(R Z7736 u28 28),(R u7 Z312 7)⟩,⟨Z1127,(R Z5072 u84 84),Z1127,Z1127⟩,⟨(R u121 Z2126 121),Z5489,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6206,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z473,(R Z4334 u107 107),Z473,Z473⟩,⟨Z1376,(R Z5172 u84 84),Z1376,Z1376⟩,⟨(R u62 Z2354 62),Z5664,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3327,Z6720,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4590 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1643,(R Z5280 u107 107),Z1643,Z1643⟩,⟨Z2585,(R (R Z5743 u38 38) u102 102),Z2585,Z2585⟩,⟨Z3563,Z6875,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,Z7514,(R u65 Z70 65)⟩,⟨Z982,Z4995,Z982,Z982⟩,⟨(R Z1921 u102 102),(R Z5410 u90 90),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2856 120),Z5859,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4154 u84 84) u107 107),Z7816,(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5094 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z5590,Z2187,Z2187⟩,⟨(R u121 Z3045 121),Z6378,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4439,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1476 93),(R (R Z5199 u90 90) u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2408,Z5683,Z2408,Z2408⟩,⟨Z3385,(R Z6754 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4646,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u65 Z1701 65),Z5303,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2643 116),Z5764,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3618,Z6919,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3873,Z7543,(R Z166 u12 12)⟩,⟨(R u93 Z1060 93),(R Z5021 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2012 71),Z5449,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6006,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4208,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,(R Z5130 u84 84),Z1210,Z1210⟩,⟨(R u44 Z2253 44),Z5609,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 Z3189 62),(R Z6494 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u93 Z635 93),Z4506,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 Z1542 126),(R (R Z5236 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,Z5704,Z2454,Z2454⟩,⟨Z3443,Z6805,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4905 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u102 102),(R Z5344 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2700 116),Z5788,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3663,Z7019,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42060 ok42060)
