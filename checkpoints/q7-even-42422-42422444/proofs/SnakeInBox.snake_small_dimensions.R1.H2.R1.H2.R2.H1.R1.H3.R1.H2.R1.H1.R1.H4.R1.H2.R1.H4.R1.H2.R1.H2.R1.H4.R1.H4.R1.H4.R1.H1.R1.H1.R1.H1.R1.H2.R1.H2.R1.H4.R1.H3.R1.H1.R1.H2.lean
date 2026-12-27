import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s27795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105558217064459) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 1026920777309929524) (lf 15369281699) (lf 15369281699)) (node (lf 12248998395249496195084) (lf 1103512761596231716) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17249018089) (lf 1044949474571059248) (lf 17249018089) (lf 17249018089))) (node (node (lf 83572078723204) (lf 819738698689445912) (lf 83572078723204) (lf 83572078723204)) (node (lf 16040452263) (lf 8265006136212335362102) (lf 16040452263) (lf 16040452263)) (node (lf 2023575) (lf 999873890375434248) (lf 2023575) (lf 2023575)) (lf 3227927)) (node (node (lf 10403111059) (lf 981870486713958428) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629418) (lf 954868679756546112) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17248821457) (lf 101165002129428) (lf 17248821457) (lf 17248821457)) (lf 3490121)) (node (node (lf 8043618172539877081226) (lf 5100699688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231151792) (lf 1035947767908483148) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1957999) (lf 891809487940616224) (lf 1957999) (lf 1957999)) (lf 837753102634795032))) (node (node (node (lf 1204359) (lf 136348502523976) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 1026926274868150324) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 16443572408) (lf 13893198023) (lf 13893198023)) (node (lf 140203773386943) (lf 7305793463174249873470) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10537279629) (lf 837753098406936600) (lf 10537279629) (lf 10537279629)) (node (lf 3557187603) (lf 8043735279319965663286) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 7674638242969750470664) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 117108525670533) (lf 837755297430192156) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581245) (lf 8412670166292385923136) (lf 1581245) (lf 1581245)) (node (lf 1603336999258325028) (lf 1071957876316946452) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342687)) (node (node (lf 103364630315148) (lf 864793387331960872) (lf 103364630315148) (lf 103364630315148)) (node (lf 14161633475) (lf 8412724220483030745172) (lf 14161633475) (lf 14161633475)) (node (lf 7449747505) (lf 127557308121120) (lf 7449747505) (lf 7449747505)) (lf 954848888546885643))) (node (node (node (lf 2483134469) (lf 1035947767908483083) (lf 2483134469) (lf 2483134469)) (node (lf 11879669925) (lf 136347495530548) (lf 11879669925) (lf 11879669925)) (node (lf 123159329751184) (lf 666607513789169672) (lf 123159329751184) (lf 123159329751184)) (lf 3227907)) (node (node (lf 1695879) (lf 1143997876692123672) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 8412580091001303466042) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 696349) (lf 8781541966586139164680) (lf 696349) (lf 696349)) (lf 3375413)) (node (node (lf 1253401) (lf 954848888547246108) (lf 1253401) (lf 1253401)) (node (lf 140200686117051) (lf 125351037075528) (lf 140200686117051) (lf 140200686117051)) (node (lf 128108608643239) (lf 7674584207470803320854) (lf 128108608643239) (lf 128108608643239)) (lf 3457393)) (node (node (lf 999903581552459926) (lf 116553870278696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125357547602052) (lf 9372063002007264231514) (lf 125357547602052) (lf 125357547602052)) (node (lf 2023603) (lf 1044943976207532068) (lf 2023603) (lf 2023603)) (lf 9060286516))) (node (node (node (lf 73735) (lf 6715317487938654404632) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 1144037459110920244) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 7231799291609604079624) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 9731940489) (lf 9372062965723380514840) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 8043735281518988918842) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862815) (lf 7305703363693911605260) (lf 140202833862815) (lf 140202833862815)) (lf 3408193)) (node (node (lf 1269787) (lf 9150539909450900865052) (lf 1269787) (lf 1269787)) (node (lf 9371806279240076607646) (lf 1035951066443415624) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9076870067985174806694) (lf 1044943975268007958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359103)) (node (node (lf 3422871587) (lf 1144030862041055272) (lf 3422871587) (lf 3422871587)) (node (lf 1477224663142154308) (lf 1103490769752735756) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16712130791) (lf 7674728331454972461094) (lf 16712130791) (lf 16712130791)) (lf 954863185889493046)))) (node (node (node (node (lf 155659) (lf 981890277923356683) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 102259682132020) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 134705745018918) (lf 6376005711) (lf 6376005711)) (node (lf 2105533) (lf 127556101013566) (lf 2105533) (lf 2105533))) (node (node (lf 221195) (lf 1008889885857579032) (lf 221195) (lf 221195)) (node (lf 3288719401) (lf 954863182198407222) (lf 3288719401) (lf 3288719401)) (node (lf 2040021) (lf 1044925282630533128) (lf 2040021) (lf 2040021)) (lf 3424537)) (node (node (lf 1220629) (lf 1116978477548339228) (lf 1220629) (lf 1220629)) (node (lf 11584834533905444192282) (lf 1035933474257174592) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15504023779) (lf 7305649324896429572116) (lf 15504023779) (lf 15504023779)) (lf 3342667)) (node (node (lf 2214830107) (lf 125351036878888) (lf 2214830107) (lf 2214830107)) (node (lf 4765294659) (lf 1035951066443415628) (lf 4765294659) (lf 4765294659)) (node (lf 8523735119) (lf 108863999754272) (lf 8523735119) (lf 8523735119)) (lf 954846692946640920))) (node (node (node (lf 1335435) (lf 119852807847947) (lf 1335435) (lf 1335435)) (node (lf 1333091880732508196) (lf 116553870278708) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714439) (lf 134705745281094) (lf 16040714439) (lf 16040714439)) (node (lf 1153061708313116862) (lf 7674737355146901635140) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 385055) (lf 9371783742546483036184) (lf 385055) (lf 385055)) (node (lf 12282388627) (lf 9371900852629469298742) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244874) (lf 891813890416492552) (lf 122060489244874) (lf 122060489244874)) (lf 3211559)) (node (node (lf 954846693886673028) (lf 8264979100320919928860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244535) (lf 8265123235300205346880) (lf 35738356244535) (lf 35738356244535)) (node (lf 125909316706469) (lf 8191237155624174780436) (lf 125909316706469) (lf 125909316706469)) (lf 3391845)) (node (node (lf 6375612447) (lf 981886979388424232) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 8486529211176512684116) (lf 46734143692867) (lf 46734143692867)) (node (lf 24696717360) (lf 1044926384021225508) (lf 24696717360) (lf 24696717360)) (lf 9060122664))) (node (node (node (lf 4630814725) (lf 1117015861950873696) (lf 4630814725) (lf 4630814725)) (node (lf 12685025445) (lf 1026937269984591924) (lf 12685025445) (lf 12685025445)) (node (lf 1728595) (lf 7010429355525432049672) (lf 1728595) (lf 1728595)) (lf 3449251)) (node (node (lf 7600842271574581133446) (lf 1143997876692156440) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 981886979388538938) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701855) (lf 8781587002582412951560) (lf 69825498701855) (lf 69825498701855)) (lf 3522869)) (node (node (lf 18143619751945) (lf 1035913683047874588) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117023) (lf 981901273039798344) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805324288199) (lf 7674593214670058078230) (lf 135805324288199) (lf 135805324288199)) (lf 3391859)) (node (node (lf 53330676293661) (lf 136347495497768) (lf 53330676293661) (lf 53330676293661)) (node (lf 56629748359235) (lf 9372063005305799114848) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108019663920054450) (lf 7305703377987562766374) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 123151745187847))) (node (node (node (lf 1122439) (lf 7822122132363240767512) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 1144050653250650164) (lf 7449468971) (lf 7449468971)) (node (lf 14295916693) (lf 1044917586049024008) (lf 14295916693) (lf 14295916693)) (lf 3162383)) (node (node (lf 14026940553) (lf 85766739132444) (lf 14026940553) (lf 14026940553)) (node (lf 106115288719513) (lf 9371900854828492554298) (lf 106115288719513) (lf 106115288719513)) (node (lf 140202699612367) (lf 909828289194442764) (lf 140202699612367) (lf 140202699612367)) (lf 3547567)) (node (node (lf 102815008792731) (lf 9150566931048665137180) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028256) (lf 1117018059967332424) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638249700) (lf 828753601236353050) (lf 15638249700) (lf 15638249700)) (lf 3473791)) (node (node (lf 15235063971) (lf 1144034160575987752) (lf 15235063971) (lf 15235063971)) (node (lf 12175202411205714526218) (lf 134705744871444) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2089207) (lf 127555698245674) (lf 2089207) (lf 2089207)) (lf 1035927979182309430)))) (node (node (node (node (lf 548899) (lf 116557292929096) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 1026922976333217844) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 1103490772168654896) (lf 7449731147) (lf 7449731147)) (node (lf 69826438225983) (lf 999906881764573252) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269899) (lf 7084369463003828371480) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681310224) (lf 1035927976699035702) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 2039961) (lf 7674593206973476683784) (lf 2039961) (lf 2039961)) (lf 3277083)) (node (node (lf 46732801187861) (lf 819740898920677404) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 981890277923455040) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892579) (lf 7305658332095684329492) (lf 1892579) (lf 1892579)) (lf 3244369)) (node (node (lf 2214830101) (lf 864791188308672552) (lf 2214830101) (lf 2214830101)) (node (lf 6644359235) (lf 1144039658134208588) (lf 6644359235) (lf 6644359235)) (node (lf 17114718439) (lf 15570763808) (lf 17114718439) (lf 17114718439)) (lf 1116976279532273688))) (node (node (node (lf 1597603) (lf 136348502523980) (lf 1597603) (lf 1597603)) (node (lf 10994520702000933650442) (lf 126450682888244) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465225) (lf 134706148212846) (lf 5436465225) (lf 5436465225)) (node (lf 17249067201) (lf 1071984268622544976) (lf 17249067201) (lf 17249067201))) (node (node (lf 1302673) (lf 8265006119719660945432) (lf 1302673) (lf 1302673)) (node (lf 169328347856932) (lf 8412724203990356328502) (lf 169328347856932) (lf 169328347856932)) (node (lf 794715) (lf 1071957875511640072) (lf 794715) (lf 794715)) (lf 3162411)) (node (node (lf 84022336846697872777953286) (lf 864776895462899740) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 8412724209487914467392) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099004218327990436) (lf 1044943975133790228) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408231)) (node (node (lf 4228112407) (lf 105557948629032) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 9372062998708729348180) (lf 55531042086981) (lf 55531042086981)) (node (lf 679987) (lf 1044931881579446308) (lf 679987) (lf 679987)) (lf 9060319272))) (node (node (node (lf 13221568645) (lf 1144039658134208523) (lf 13221568645) (lf 13221568645)) (node (lf 103365905563812) (lf 1008926169741606964) (lf 103365905563812) (lf 103365905563812)) (node (lf 14698586323) (lf 8191020976244990836744) (lf 14698586323) (lf 14698586323)) (lf 3178761)) (node (node (lf 3288473613) (lf 9371900836136794882072) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 1144016568389795898) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913288357382577569822) (lf 7305604284502109274124) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3359035)) (node (node (lf 10268893333) (lf 981870486714155036) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866527) (lf 1117009263874179144) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805726941383) (lf 882806692101259286) (lf 135805726941383) (lf 135805726941383)) (lf 3424633)) (node (node (lf 87045020344130017658339344) (lf 123151745384488) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736546106338197510) (lf 1103464381204840456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023543) (lf 882806693175001126) (lf 2023543) (lf 2023543)) (lf 125351036878859))) (node (node (node (lf 1122313) (lf 9150287705672744402968) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 8043618185729653817398) (lf 11879702699) (lf 11879702699)) (node (lf 1827027) (lf 738665108095631368) (lf 1827027) (lf 1827027)) (lf 3293455)) (node (node (lf 1543675923) (lf 1026906483658653724) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897432) (lf 8412724206189379584058) (lf 105565532897432) (lf 105565532897432)) (node (lf 9371954918371161129118) (lf 1044949472155140108) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342661)) (node (node (lf 120409073885339) (lf 9150593952646429409308) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691421873) (lf 981901273039798348) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040878283) (lf 891802890870751264) (lf 16040878283) (lf 16040878283)) (lf 105562176487435)) (node (node (lf 12013887651) (lf 1144050653250650152) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 134705744920602) (lf 14698504387) (lf 14698504387)) (node (lf 2023607) (lf 891813893100847152) (lf 2023607) (lf 2023607)) (lf 102263641669690)))) (node (node (node (node (lf 1204357) (lf 125353386082376) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 105558217064500) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448523) (lf 1103512762401538096) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884026638398) (lf 999907981276201030) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 9887580933094851559428) (lf 8412535036313332006936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 981884780365316150) (lf 1466419) (lf 1466419)) (node (lf 16711950489) (lf 7674611221371986198536) (lf 16711950489) (lf 16711950489)) (lf 3244321)) (node (node (lf 117108525670547) (lf 8264961085922410414108) (lf 117108525670547) (lf 117108525670547)) (node (lf 846779546229620890) (lf 1116998268757835840) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859747) (lf 855785094202769428) (lf 1859747) (lf 1859747)) (lf 3162463)) (node (node (lf 86321998758028) (lf 981884780365135912) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235326147) (lf 8412697198885266473044) (lf 15235326147) (lf 15235326147)) (node (lf 17114718383) (lf 936856480001851424) (lf 17114718383) (lf 17114718383)) (lf 85765396856843))) (node (node (node (lf 1409359877) (lf 1035944471588290644) (lf 1409359877) (lf 1409359877)) (node (lf 12550758563) (lf 119852807847988) (lf 12550758563) (lf 12550758563)) (node (lf 6510223433) (lf 7305541231908302716936) (lf 6510223433) (lf 6510223433)) (lf 1157564758855778496)) (node (node (lf 1433739) (lf 83567984574488) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 864793388137316410) (lf 1499191) (lf 1499191)) (node (lf 794709) (lf 1044942874816839688) (lf 794709) (lf 794709)) (lf 3309867)) (node (node (lf 12282175639) (lf 8412580074508629049372) (lf 12282175639) (lf 12282175639)) (node (lf 96114251522628260181950494) (lf 9371972915721065496640) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13208400242012121219142) (lf 891795194289324054) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3285391)) (node (node (lf 12819095707) (lf 1008911876090232872) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 9371954915616207143002) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007251) (lf 127555698196516) (lf 2007251) (lf 2007251)) (lf 136348770959400))) (node (node (node (lf 11074183301) (lf 1144040757645852683) (lf 11074183301) (lf 11074183301)) (node (lf 103365905514636) (lf 1144034160575987764) (lf 103365905514636) (lf 103365905514636)) (node (lf 1728707) (lf 6051207670890045292552) (lf 1728707) (lf 1728707)) (lf 3293449)) (node (node (lf 5435957257) (lf 8412724187497681911832) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322647) (lf 1026922976333365306) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195679) (lf 7674584201973245181964) (lf 123710025195679) (lf 123710025195679)) (lf 3244351)) (node (node (lf 10268876937) (lf 1144000075715411996) (lf 10268876937) (lf 10268876937)) (node (lf 9371810785588751548590) (lf 1035947767908483144) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 9076870068535266394278) (lf 7305793441184017317910) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539321)) (node (node (lf 1335331) (lf 981901273039798312) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1103478674856214536) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800679) (lf 999900283486847014) (lf 8523800679) (lf 8523800679)) (lf 864791188308672523))) (node (node (node (lf 79791760605864921497911300) (lf 83567984312344) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 864791188845625398) (lf 11745452199) (lf 11745452199)) (node (lf 2023647) (lf 855758700152094728) (lf 2023647) (lf 2023647)) (lf 3227925)) (node (node (lf 10134659219) (lf 864776894657495068) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780440) (lf 8486529196882861523002) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510223393) (lf 7674521155976508391444) (lf 6510223393) (lf 6510223393)) (lf 3260743)) (node (node (lf 6862900449933387776138) (lf 100059182432296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557171377) (lf 1117009263874179148) (lf 106115557171377) (lf 106115557171377)) (node (lf 15973761194) (lf 936839987327189024) (lf 15973761194) (lf 15973761194)) (lf 126452897726475)) (node (node (lf 55528894275619) (lf 100060658843700) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 1103478676735262756) (lf 42336231399437) (lf 42336231399437)) (node (lf 25233924214) (lf 7305793455477668479024) (lf 25233924214) (lf 25233924214)) (lf 1008908580441292858))))) (node (node (node (node (node (lf 155653) (lf 954868679756480519) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 1144014369366392884) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 1103478676869480486) (lf 1695823) (lf 1695823)) (node (lf 16712016057) (lf 882809992917844030) (lf 16712016057) (lf 16712016057))) (node (node (lf 83572548509830) (lf 83567984410648) (lf 83572548509830) (lf 83572548509830)) (node (lf 16040583343) (lf 8412580088802280210486) (lf 16040583343) (lf 16040583343)) (node (lf 14967005335) (lf 127552475889672) (lf 14967005335) (lf 14967005335)) (lf 3277079)) (node (node (lf 12013723795) (lf 1008892084880834588) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629402) (lf 981890277923422272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140752589668560) (lf 891794094777696276) (lf 140752589668560) (lf 140752589668560)) (lf 3162443)) (node (node (lf 1286173) (lf 116553870114856) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119024) (lf 1117012562409111628) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8523735143) (lf 127555160375328) (lf 8523735143) (lf 8523735143)) (lf 83571943997464))) (node (node (node (lf 1335431) (lf 139647037456456) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 1035933474257109044) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 134705745215550) (lf 14966972619) (lf 14966972619)) (node (lf 1153061708850118878) (lf 7674728344649111994430) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10537246853) (lf 837753098675372056) (lf 10537246853) (lf 10537246853)) (node (lf 3959873587) (lf 8265096208204882935862) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 1044931879700398088) (lf 122610245066907) (lf 122610245066907)) (lf 3227941)) (node (node (lf 702645114753925252) (lf 837755297698627612) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953559197) (lf 8486457142587358347328) (lf 12953559197) (lf 12953559197)) (node (lf 195719848296484) (lf 7305766418486741418004) (lf 195719848296484) (lf 195719848296484)) (lf 3440993)) (node (node (lf 2214846491) (lf 102259413696552) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 8486511196778003169364) (lf 15235375299) (lf 15235375299)) (node (lf 24696963152) (lf 828753601907441700) (lf 24696963152) (lf 24696963152)) (lf 1008892087498440732))) (node (node (node (lf 4630618117) (lf 1026943867054456843) (lf 4630618117) (lf 4630618117)) (node (lf 11879669901) (lf 139646433067060) (lf 11879669901) (lf 11879669901)) (node (lf 14027440272) (lf 6124985639985762959368) (lf 14027440272) (lf 14027440272)) (lf 3252619)) (node (node (lf 1433759) (lf 1008889885857775640) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 9150449853951027707962) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 630813) (lf 7674755336560062316552) (lf 630813) (lf 630813)) (lf 3391797)) (node (node (lf 18143619768341) (lf 981870486714122268) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691372703) (lf 126450682921032) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805726957799) (lf 1044925283570057238) (lf 135805726957799) (lf 135805726957799)) (lf 3482023)) (node (node (lf 35736342749209) (lf 119852807815208) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026937276495052932) (lf 8486529217773582450784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859795) (lf 1044949473765752868) (lf 1859795) (lf 1859795)) (lf 5100699659))) (node (node (node (lf 188423) (lf 6862891440528599253016) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 1035953265466703924) (lf 7449485359) (lf 7449485359)) (node (lf 5704933445) (lf 7305586267904576503816) (lf 5704933445) (lf 5704933445)) (lf 3260685)) (node (node (lf 11879456909) (lf 85765396955164) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 8265096210403906191418) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070927) (lf 855785093665898508) (lf 14967070927) (lf 14967070927)) (lf 3440961)) (node (node (lf 50031738724379) (lf 9371900838335818137628) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 1117015860944044104) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 1044949472826228758) (lf 136904835916005) (lf 136904835916005)) (lf 3383707)) (node (node (lf 11208532131) (lf 1008926169741606952) (lf 11208532131) (lf 11208532131)) (node (lf 1477224663142137864) (lf 134705744805900) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2040055) (lf 7674737338654227218470) (lf 2040055) (lf 2040055)) (lf 1008906381149601846)))) (node (node (node (node (lf 548875) (lf 1026926274868150283) (lf 548875) (lf 548875)) (node (lf 30239724199971) (lf 954865381221548084) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449747535) (lf 134702523875376) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 891820490707484740) (lf 2007229) (lf 2007229))) (node (node (lf 352267) (lf 1116976278525083672) (lf 352267) (lf 352267)) (node (lf 4362477615) (lf 981884780365283382) (lf 4362477615) (lf 4362477615)) (node (lf 1745049) (lf 828753600028393480) (lf 1745049) (lf 1745049)) (lf 3162395)) (node (node (lf 29139004497941) (lf 1144000075715215388) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276715) (lf 1116998268757803072) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876195) (lf 7674584206371291693076) (lf 1876195) (lf 1876195)) (lf 3391821)) (node (node (lf 15944730714125) (lf 126450682724392) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1117015860944044108) (lf 5033730115) (lf 5033730115)) (node (lf 8523735087) (lf 111063023042592) (lf 8523735087) (lf 8523735087)) (lf 981868290710913048))) (node (node (node (lf 1597579) (lf 123154362794060) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508168) (lf 119852807815220) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 16040845519) (lf 134705745313866) (lf 16040845519) (lf 16040845519)) (node (lf 1148553160883421374) (lf 1044943978355015748) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 81605370723245044590002182) (lf 864774696171208728) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 8265123229802647207990) (lf 12550824099) (lf 12550824099)) (node (lf 122060489244826) (lf 936849886690279432) (lf 122060489244826) (lf 122060489244826)) (lf 3227943)) (node (node (lf 954848892909928580) (lf 8412553052910864777244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956091) (lf 8412697187890150195264) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474179749) (lf 1044942875622146068) (lf 128108474179749) (lf 128108474179749)) (lf 3424613)) (node (node (lf 2080595991) (lf 1008908577555300392) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 9371972926716181774420) (lf 46734412161093) (lf 46734412161093)) (node (lf 974947) (lf 828759099465662500) (lf 974947) (lf 974947)) (lf 102258474024971))) (node (node (node (lf 9463472261) (lf 1117015860944044043) (lf 9463472261) (lf 9463472261)) (node (lf 11879620749) (lf 1035944469373550644) (lf 11879620749) (lf 11879620749)) (node (lf 6107603027) (lf 7231790284410349322248) (lf 6107603027) (lf 6107603027)) (lf 3482023)) (node (node (lf 1187857) (lf 8043735262827291246616) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 1008908577555415098) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913153249393756454942) (lf 828743704692031500) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359031)) (node (node (lf 1261025489527668744) (lf 1116978477548503068) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015911309487) (lf 1008922871206674504) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608413863) (lf 7305703369191469744150) (lf 128108608413863) (lf 128108608413863)) (lf 3252619)) (node (node (lf 35736342700049) (lf 139646433034280) (lf 35736342700049) (lf 35736342700049)) (node (lf 12027628456416746422278) (lf 9371981942711529554020) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040053) (lf 7674638259462424887334) (lf 2040053) (lf 2040053)) (lf 123154362794036))) (node (node (node (lf 1237127) (lf 8043483061248158040088) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 837769591081353270) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 828747002958528520) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 14027202705) (lf 85767007567900) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184567) (lf 8265123232001670463546) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202699612319) (lf 127555697999884) (lf 140202699612319) (lf 140202699612319)) (lf 3178821)) (node (node (lf 120407194837147) (lf 9371927859933582409756) (lf 120407194837147) (lf 120407194837147)) (node (lf 1441187619047604256) (lf 1144039658134208584) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136355080093924) (lf 936849887898239002) (lf 136355080093924) (lf 136355080093924)) (lf 3539327)) (node (node (lf 11476983971) (lf 1026943867054456872) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 1103478675795738646) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114783927) (lf 7674737340853250474026) (lf 17114783927) (lf 17114783927)) (lf 1116992772206690358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855827861576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1035930175722176564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 1103492971191943216) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640414) (lf 127556503666756) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1400971) (lf 819738699897421848) (lf 1400971) (lf 1400971)) (node (lf 12953460911) (lf 1116992771199664182) (lf 12953460911) (lf 12953460911)) (node (lf 16711950549) (lf 1044926382142177288) (lf 16711950549) (lf 16711950549)) (lf 3326235)) (node (node (lf 83418980732527781374738436) (lf 819740899189112860) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221098) (lf 1008911876090331200) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15504007363) (lf 7674593213570546450452) (lf 15504007363) (lf 15504007363)) (lf 3260753)) (node (node (lf 86322065875085) (lf 100060390408232) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 1117019159478976588) (lf 13356277955) (lf 13356277955)) (node (lf 16040911055) (lf 130854232637472) (lf 16040911055) (lf 16040911055)) (lf 1143997877296545816))) (node (node (node (lf 7158066364012550996100) (lf 136347495530507) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342097980609806346) (lf 136347495497780) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5436448841) (lf 5460866824533992112136) (lf 5436448841) (lf 5436448841)) (lf 17249018081)) (node (node (lf 1433745) (lf 8412580072309605793816) (lf 1433745) (lf 1433745)) (node (lf 169328347856916) (lf 9150593966940080570422) (lf 169328347856916) (lf 169328347856916)) (node (lf 745557) (lf 7674701293364533772296) (lf 745557) (lf 745557)) (lf 3195179)) (node (node (lf 10256524826167014998022) (lf 7822284264148849655836) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216672815) (lf 8486511185782886891584) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099005867796758692) (lf 1044949472692011028) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3424615)) (node (node (lf 6375596055) (lf 105558217064488) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 8412724223781565628506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1666396739890462770) (lf 855785095276511268) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 116557292929064))) (node (node (node (lf 10000375941) (lf 1117019160485757030) (lf 10000375941) (lf 10000375941)) (node (lf 96768433094796) (lf 1026940568519524404) (lf 96768433094796) (lf 96768433094796)) (node (lf 14295916739) (lf 1044916486537379848) (lf 14295916739) (lf 14295916739)) (lf 3211529)) (node (node (lf 5435957261) (lf 8265123213309972791320) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 954865381221695546) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321435) (lf 101164465258508) (lf 15101321435) (lf 15101321435)) (lf 3391803)) (node (node (lf 10268893321) (lf 1008892084881031196) (lf 10268893321) (lf 10268893321)) (node (lf 140200551833775) (lf 1144030862041055304) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143297191) (lf 891813891356016662) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 87046200935750735069642768) (lf 125351037075496) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893165251) (lf 134699301470216) (lf 13893165251) (lf 13893165251)) (node (lf 8523817079) (lf 891813892429758502) (lf 8523817079) (lf 8523817079)) (lf 126450682724363))) (node (node (node (lf 40134926082057) (lf 9371648634557661675544) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 8264979114614571089974) (lf 11879702695) (lf 11879702695)) (node (lf 1728711) (lf 747672307484590088) (lf 1728711) (lf 1728711)) (lf 3326223)) (node (node (lf 1812111379) (lf 1144000075715117084) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 8486511182484352008250) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 6493929535256949604372) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 120407194820755) (lf 9371954881531346681884) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389105) (lf 1008922871206674508) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040878251) (lf 936838887815544864) (lf 16040878251) (lf 16040878251)) (lf 9060286475)) (node (node (lf 15235113123) (lf 837769590141796404) (lf 15235113123) (lf 15235113123)) (node (lf 981897982089117834) (lf 134703462531104) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2039929) (lf 936849889374634032) (lf 2039929) (lf 2039929)) (lf 102259413696523)))) (node (node (node (node (lf 1335429) (lf 125353654517832) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 954868679756480564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 134703329247300) (lf 14027448519) (lf 14027448519)) (node (lf 141304358887647) (lf 127556637884486) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 81000833945388945089052676) (lf 9150404799263056248856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 1008906378532192310) (lf 3691421747) (lf 3691421747)) (node (lf 136354475966616) (lf 828759097586614280) (lf 136354475966616) (lf 136354475966616)) (lf 3277089)) (node (node (lf 86321931657349) (lf 8412535038512355262492) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953559227) (lf 1144019866924712000) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 891813891221798932) (lf 1876069) (lf 1876069)) (lf 3244383)) (node (node (lf 103364630364308) (lf 1008906378532012072) (lf 103364630364308) (lf 103364630364308)) (node (lf 13624729795) (lf 8486484175180238897236) (lf 13624729795) (lf 13624729795)) (node (lf 140203773452495) (lf 127556502716448) (lf 140203773452495) (lf 140203773452495)) (lf 837755296490422283))) (node (node (node (lf 2483101701) (lf 1035944469373550603) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 123151745384500) (lf 1400995) (lf 1400995)) (node (lf 5436416017) (lf 7674476113383164837896) (lf 5436416017) (lf 5436416017)) (lf 3162371)) (node (node (lf 1695883) (lf 1008889885857742872) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 7822284280641524072506) (lf 30239992635415) (lf 30239992635415)) (node (lf 794701) (lf 8781532959386884407304) (lf 794701) (lf 794701)) (lf 3178801)) (node (node (lf 12282159251) (lf 9150449837458353291292) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405495) (lf 116553870311496) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400242012121219110) (lf 936831191234117654) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375473)) (node (node (lf 14966579355) (lf 1026926274868150312) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 8486529214475047567450) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007219) (lf 7305766427282834440228) (lf 2007219) (lf 2007219)) (lf 100059182432267))) (node (node (node (lf 13221666949) (lf 1144050653854679160) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 1026943867054456884) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 6124994647185017716744) (lf 1728659) (lf 1728659)) (lf 3326217)) (node (node (lf 3288604689) (lf 9150593950447406153752) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 1035930175722324026) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114603743) (lf 828753600296828940) (lf 17114603743) (lf 17114603743)) (lf 3309887)) (node (node (lf 12416393365) (lf 8043735265026314502172) (lf 12416393365) (lf 12416393365)) (node (lf 9371810785588751548574) (lf 1117012562409111624) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8781695141208057757862) (lf 7674728322658879438870) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3187075)) (node (node (lf 2617548835) (lf 1008922871206674472) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1103496267042521096) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800631) (lf 127555698212902) (lf 8523800631) (lf 8523800631)) (lf 100060390408199))) (node (node (node (lf 79791760605869320014209030) (lf 954846689523728408) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12819226795) (lf 864791189114060854) (lf 12819226795) (lf 12819226795)) (node (lf 1826967) (lf 882780298318970888) (lf 1826967) (lf 1826967)) (lf 3293461)) (node (node (lf 10403094675) (lf 85766739230748) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261784) (lf 9371972912422530613306) (lf 136352328261784) (lf 136352328261784)) (node (lf 1585320401457250336) (lf 1044917586854330388) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293511)) (node (node (lf 8043492070650799079562) (lf 102258474123304) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197695665) (lf 1144030862041055308) (lf 141300197695665) (lf 141300197695665)) (node (lf 15973564586) (lf 127554489204768) (lf 15973564586) (lf 15973564586)) (lf 702645113813434392)) (node (node (lf 55528894308389) (lf 954863182198259764) (lf 55528894308389) (lf 55528894308389)) (node (lf 5167996941) (lf 1103490771363348516) (lf 5167996941) (lf 5167996941)) (node (lf 3080313) (lf 7674728336952530599984) (lf 3080313) (lf 3080313)) (lf 1026922976333217803))))) (node (node (node (node (node (lf 286725) (lf 954868679756480523) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 864793387331960884) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 134702523793446) (lf 5436465227) (lf 5436465227)) (node (lf 9445854497302812360888) (lf 891817192172601406) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1138699) (lf 954846689523826712) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 9150449851752004452406) (lf 1450033) (lf 1450033)) (node (lf 1108007568218308758) (lf 828752500516749320) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293463)) (node (node (lf 12013756563) (lf 1026906483658752028) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814563866) (lf 1008911876090298432) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 936830091722489876) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 18143888236565) (lf 119852807651368) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620096901296) (lf 1144034160575987788) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927759) (lf 104465953177632) (lf 7449927759) (lf 7449927759)) (lf 83572212432920))) (node (node (node (lf 1597575) (lf 116553870311431) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1144019866924613684) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 1103496271069052996) (lf 16040714443) (lf 16040714443)) (node (lf 1153061708850118846) (lf 7674737351848366751806) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 702640716170477700) (lf 7822257240352062128152) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550856883) (lf 8412670160794827784246) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 855785093397463048) (lf 122610245001371) (lf 122610245001371)) (lf 3309861)) (node (node (lf 7822122132367603810436) (lf 7822257242551085383708) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548445) (lf 9150539929242110165056) (lf 1548445) (lf 1548445)) (node (lf 128108474425541) (lf 7305793440084505690132) (lf 128108474425541) (lf 128108474425541)) (lf 3490145)) (node (node (lf 2214846487) (lf 102259682132008) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 9150593983432754987092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 24696963120) (lf 7305658340891777351716) (lf 24696963120) (lf 24696963120)) (lf 1035913685262712860))) (node (node (node (lf 2483200005) (lf 1035951068658057312) (lf 2483200005) (lf 2483200005)) (node (lf 12684976293) (lf 981901273039798324) (lf 12684976293) (lf 12684976293)) (node (lf 123159329751184) (lf 6493920521460625080328) (lf 123159329751184) (lf 123159329751184)) (lf 3318163)) (node (node (lf 1695903) (lf 1026904284635693080) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 102259682246714) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 8191291192222633558024) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 13745439023113) (lf 1008892084880998428) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117047) (lf 136347495530568) (lf 140200686117047) (lf 140200686117047)) (node (lf 131407277777095) (lf 828753600967917590) (lf 131407277777095) (lf 131407277777095)) (lf 3539313)) (node (node (lf 35736342732825) (lf 123151745351720) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276495052932) (lf 9371972933313251541088) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859763) (lf 828755801064947750) (lf 1859763) (lf 1859763)) (lf 9328754740))) (node (node (node (lf 319495) (lf 7084252369413516525592) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1144039658134208564) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 7674521149379438624776) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293453)) (node (node (lf 14026940557) (lf 819740897712603164) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 8486457139288823463994) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587355) (lf 882806691430170636) (lf 17114587355) (lf 17114587355)) (lf 3473729)) (node (node (lf 85231410240267290920763402) (lf 8265123215508996046876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 1144037459110920264) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355080093924) (lf 101165404782618) (lf 136355080093924) (lf 136355080093924)) (lf 3408255)) (node (node (lf 11476967587) (lf 1026940568519524392) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1103489670777962516) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 1044943976341749798) (lf 16712130743) (lf 16712130743)) (lf 1026920777309929483)))) (node (node (node (node (lf 286739) (lf 1144019866924613643) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 981886979388424244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 1103486374122078256) (lf 5302214727) (lf 5302214727)) (node (lf 17181868220) (lf 909834889216999492) (lf 17181868220) (lf 17181868220))) (node (node (lf 614411) (lf 1143997876691959832) (lf 614411) (lf 614411)) (node (lf 4362477609) (lf 1008906378532159542) (lf 4362477609) (lf 4362477609)) (node (lf 2040033) (lf 7231871349203642138632) (lf 2040033) (lf 2040033)) (lf 3195163)) (node (node (lf 46731190542357) (lf 6863008536317934354460) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276699) (lf 1144019866924679232) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789635) (lf 1044925283435839508) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 1946378261) (lf 139646432870440) (lf 1946378261) (lf 1946378261)) (node (lf 5033746499) (lf 1144037459110920268) (lf 5033746499) (lf 5033746499)) (node (lf 69826438291535) (lf 114361557975072) (lf 69826438291535) (lf 69826438291535)) (lf 1008889888475185176))) (node (node (node (lf 1335443) (lf 125351037075467) (lf 1335443) (lf 1335443)) (node (lf 1333091880732491784) (lf 123151745351732) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1712209) (lf 134705745363024) (lf 1712209) (lf 1712209)) (node (lf 17249067257) (lf 1044949475913236548) (lf 17249067257) (lf 17249067257))) (node (node (lf 1187979) (lf 864774696439644184) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 8412697182392592056374) (lf 12550824083) (lf 12550824083)) (node (lf 122060489179290) (lf 999900281473581064) (lf 122060489179290) (lf 122060489179290)) (lf 3309863)) (node (node (lf 954848893111279748) (lf 9150422815860589019164) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 35738356211759) (lf 8486484164185122619456) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099005867797004484) (lf 7674737328758622568468) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3457381)) (node (node (lf 4228112411) (lf 1026922976333217832) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 9150621005030519259220) (lf 55530505183301) (lf 55530505183301)) (node (lf 974899) (lf 7305703376888051138596) (lf 974899) (lf 974899)) (lf 9060286504))) (node (node (node (lf 10000343173) (lf 1144037459715145824) (lf 10000343173) (lf 10000343173)) (node (lf 12685025421) (lf 1117009263874179124) (lf 12685025421) (lf 12685025421)) (node (lf 5704933395) (lf 7305577260705321746440) (lf 5704933395) (lf 5704933395)) (lf 3547567)) (node (node (lf 1140957193) (lf 8412670144302153367576) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 1026922976333332538) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424664121374) (lf 7305586270103599759372) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424567)) (node (node (lf 84122774184073) (lf 1144000075715379228) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911309471) (lf 1026937269984591944) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407143526599) (lf 7674638250666331865110) (lf 131407143526599) (lf 131407143526599)) (lf 3375481)) (node (node (lf 53328528744465) (lf 116553870311464) (lf 53328528744465) (lf 53328528744465)) (node (lf 98531217785703672605851654) (lf 9372063007504822370404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 1044931881713664038) (lf 2007269) (lf 2007269)) (lf 123154631229492))) (node (node (node (lf 1368199) (lf 8264843990133075312664) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 837769591349788726) (lf 7449468967) (lf 7449468967)) (node (lf 14295802005) (lf 7305604282303086018568) (lf 14295802005) (lf 14295802005)) (lf 3244303)) (node (node (lf 936845489248239752) (lf 954848888546983964) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 136901614297241) (lf 8412697184591615311930) (lf 136901614297241) (lf 136901614297241)) (node (lf 17114587343) (lf 7674728317161321299980) (lf 17114587343) (lf 17114587343)) (lf 3195205)) (node (node (lf 102814874558611) (lf 8412724189696705167388) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926222913568) (lf 1117019159478976584) (lf 175926222913568) (lf 175926222913568)) (node (lf 16644907238) (lf 7674737332057157451802) (lf 16644907238) (lf 16644907238)) (lf 83571943604235)) (node (node (lf 12013854883) (lf 1144037459110920232) (lf 12013854883) (lf 12013854883)) (node (lf 13893198019) (lf 1103490770423824406) (lf 13893198019) (lf 13893198019)) (node (lf 2023655) (lf 855785096081817648) (lf 2023655) (lf 2023655)) (lf 1116992772475125814)))) (node (node (node (node (lf 1106053) (lf 119852807815179) (lf 1106053) (lf 1106053)) (node (lf 100617059360931) (lf 1144016568389681204) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731143) (lf 1103496269726875696) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563640382) (lf 1071964475802632260) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1663115) (lf 819738700165857304) (lf 1663115) (lf 1663115)) (node (lf 12953460881) (lf 1144014369366540342) (lf 12953460881) (lf 12953460881)) (node (lf 15101239449) (lf 828755799051681800) (lf 15101239449) (lf 15101239449)) (lf 3178785)) (node (node (lf 86321931657363) (lf 7822239228152575868956) (lf 86321931657363) (lf 86321931657363)) (node (lf 855787295844221082) (lf 1026926274868248640) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007331) (lf 1044926382947483668) (lf 15504007331) (lf 15504007331)) (lf 3342673)) (node (node (lf 103914386186389) (lf 100060658843688) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 1144050653250650188) (lf 13624713411) (lf 13624713411)) (node (lf 16040911023) (lf 891817184522125344) (lf 16040911023) (lf 16040911023)) (lf 85770966990876))) (node (node (node (lf 1089541) (lf 981901273039798283) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 139646433034292) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510223437) (lf 630578716770140168) (lf 6510223437) (lf 6510223437)) (lf 17249018049)) (node (node (lf 1695889) (lf 9150449835259330035736) (lf 1695889) (lf 1695889)) (node (lf 1387137825643986964) (lf 9371972910223507357750) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 745549) (lf 7674728314962298044424) (lf 745549) (lf 745549)) (lf 3244331)) (node (node (lf 10256632915856673923078) (lf 8043645193033766928412) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823216672799) (lf 9150593972437638709312) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892455) (lf 1044957169273520148) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 6375858207) (lf 954868679756480552) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 8486511200076538052698) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2023669) (lf 891813892295540772) (lf 2023669) (lf 2023669)) (lf 123154362794024))) (node (node (node (lf 11074117765) (lf 1117019159478976523) (lf 11074117765) (lf 11074117765)) (node (lf 103365905563788) (lf 1035947767908483124) (lf 103365905563788) (lf 103365905563788)) (node (lf 14295916691) (lf 8781316786604770230280) (lf 14295916691) (lf 14295916691)) (lf 3227913)) (node (node (lf 2214731785) (lf 9150566928849641881624) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 981886979388571706) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195727) (lf 891789696731185164) (lf 123710025195727) (lf 123710025195727)) (lf 3440955)) (node (node (lf 12416393367) (lf 1026906483658948636) (lf 12416393367) (lf 12416393367)) (node (lf 140200551833759) (lf 1008926169741606984) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805189808295) (lf 936849887629803542) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 87046201075363972919820304) (lf 136347495530536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503777987) (lf 1103472077786349576) (lf 15503777987) (lf 15503777987)) (node (lf 8121147495) (lf 909828290939273254) (lf 8121147495) (lf 8121147495)) (lf 139646432870411))) (node (node (node (lf 79790579942186610048679940) (lf 864774695634141208) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819243183) (lf 8412553067204515938358) (lf 12819243183) (lf 12819243183)) (node (lf 1728663) (lf 792708304429383688) (lf 1728663) (lf 1728663)) (lf 3178773)) (node (node (lf 3422724115) (lf 819740897712701468) (lf 3422724115) (lf 3422724115)) (node (lf 1116998273120780440) (lf 9150593969139103825978) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510338081) (lf 828744804740546580) (lf 6510338081) (lf 6510338081)) (lf 3211591)) (node (node (lf 120409073901723) (lf 8486529180390187106332) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744825) (lf 1026937269984591948) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040681643) (lf 101166210138144) (lf 16040681643) (lf 16040681643)) (lf 9060319243)) (node (node (lf 8338730055520019054755) (lf 864791188308672564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 16443572256) (lf 44535388921925) (lf 44535388921925)) (node (lf 25233924214) (lf 999900284157935664) (lf 25233924214) (lf 25233924214)) (lf 102259682131979)))) (node (node (node (node (lf 1597573) (lf 126452897726536) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 981890277923356724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966989007) (lf 134703463465030) (lf 14966989007) (lf 14966989007)) (node (lf 141304358887615) (lf 999913478834339920) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 9887797105876965343236) (lf 9371765728147973521432) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 1026920777310109750) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 7231916385199915925512) (lf 1794139) (lf 1794139)) (lf 3326241)) (node (node (lf 117108525703317) (lf 9150404801462079504412) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548475) (lf 8043735284817523802176) (lf 1548475) (lf 1548475)) (node (lf 195719848542276) (lf 936849887495585812) (lf 195719848542276) (lf 195719848542276)) (lf 3277151)) (node (node (lf 103364630364300) (lf 1026920777309929512) (lf 103364630364300) (lf 103364630364300)) (node (lf 14161600707) (lf 9150566961834990714964) (lf 14161600707) (lf 14161600707)) (node (lf 140203773452463) (lf 936857579513495584) (lf 140203773452463) (lf 140203773452463)) (lf 85766739034123))) (node (node (node (lf 4630585349) (lf 1117009263874179083) (lf 4630585349) (lf 4630585349)) (node (lf 1532075) (lf 125351037075508) (lf 1532075) (lf 1532075)) (node (lf 101553310987325458780586000) (lf 5534689829625983565832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3187075)) (node (node (lf 1302663) (lf 1035911484024619032) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 8043645209526441345082) (lf 34638307581975) (lf 34638307581975)) (node (lf 794653) (lf 7674737322161552801800) (lf 794653) (lf 794653)) (lf 3244337)) (node (node (lf 12282224791) (lf 9371810766343270563868) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405487) (lf 119852807848008) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407277777123) (lf 127553415413782) (lf 131407277777123) (lf 131407277777123)) (lf 3408241)) (node (node (lf 12819095703) (lf 1144019866924613672) (lf 12819095703) (lf 12819095703)) (node (lf 125358554259650) (lf 9371972930014716657754) (lf 125358554259650) (lf 125358554259650)) (node (lf 2023651) (lf 1044942876695887908) (lf 2023651) (lf 2023651)) (lf 102258474123275))) (node (node (node (lf 13221798021) (lf 702645107438092312) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 1035951066443415604) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 6493929528659879837704) (lf 14698569923) (lf 14698569923)) (lf 3178765)) (node (node (lf 5436088337) (lf 8486529178191163850776) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 1116994970222952506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321375) (lf 7305658327697637818380) (lf 15101321375) (lf 15101321375)) (lf 3350935)) (node (node (lf 12416393353) (lf 8265096193911231774748) (lf 12416393353) (lf 12416393353)) (node (lf 9371810785588751483038) (lf 1144034160575987784) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076843046387410583718) (lf 1044942875756363798) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3219847)) (node (node (lf 2885984291) (lf 1026937269984591912) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 134705744773128) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 1071957877524906022) (lf 7986798647) (lf 7986798647)) (lf 100064618414134))) (node (node (node (lf 684626317392527492) (lf 1008889885857480728) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452267) (lf 7822284278442500816950) (lf 16040452267) (lf 16040452267)) (node (lf 2023623) (lf 891787497707929608) (lf 2023623) (lf 2023623)) (lf 3162391)) (node (node (lf 12013707411) (lf 85767007666204) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 9372062984415078187066) (lf 1531963) (lf 1531963)) (node (lf 15101321425) (lf 828747003763834900) (lf 15101321425) (lf 15101321425)) (lf 3342663)) (node (node (lf 8043618172539944263818) (lf 105557411659816) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 869299194305118384) (lf 1008926169741606988) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15168258218) (lf 891806189405683744) (lf 15168258218) (lf 15168258218)) (lf 83571943735320)) (node (node (lf 55528894275589) (lf 981884780365135924) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436448837) (lf 1103496268921569316) (lf 5436448837) (lf 5436448837)) (node (lf 16712130793) (lf 7674737344151785357360) (lf 16712130793) (lf 16712130793)) (lf 1035930175722176523))))) (node (node (node (node (node (lf 548869) (lf 954868683447631936) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 102259413696564) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 1103490771497566246) (lf 5436465223) (lf 5436465223)) (node (lf 2105589) (lf 936853188446388286) (lf 2105589) (lf 2105589))) (node (node (lf 106507) (lf 981868287690702872) (lf 106507) (lf 106507)) (node (lf 35737416622121) (lf 100060658991158) (lf 35737416622121) (lf 35737416622121)) (node (lf 1843413) (lf 7674584199774221926408) (lf 1843413) (lf 1843413)) (lf 3326231)) (node (node (lf 14161240211) (lf 1035913683047710748) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 1026926274868215872) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 127553281196052) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 18143888236557) (lf 123151745187880) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1026943867054456908) (lf 1597507) (lf 1597507)) (node (lf 7449927727) (lf 107764488110112) (lf 7449927727) (lf 7449927727)) (lf 83571944030232))) (node (node (node (lf 1204363) (lf 116553870311435) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 5100863540) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 134705745264708) (lf 14966972615) (lf 14966972615)) (node (lf 1153061708849987774) (lf 1044943977952362558) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 385041) (lf 8264979098121896673304) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 9150539923744552026166) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 882806691161735176) (lf 120410684874907) (lf 120410684874907)) (lf 3162407)) (node (node (lf 954848893111279762) (lf 8043618171436002656284) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1564735) (lf 9371900858127027437632) (lf 1564735) (lf 1564735)) (node (lf 128108474425509) (lf 7674728321559367811092) (lf 128108474425509) (lf 128108474425509)) (lf 3514795)) (node (node (lf 4228128799) (lf 954865381221548072) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 9371954912317672259668) (lf 1613893) (lf 1613893)) (node (lf 202317522141232) (lf 7674593222366639472676) (lf 202317522141232) (lf 202317522141232)) (lf 1035913683047514123))) (node (node (node (lf 4630683653) (lf 1035951066443415563) (lf 4630683653) (lf 4630683653)) (node (lf 11476967565) (lf 1008922871206674484) (lf 11476967565) (lf 11476967565)) (node (lf 15034097808) (lf 828743704423596040) (lf 15034097808) (lf 15034097808)) (lf 3350935)) (node (node (lf 1695919) (lf 1116976278525280280) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 954865381221662778) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701915) (lf 1044949471886704648) (lf 69825498701915) (lf 69825498701915)) (lf 3473717)) (node (node (lf 18143619768329) (lf 1026906483658915868) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200686117039) (lf 139646433067080) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407277777063) (lf 7305658333195195957270) (lf 131407277777063) (lf 131407277777063)) (lf 3359091)) (node (node (lf 53328528777241) (lf 125351037042728) (lf 53328528777241) (lf 53328528777241)) (node (lf 125358554259588) (lf 9150621011627589025888) (lf 125358554259588) (lf 125358554259588)) (node (lf 1728691) (lf 828759099599880230) (lf 1728691) (lf 1728691)) (lf 116553870114827))) (node (node (node (lf 581639) (lf 702645109585575960) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 1144040757645852724) (lf 4228243499) (lf 4228243499)) (node (lf 14295916741) (lf 8191029983444245594120) (lf 14295916741) (lf 14295916741)) (lf 3326221)) (node (node (lf 11879456905) (lf 864776894657396764) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 9150539925943575281722) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070879) (lf 891813890684928012) (lf 14967070879) (lf 14967070879)) (lf 3522881)) (node (node (lf 85232590831888008332066826) (lf 8412697168098940895260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 1035953265466703944) (lf 175926223028272) (lf 175926223028272)) (node (lf 136355080093924) (lf 891797393312579610) (lf 136355080093924) (lf 136355080093924)) (lf 3441023)) (node (node (lf 12013838499) (lf 1035947767908483112) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 1103490770289606676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114783975) (lf 1044949473899970598) (lf 17114783975) (lf 17114783975)) (lf 1026920779927552054)))) (node (node (node (node (lf 548883) (lf 9060319304) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1008908577555300404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 1103489672657010736) (lf 6375989323) (lf 6375989323)) (node (lf 2089087) (lf 936856486981271620) (lf 2089087) (lf 2089087))) (node (node (lf 1155211) (lf 6863008534118911098904) (lf 1155211) (lf 1155211)) (node (lf 4362477585) (lf 1026920777310076982) (lf 4362477585) (lf 4362477585)) (node (lf 1843353) (lf 7305658325498614562824) (lf 1843353) (lf 1843353)) (lf 3244315)) (node (node (lf 46732801155093) (lf 7084369465202851627036) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 954868679756578880) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 828753600833699860) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 18143888187405) (lf 837769590141796392) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 1035953265466703948) (lf 5570617411) (lf 5570617411)) (node (lf 13503584176538181550126) (lf 122058139484192) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1035911486239457304))) (node (node (node (lf 1597587) (lf 126450682920971) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 125351037042740) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 134705745477726) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249067233) (lf 1044949476047454278) (lf 17249067233) (lf 17249067233))) (node (node (lf 1187975) (lf 7822284261949826400280) (lf 1187975) (lf 1187975)) (node (lf 837769598262853778) (lf 9371927874227233570870) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410617757850) (lf 127555697967112) (lf 120410617757850) (lf 120410617757850)) (lf 3457321)) (node (node (lf 30238650343447) (lf 864776895194464284) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956087) (lf 9371927879724791709760) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099005867797004452) (lf 8191246162823429537812) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3359079)) (node (node (lf 6375596059) (lf 1144016568389681192) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 9371981933915436531796) (lf 55531042054213) (lf 55531042054213)) (node (lf 811059) (lf 7674638258362913259556) (lf 811059) (lf 811059)) (lf 9328721960))) (node (node (node (lf 11074084997) (lf 1035953267949748324) (lf 11074084997) (lf 11074084997)) (node (lf 12684927117) (lf 1144030862041055284) (lf 12684927117) (lf 12684927117)) (node (lf 1745107) (lf 7674512142180183867400) (lf 1745107) (lf 1745107)) (lf 3383707)) (node (node (lf 2214731789) (lf 9150539907251877609496) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 1116994970222919738) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357932668928030) (lf 828747003226963980) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522871)) (node (node (lf 101715094462613) (lf 954848888547278876) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200551866551) (lf 1035944469373550664) (lf 140200551866551) (lf 140200551866551)) (node (lf 127008828350631) (lf 855785094336987158) (lf 127008828350631) (lf 127008828350631)) (lf 3408249)) (node (node (lf 53330676293657) (lf 119852807847976) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736546106405347334) (lf 1103463281693196296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007253) (lf 855785095410728998) (lf 2007253) (lf 2007253)) (lf 125351036878855))) (node (node (node (lf 1630343) (lf 8412417942723020161048) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 7822257256844736544822) (lf 7449600047) (lf 7449600047)) (node (lf 1098995421161226388) (lf 7674539163777948139528) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260687)) (node (node (lf 1204243) (lf 1008892084880736284) (lf 1204243) (lf 1204243)) (node (lf 136902151184537) (lf 9371927876426256826426) (lf 136902151184537) (lf 136902151184537)) (node (lf 17114587295) (lf 7674737324360576057356) (lf 17114587295) (lf 17114587295)) (lf 3227973)) (node (node (lf 120407060603027) (lf 8486511165991677591580) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421881) (lf 1144050653250650184) (lf 106115691421881) (lf 106115691421881)) (node (lf 16644907236) (lf 747687700647411744) (lf 16644907236) (lf 16644907236)) (lf 9060024331)) (node (node (lf 15235080355) (lf 1144039658134208552) (lf 15235080355) (lf 15235080355)) (node (lf 14698537163) (lf 134705744887830) (lf 14698537163) (lf 14698537163)) (node (lf 16577781943) (lf 882806693846089776) (lf 16577781943) (lf 16577781943)) (lf 864793387331960843)))) (node (node (node (node (lf 1138821) (lf 123154362794056) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 105557948629044) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 134705745100848) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563509310) (lf 936857586492899398) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1155085) (lf 7822239225953552613400) (lf 1155085) (lf 1155085)) (node (lf 105564995960976) (lf 954863182198439990) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711852185) (lf 7305676339897124077576) (lf 16711852185) (lf 16711852185)) (lf 3211553)) (node (node (lf 117108257235091) (lf 8043600157037493141532) (lf 117108257235091) (lf 117108257235091)) (node (lf 855787295844155546) (lf 1035933474257207360) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859779) (lf 7305703368091958116372) (lf 1859779) (lf 1859779)) (lf 3391829)) (node (node (lf 103914386137229) (lf 954863182198259752) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 8265123246295321624660) (lf 14161584323) (lf 14161584323)) (node (lf 17114718415) (lf 891820483057057824) (lf 17114718415) (lf 17114718415)) (lf 85765396856839))) (node (node (node (lf 872488965) (lf 1008922873824018516) (lf 872488965) (lf 872488965)) (node (lf 1433771) (lf 116553870311476) (lf 1433771) (lf 1433771)) (node (lf 5436448785) (lf 7231754255613330292744) (lf 5436448785) (lf 5436448785)) (lf 17248821441)) (node (node (lf 1302667) (lf 9371810764144247308312) (lf 1302667) (lf 1302667)) (node (lf 169328347742228) (lf 864793387868880954) (lf 169328347742228) (lf 169328347742228)) (node (lf 745501) (lf 8191237149027105013768) (lf 745501) (lf 745501)) (lf 3260715)) (node (node (lf 10256632915856606773254) (lf 8265006121918684200988) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96111964126363120197550110) (lf 8486529200181396406336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 101165136347158) (lf 61029808136231) (lf 61029808136231)) (lf 3162479)) (node (node (lf 10671579287) (lf 981890277923356712) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943860034904068) (lf 9150593986731289870426) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2007267) (lf 936849888569327652) (lf 2007267) (lf 2007267)) (lf 125353654517800))) (node (node (node (lf 13221601413) (lf 1117019160754192486) (lf 13221601413) (lf 13221601413)) (node (lf 103365502861452) (lf 1117012562409111604) (lf 103365502861452) (lf 103365502861452)) (node (lf 1794259) (lf 675614713043927048) (lf 1794259) (lf 1794259)) (lf 3260681)) (node (node (lf 3288473609) (lf 9371927857734559154200) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 1008908577555447866) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862875) (lf 936825693675978764) (lf 140202833862875) (lf 140202833862875)) (lf 3473723)) (node (node (lf 101715094446217) (lf 1116978477548535836) (lf 101715094446217) (lf 101715094446217)) (node (lf 7084410014100092207262) (lf 1026940568519524424) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9076870068535266394310) (lf 127555698081814) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506553)) (node (node (lf 87046201075363972919787536) (lf 139646433067048) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177349128326) (lf 1103473177297993736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147447) (lf 936849888703545382) (lf 8121147447) (lf 8121147447)) (lf 837769590141796363))) (node (node (node (lf 79791760533807327459983364) (lf 83567715876888) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 9150422830154240180278) (lf 16040468655) (lf 16040468655)) (node (lf 1827015) (lf 101164196823048) (lf 1827015) (lf 1827015)) (lf 3195157)) (node (node (lf 1812127763) (lf 837755296490618908) (lf 1812127763) (lf 1812127763)) (node (lf 136351858475160) (lf 9371954898024021098554) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332689952801) (lf 7305586274501646270484) (lf 53332689952801) (lf 53332689952801)) (lf 3227975)) (node (node (lf 120409073868947) (lf 9372062967922403770396) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744817) (lf 1035944469373550668) (lf 141300197744817) (lf 141300197744817)) (node (lf 15973761226) (lf 891803990382395424) (lf 15973761226) (lf 15973761226)) (lf 123154362793995)) (node (node (lf 1351717) (lf 100060390408244) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1103473179177041956) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924214) (lf 127555698294832) (lf 25233924214) (lf 25233924214)) (lf 954865381221548043)))) (node (node (node (node (lf 1138823) (lf 126450682888203) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 1008911876090232884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730831) (lf 134704134553680) (lf 16040730831) (lf 16040730831)) (node (lf 140204310388927) (lf 127557308973136) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 9887797112474236461066) (lf 7084387477402337886232) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3557187619) (lf 1144014369366573110) (lf 3557187619) (lf 3557187619)) (node (lf 6376087579) (lf 7305703361494888349704) (lf 6376087579) (lf 6376087579)) (lf 3178789)) (node (node (lf 117108257235077) (lf 7084387479601361141788) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685107357) (lf 8265096213702441074752) (lf 12685107357) (lf 12685107357)) (node (lf 195719848542244) (lf 999900282278887444) (lf 195719848542244) (lf 195719848542244)) (lf 3318163)) (node (node (lf 846763051944411276) (lf 1144014369366392872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 9371927890719907987540) (lf 15235342531) (lf 15235342531)) (node (lf 1144045712428351662) (lf 127556636950560) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 85767007469579))) (node (node (node (lf 1409392645) (lf 1144030862041055243) (lf 1409392645) (lf 1409392645)) (node (lf 12550758563) (lf 126450682921012) (lf 12550758563) (lf 12550758563)) (node (lf 15034097870) (lf 5682263782215928414216) (lf 15034097870) (lf 15034097870)) (lf 3195139)) (node (node (lf 1433735) (lf 1116976278525247512) (lf 1433735) (lf 1433735)) (node (lf 65424633159703) (lf 8265006138411358617658) (lf 65424633159703) (lf 65424633159703)) (node (lf 696397) (lf 1044943974328483848) (lf 696397) (lf 696397)) (lf 3260721)) (node (node (lf 6715326495144419672198) (lf 85767007830044) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691405471) (lf 123151745384520) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108608643271) (lf 7305649325995941199894) (lf 128108608643271) (lf 128108608643271)) (lf 3441009)) (node (node (lf 14966841503) (lf 5100863528) (lf 14966841503) (lf 14966841503)) (node (lf 116561454579844) (lf 9371981937213971415130) (lf 116561454579844) (lf 116561454579844)) (node (lf 2023635) (lf 7674737337554715590692) (lf 2023635) (lf 2023635)) (lf 105557411659787))) (node (node (node (lf 1105927) (lf 702645108243398680) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 1117015860944044084) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 828744803935240200) (lf 14698569875) (lf 14698569875)) (lf 3195149)) (node (node (lf 5436219409) (lf 9371972893730832941080) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 1144016568389828666) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862863) (lf 7674593209172499939340) (lf 140202833862863) (lf 140202833862863)) (lf 3375425)) (node (node (lf 828746454143238280) (lf 8412670146501176623132) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9371810785588483047582) (lf 1026943867054456904) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9076870068535266164902) (lf 7674737329858134196246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)) (node (node (lf 2886000675) (lf 1117009263874179112) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 1103478675124649996) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114800375) (lf 7305793449980110340134) (lf 17114800375) (lf 17114800375)) (lf 100060390408203))) (node (node (node (lf 79174032212100) (lf 1116976278524985368) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 8043645207327418089526) (lf 12819226791) (lf 12819226791)) (node (lf 1630359) (lf 936823494652723208) (lf 1630359) (lf 1630359)) (lf 3211543)) (node (node (lf 14161191059) (lf 954848888547082268) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 105558217130048) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821471) (lf 7674539170375017906196) (lf 17248821471) (lf 17248821471)) (lf 3457353)) (node (node (lf 8043618171440365453450) (lf 4832264232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231151800) (lf 1026940568519524428) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130857051963562) (lf 101166881308704) (lf 130857051963562) (lf 130857051963562)) (lf 819738704125280280)) (node (node (lf 10773348921001831055364) (lf 1008906378532012084) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 134705745002532) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130745) (lf 1044943977012838448) (lf 16712130745) (lf 16712130745)) (lf 105562176553024))))))
set_option maxRecDepth 524288 in
private def p27795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c334463b8eb618ea381c75b0e6d1ba63ad87028dcf1ba437346c98dd21b22392c7270e491c0639387008e431d0c39a46ff8e861bfa38fc7430e5916ce3b185b28e3b1d8c39746dd8dba1c8238ac6dd0e291bc636e86f08d4b1c7c35246ed8e721c7234dc7390d3518fe3ae863e8d431d7437646418eba1a822d9c7470b65004e32080128c7f18fc009463b8c76004a781c0d500c23c0a759c0f700c63aca771c0e100963aba737c06d1dc5181602c8e6e87e702541f9452f8b9a14ba10cc06d04310876036821c843701b410d421f80da087a1ebc06f07ad04fe035813e810701a4041452d8b9a14b2299c5cd0a6514c62e6853088df173c23742cf8b9618120bdc09102f505e6048817882ff02440bf414f829e0b3a03fc04f00fd3cc6317860c9e5f0a0c7544f039e0601d275dc51700651b6e31c860c85ff035c75d40a5811e029211ac08b035a0bfc0b2869104691b6627886b788ae12ba348c6b70d211aae38f86da87071aac3a586d886fb0e0c304837c8e131b74384407d809a01f2345c75b0d153cb604380d100820262795c0f1028604c2794c0e3052d19be0f18204815702ac33787390e3a132a213c4270ac13c9e33780aa9dff019477f4f2581d61074064414d8c8e027203ec14d00f93c8e13b82969e430d940e84f1f81ca068278ec6f30ca13c46030808d0c8a3c4278dc5d31d85084610880aa9e331bd4382c75d0e093c3629b8f0c9e2f0f7c21e4f15835a022478a4659857a196278ac0f7057a190a789c0b5052d3c462028061071a0f741e6466d8cda02aa74ece9d015519b6336865500f119ce33980aa89a31844268413380c2051c0994f0f8caa1c42786c645079d3bbe0a38eee8cd319a40554e999d32083a3a4c75f0e9216ca760c32b131d3a8e0308223007601d237dc14701aa089412f86588d5b0d8c14b465980c2196438f86ad041a00340028ea28cb3018432c86851d81084637d82109e1702c406182969dff03dc0d5808b05fe0af40b28eff0d1f1a0434746b98e3e1ae2377c74b0ddd3c260f28254859f03e416746fd8dba1bf2783c373052d191e32380aa8cd719ac0554eab85fe02ac75581649e0b3b9c1b64f039da20742780c6550cc13bfe07b813084630bfc1184e4b80da392a77ec27506b93bee04582309df308a435787549def09ec13a82508d871d7c3614ef586560d9a779c36d0dce17ec37487589de31d94369c75f0da53bbe03080d5034a07440988eed8d021a6235bc7390d6d3bae30182fa9dd31c5436e86668ccb1ae438f86649dcf1d443714ee58eb23a2a771c27304311abe3a186ae9c9709cc7254ee1851a0d9a3a8c7530ea119c633880aa9dbf3b0c15947178ebe1c5a76ec29d05651b7e14e83028da30d9c36f86d09db70a741584ed983720d8276bc2a306620c0a3b0c7630ec23a4a327c29d0606193c3684ea9883e0322167c06b037a0b3c09f46b3846602ac75486b28d631d6c3584ed5809e0202769c74b0d553b4634c86558e96195275dc065044a3aea767c06302653b360a381d08c87018c3214ecb83de0c0a764c7630da13b0e74885f69d7700e403a46c38d860ac232fc75d0cbd1aa6045806503be3b0c11986a91d731d7435946fb9d761aaa353c1a3030e02ac04d86478cd21d6c32e46458dfa02ac32386728c7b1a9c356863d0c8a194437d8eb89d8f19b40554eb99d7201e2762c0ab079a19b437bc74b0ded3b0e0ef820e9d8301d400181309d7f025420c80c89d7b3af405546818e961a0275ec6811d771d2c3364643815619b43218681026d3ae600383cc8cfb1d6c33e4eb780c600ec06a81471d0301d40558e810ca13ad639c86909d6706ac0984eb18eb61a9a757c06900f91a363ae868c8de71d6c3794ead815619b432186f707953aae3468ea98eba19aa753c69503a53a7674e867082fb02440be4ea5815619b4321868102653a8e09880751d4319f43ad86509d3f1a5c33bc75d0ced3a761068e9b8c8a1ab274cc6ad015619143384181812204040c04e97852202ac35d8e818eb619a2725c1e304311d0623681288c97192c3a04e3d80a2392a367c09103010d6e2e98e3c86b30d6c06183588c9b193436741ef9d021b420f6c1ed03de172274ac64f0ec13a4e2e986169cf739ec3684e918e9e3a3e3af86c28c931d4432486e306cd193e327874d0bf13a3614283669d17174c2fc4e899cba00ca36fc64f0dbd3a1e2ed86169d0b073c1b446cb8ec61b2a362c6c506d219243714e838ec23a063b186c09cff0a6c1594e7d8bbe189273dc7630e9939e632486cd058539de3a986c49ceb184c2d184478ec21d8c39d443f887e02d42234e738bb60cbc1604e71803200bc1df408180d20202737c0fd024539461cd8e509cdb0c7418c4e6b8c6239a6190860c9ccf01bc2f683d69ccb1be4341c7390d05398e1eb8e618a7e15242e44e5f817603040194e5d83ce07a42e44e5b8856032238cc75b0e31396620e844480ff01a4073807e9caf01a403f4e55887a1bcc3ad870c9ca709dc2cf4e51812a10841f94e4f8c6e1832724c095072a3922726c06f07260f5a725c06901d201fa724c41907e5391e192860c9c8b0c8c3064e438bee147c720c74f0e531d7c3944e3f8ba615842c08e3d8bee18543a68e3b8ec61d8271cc5d70bf138de2298455006538d61518329060138ce21984391715) (ReplayFast.packedGroup 6 0x10cc2d1503f812a0244256503d9c761852761cec31db940ee2cf857e99fb160430a4ccb9a0233f40c38ccaa0731d3c7478edca06f3bb40eb5035821e3b7a818d0310642023c00b80930052081412b5031a0620dec19090338b9a1832818c321205f023c0498254a05b1c7c363502b8536042c159502986620d6a3f4c5d70baa1fa2813c74f1d1e3b6a812c0950122135c2565023812a024422884aea0430c8c803501f806e01d280ec6310c4d406e14b8252a03314f42e450178c96168a80ac321011e005c04980291cd63e567ca8256a027095405c80ad052d404628485c8a01f005c0148204a017175c8054e799cf21d9a806d0090585402e16185f9201319343ac46b7812a024435b5007811e02440ce50059ec615ea801c27903d6086a7ffc2731ffd27764ee89cd075a2702800c1f103e617227a1c42b1e853ffe0f1821a87d710341c683d11e320faa1cbc397089e0efa31dc06503b618ea7fec08d081e19a27fdc26b036a3b1a7fcc0d101b630d27fbc1b91feb0c3c0bc4ff38bb218527f8c41b08851d863b0874c9c83148c72085f69fdf16947f6c64b0ea93e367c683ca9fd70fcc2bf4fe9806e0fdc04d4fe789420f9a7f2c059025119960ef80990cca3bea7f1ceb50cc6026a7f0c09304f603227efc1050d9d3a960318ea49fbb077c77d4fdb8c5e188a7ecc5130bde17220eec25d03ba08ca1e3c421078d3af60d28ebd02693f5e0dc830f04f60d5a7eac487077d3f4e73b86e29f7b0cec15283129ceb110c2814855886a39d2423c5070a3d20ee31a860c825b03ec0bc4127825a006409347fd84f60d7a3d3c7a710aa1ff442384b9091220ea3fec7a710aa124c3fe43c787360f5a1dec3bd003a0f1a417c64b0b51207e02b87d3872a0efa3d3c7d30f4e20bc7de870b011a021c227846f074e1004219881e9fa31144237430586560c127e7c171033d3ece09c8fab8be2121242cc5f105c1210614d832f05851e9e3d387fd907612fc41747d38e9e21623d3c7d30f4e130c41747d39f66210422881090fa620bc25d88471f561ff40b88fcd89a612aa7d5cfab0daa39dc76e4fcb847a39b27dac50b0aed3eae044808b1f553e9e0b884aa90b33e9c74588589f4f3ed43178fa7108d3f267e282b29f8f143c28680329f8b16b42fc4fc388a212a27e0c1711f7f115c2554fbd897e20ea7ddc5bf09513ee618e860c9f6f3b9c1b44fb5905e12fc41d85cf0986391c3d34fb3896a20ba7d8c23d0af13ebe0ad819a9f5b08f41894fab8fa63ea614e83069f4f12ec4174fa585460cc41844ed984f60c3c76c4fa38bd218aa34bc1d10d2e02627d0c05701493e7e02c82049f3b197c37a43cd879a3c7403c4f9b8cfa19727ccc18f01313e5e1308365066d3e562e682049f2714442bb4f918ce21aac19b4f8f81a20fe4021814c9f1b3c7403b4f8b80960292271c4e31f13115c2544f87836e04040bc4f85816a144479d4f8381321a5c0e94f8181ce014472b4f7f83620af40984f7d81a6010c1ff809c9d7705e40be810709513a76044806504d606b474e45518a323aea2a6c54d0aa217221cec39f073a1722755c08b04ce3aaa7bdce63077d3de620d83d69eef03ac14b4f75881219a21bcc3790c193dce2f4862f09b6189a7b8c03707be0ffc03b8f019e02026a7b7c4b103a5055e07381569d4f19f47534157809a055a7b3c35d06be0c7c7b34f6d818e11027b5c6310c490dde1bb860c9ed30d7c7b3c2a506310cfe19f80c89ecb06fc72d46b583ba08cc35a81fe9ec7167c7b0c5110af93d7e1c483ca9e5f06f40358f2e8d2f197c34b4f5788563d5a16cc2d905aa172272dc2831cb53d76285857c9eb714442ae4f598cee044a768ced103a53d5e3108f3a9d4300dc0668ea09eab12ec0e94f53853a0c027a8ceb700e93d3e1ff809a9e9b0ac474786e106cd3d2e20d84409e93093c3064f478a6a15b27a2c3750c193d0e310859e9d6f3adc3284f4187260efa79fc03107813bb67768ece9e7b19a47534f3b8506167a79cc4fd0889055e0ab8eae8d1f3b3c34781669e6f10a47264f3587120f32799c5e90c453cae07c813e9e2f06ac07b8ece9e2b1884141835e9e2314ac1e1416581ee068c330865d0cc61a04345869b026205940e882b905fa0d8c1ab4eb78cfa04ca759c39307853a8604c866504653a663408ece9cc70e641cb85c88ec706bc334475f80ea3a84759475d850618741af475b8c5e17a426d86228d6b1a8c35a4753809a3aba3a5c6030ad91d1e2f882e685cb17c416f42dd85ba1704172414d810e05323a1c0651d31084603282108c9f175c32746a7819e1a9a39cc06f1cc51cde2068f108c7b019c31e4735834a3ada11ac267046908c604582308e67036478b44d1882e1342397c26b1e291cb60d28f2a8267069409946fb834a1bea354c2650d5101e6030807880eb018403a407780c201da03dc06100f505960448164841b0194106409d810e0272119c08b0465059e0448166879b019c1e64099810e02621f4c08d07d10f2e03383ca87a3019c1e843cf80ce0f3a109c0650425083e032820e826f018c09b413580c604d2098c06302610f9e04683e68137021c04d409f810e027a1f5c08d07d501f6035807c8e571d4c39946cd8ea61b32344c7530d111c9e3a9872a8e171d7c38540138e96004a351c74b0d4519e63a586788cd3)) (q (ReplayFast.packedGroup 6 0x378c6af8d9d0df637f23d8d08f0022307c0ad849b0b9e41a421c8011018202bc03682fb064218341bd84451bf612ec6f082250f61430e283851c9073004406080af20d2430c1ed8838a1870304057806f088a38ba41cc4451c591e963c784b91072047425e87a4a11f10e406080af211e1114699455f9d1e0ada2adc55f0b7a156a847c439018202bc037908f088a34b2847c43907b64204693908f002215ba847c06d1a2614ac685822309761ec25f2c025002a173c2e683c317c9307e21c80c1015e307c2228d1c9aa30044037849b08da420470e4c1f802201ac60f8141211e0f6c24d846d1aa2051c6c34c1f8872004406080af00de307c24d846d2183111470e50bf9c260f6c70d4e1d9c2e35ae1ed8e0e983f10e4036806b004a008400a80230916420c1ed9081183e38746eb8d551b1a383c70f847908e203540d283c31e2214946db85c91d46194433e8133026a03dc15c82bd1ad60abc1868e069e23009400a8f10a1070304057806f088a385a6b3c52b210533466688d6703163352668c18f030a3342858c06f00d634e40a28d02a15b0c3415750a58ba6184a84bc2230ef9423615e826b1d79191632283d0a0d3056c236849aa0870cac7495039863e0d72786c38d07cd37c605e802102f641a43674d93817e02f41b7835e8d871b0c3a74c8189160bea2ffc1fb1db504be81c85fa802332042ff80110c0604bc3a08489017e02bc037806d1b26374c85d82971be1364e05f80af00da01a4012801507ba0f646458ca7078642ec295829721191d06301806900420054248878d1a2a423c1ee83d90e82329a2fecd0d195104be82180110bfa180c2ff806d00d6050468a8109025e0b741718327054a1fc43ff90a10f821b1476e412f817a17fc0a080110c063204037806d00d601a402f877321421f746c48d7518ee34dc6c78407057a03640978d851e2a364c1368f0c802317fc64090ad091200421e6c06918a500460a08069004200540948011212e421c84c814318a500460108141002a04a48508811214a1f02002c011000a0f32852c10f1a0d4266035806918d1425e037806b07ba35840a38d9ea10f01a4641504389221e0a7cec31f214917fe2489087004200540a085ff0c0612240948d14989701bc62583dd07be3492625c06f00d231341ec8c4a9a2b01ac03490b09a1b0f741ef8e0a8fc7194437983ca8f673e7404d45ff8bfe1ea62f282eb208517fe0a08635190201a401080151a1a345484b83dd0bfe1ea4244812921321eca2ffc06b212e0f740348c6907b232e42ff8025002a1f8c84283c308da314c85ec14319051f8e034909700da0f743f18c92a12f01bc0348cbf028201bc0358073212e358268ac5e3059d34363ee814100da008400a85e3091220443e08129021e34543e087ad002a008c104881d210a206410281fb1a1942ee21c87ac9e9b0a6c7a64dc9851a0db23f1c4390fc53696037806d00d2323c6d282271b91372e03680691922369c1138dcaa173211c81682b0a16f0c9c17347e38fc6082442250b58f52043c3d950b199ea42c4623806b00d242ce0a18c5ea16301ac67a90af80d231da67ad0af028e052467a50af9a02051469b4c81990242b284dc021002a04a2640cc810c06420484d8da100d6051c6b14c81818202bc222908898cf01ac0348c671902050c62850ad8922421e3c68489210d42ae2c18612a1530d8c84a50a786ce1b9c3b54ca38442328a852c1710335428e74782b2a143205c3c181cf0ffd427e0788ea4a13b051c0a48cf8a13701a46635099821e314a84bc77d0c06008400a8147028a12240948d06a12b02fc0578296a1270d0418d8380a12301b4035834f054a0b9a847c06f00d601a46a98ca9028e3622846cc850442326a6d5c225044636aa845c2250ef9422603580691aaa32ac0a38d8ca10f12e43c4508580de01b4284855c9b6b01bc0348ca9044636d26f8c06f00d232a41128df0a10700540118204a103030405784449f2b182c7ca507f8cae1be41ee83cb000e01da7cbc1a71f2d1d0e12f87428c7b18f410741f58b86171c0fa507d820a41ee07e819aa0f3076c136820ea0ef0144040507588520f5a6c1c5110afd35ee6c182251af541ce2c985110aad41c61ca83f2a0df17ac312506d84c6034476344a389461b3a835c1ed043141a618f860ca0cf02bc056839500b600ca832c4a51ca104b60c9812c8d1f06ac07b818502861a3a831c0e11cad41861dd80590a61417e0e7905d9f6e17ea82dc32520b306740d080fb0d9d3ef618d8fbca0af1d3c394851ca0ab0c6c30650538bce188a828c5d50be9413e227904d8be21722825c6371cd141260268080856b16bc15a501d8bd60d1480e504788ae12a41e38484a08b0eb428e50318a1608dc2bc4f618232068242bc32f06d1213e04a80931ec11fa614285a48f6f1edc3f3c6350b9639a23dccc8b1ba20f6c6e947b7812a024c3db8f5d0acd1ede1908095011e024c3dc87e71eba15f43db825504ae15ec282828503ee16042d287270a3d1f9e3f483210fce17dc3a78729012a023c0498f5d0afa213c12b85050fdb07dc28f47e7817200a410c8321206241143f68095011e024c7ae87e704aa095c14281f70b4a211c393c7270e7d1fb604a80930b0215ea3dcc0b90052086481888570fda1ee4822c2091bb5410e31a82cea083) (ReplayFast.packedGroup 6 0xf3606080af004a00542d983bf08da31441e683dd1a1234ca1e6c025002a0efc23683cc9a133f542204c51804a00541df848b002a00946288603077e119c0a584c500de01ac24285f105ed1cd60358069035206cc62b46f98e0a0fa21bdd09506f30dec1bc45b398a2052c03788390df234b421c806f00d231346988cff081201ac67b806d1a22009400a8d03028e0f042d9852b0eee342411187349a0b076c1064cff80da01bc688825f04d6345c691837321291be637c8c5099f3160c29c4cc380de01ac2e185bd0909321e2c1832f1fe5315605e80210d9e0c7c0bd4c51804a00541df8c51018202bc243844498a301bc034823508da311c68d83dd1a39310e2e385c109092f9681685228ec30a141128da48e5f1d847454525863a05e227fc2210e850afe01280150b9e17341e1414b9072149415f806917ca052c6628cad07b2056c3978cb682970afc0a5852517ca13fc6218c5102b612541ec8069046a329a628cc4918a21832624c021002a3122628c021002a0c940914c498b9e04a2621c52500d20afc0a58837195530fe2f5909097cb14940a582bf00d201bc654883782b620aa292c14b057e14942438836907303040578442906f0f6c1ef83a700de20dc27e843b1c3120de0378021002a1a2470e452582960afc037852509fa20dc0ad8495046a34347074837857e052c415c48721351f2e6c683dd1b111ec66cb83dd1b311cbe236909a8df311b421d468982b604a2292c487046a384421dc15b213508d60128015077d052e15f814b002221243978235108a17542fa874f1d1e1c5c21d83dd07b61be46a8848b106e11942d882b30f9510ee3978011057e03040578069107208d4008856c846b1cbc0a5801110921ddc15f80c1015e01bc036806b00d2017c012801510562f9411a83a720d211b48638cad18be126c1e185ed18ee050429284450ac232ac21d8581080e4234652835b0c42213211ac14b057e1cbc41580c1015e01a411a8ca707b21a2211ac14b057e1cbc4158069046a42043d88cb4846b004415f815b00de17b40a5872f17ca20ac42480c1015e01b403483d9088a32442fd87550c9615bc28487b50ac2160411a82210b4d2f964158011018202bc0348839907232e41ec8445198d20e60349069195d20ae06080af07ba20ac41c84451c3d20ae1ee8011018202bc036882b20d211b478884450f6a375c1118db690570f7406080af00de111470e86f982b61be2397c2bf0e5e20ac008806f00d2126c0ad8ca91a1a420a415c82b0296122c37c482b829601bc03480c1015e111465e87b1886620aa397c14b057e11b4008806f00da41a46e98e1b1e2236d43da455b8e9e3a3c73f43eb857a389215fc72f057e01bc0348c4d02961be40a582bf00de0fac696872f091601bc0348c4d1a62312c0368d111e22156c684472f857e01bc0348c4d07d634b469880d9189601ac67b806d1a22009400a8d03028e1cbc24a8f110786342428d803b0f4b076c1118ea30ca619040ff472f80d201bc626806b19ee34bc6818147090e1e24269872389661e2a2d9c06f00d231346988c4b00da34440128015077e0f0424a852b212e34221f5c06f057e34bc27e9080857f030405782bf07ba0fac6998f391a690fae15f814b07d642041ed83dd0b66349a37cc78d00e61ed22d9c5b31ace342a2d9c06d1a26156e11187b487d70afc1ed83dd004a00541f58fd51a510fae2438be500da01ac26984fd19f2344c6938f1109fe342c6f88d0519fe035484e80f707233adc75142bf857e123400842bf829601a4628806900da310c0358c3d179e311c2388479057e136c26984fd09fe310462781a501ba101c1c78df10c1a30fc04480f70e5e190c62482b91b250afe03488492102313c1e6840707220fac7a38777057e21121f5c06901ba31021c8c06b00d230f40d28c40857f01a4623838f00da310c0358c3d179e017c15d82bf18aa0a6480c438f80d201b462180bf015e09ac12f8c491e0e311215fcec70dee0f440078391071e190c15f83ea857714dc1368ec70dee0f440078391071e190c15f82bb07d717d42d9874c829701a427984390f62052c8408c4e80131be437b86831d8e0024767414b89e61ec421c80c1015e01bc034814b088a32f20a5d0c50f6210e48668723046a156c29b814a846b004406080bd015e01b4035806900420054011844517b633146488c65190e33247f28469024611e40c18cc7040a0bec17b856d0a4e39ac29a85c909e20b1c24e8cb307d6330c252857518de326407b81df046919166ce860c8ab70304057806d00d21114648414b8b02004421c87b1218a0304057806f00da01a400a802304da052c2228cc5190e08142b684790a4e15820a5c4150b021c8c00884390f62052c037806d00d601a402f8c690ab6069483487a50ef232e40e683890c89433621c87b1018202bc034815b0d111c8e06080af00d21ec421c8689888a32aa0a5c06909f61c8c3a886890296432c0ad8c76a19717ec3c850c58f620304057844521894326284852ea18f01b40348c8b20d23232651cca319251c062fd83e30e021d5a862c069087232ac0fb801120d2331c847c56f0ada142429846a781121a9a6cec123183f0c8c17d47b1a11e004460f815b0936173c21c80c1015e01bc036806b0f620f6c17b82fb05720c84306837b088a))) (q (q (ReplayFast.packedGroup 6 0x34fc28d81db03fd0fae1f0814b029201bc036806b07d6378c6af8dfd0ccb03c412643eb87c2052c0a480d5007201bc036806b07be10e40e986990caa19e403a87610cca0bfc6a38ddf07d63792332c06f00d637e46ff8d4b07d73c44078819988c2044a0b2c42f03320f8406a814b007201bc084806d00d605941f584390cca374c6a981a5089606841258db48ccb0fac21c83e107be10bc0a5814901aa00e4037805f004a005439a80f1034a19941b981d30d3219e434081130e5a118415c83bf05e20bcc71584990e8119960a583e1085e0fac1ef875f0e6a03c485486648ebf01bc0368c0706f51cd6037806b17da0dea332c14901aa00e403781a51dde074478182bd0d32088c7108e270cf236ec08984611e210fae217883907c2052c037806d00d6385c6f18d5f01e242541b1837307d63bba0b2c42f10720f840a5806f0cca1cd46b6806b00de357c0a480390a4a01ac0378d5f00da378c06a80bf017a3a8c6df824b048233bc6f580991dfe0594712473587c2052c0a487348ccb0f840a581490cca1cd639a87a28ccb008405e817905fa01bc0368de30cca09ac1328e251fee37aa332c06b00de357c0368de30292035401c85251d4636fc125824119de19946f5452581e23ada217c14b031e060c03780af00d6005421780a5199910be0c1814b031e01bc057806d002a10bc0528cdc885f052c078818307c2063c0a4806f085e339c5f0837b19c2093675b82fe833320e40a5806f015e005430481990a0614940c1824d014a3342292c3e1029605240cc83250e6909362698c5484930cac397419990720f840a5814900720424292824d012e063c4228199109a10e4036806f1bc61e543af8225049237f2126c8390a4a052c084806f049a06646688cef0f4710e43d1424d8a4a182c30483e102963d243af84390f6a09343b0475f8292035401c80bf017a01bc036806b1bc6357c6b68dbf034a06141118f030f2a1d7c1b1831f05720af41ab8e248a4b02f401083250a4921360d280d51f0521160a5806f00d6357c6668439031e0c943d1477981e204ca3b0c76100de36941118dac8eef03c474c4735891e1dea21dc5010c1910c60c1842f815e005405243e180de01a40a58c7d07c210bc41c8cbc885f13cc034806f00d6318c0d280f102863b3c3408699015e005406e81d30306063c0528c3887c301a4037806b18c6052c63e81a501e2050c76786810d32420465e80dd0872074c0c1818f18720374034806f00d6318c0d280f102863b3c341806d191e017c1f08c97048610e42188c9f0eee097c79343e181ba01a4037806b18c6069407881431d9e1a0434c867f1d7201b464780bd0042022c13281df1d4a3bec21782fd03a605e40c28c6c849f063c12743cd8116077c31f424f819e026a0a5c0c1015e093c222814a8577126c0e6c44f08dd052e1f083cd00de01a40a58ca9194e0f64655414b879a0f8441b843b049e052c262806f00d601a40ad8603093611a45e784850bda17a45f381cd198232f427b88450b0621320e6c3cd07c210ec41b815b0c06052c262806f00d6093c24d8469090a17b42f48be7179e1cd4036806908260e3c0e683d909ee323465d853710890736036806900be32446648537108a1e3c4298779039a0aea5f3c0c1017e167a5e7c06f00d231ec63f83d918f920de0378069197e1bee65c83d9198d1a261ec8c908c8b30ec1ec8c36889b32741ec8ca0849f0f840a5824f0c8a01a4620844d19051966043825f01a219ca322c24f07c242ba127c3e1079a01bc034824f1952329c1ec8839195516ce7fb8c6a87a301a40378ca90826030405f86fd0dba0f4426785350a6e183c2cf8cb0849f0f840a5806f00d2093c626844d197d0e3e035806918c20f64632424f82960f341f0838f049e18342808837087701a46258c4e871f01a401080150b9e1a245e7424f80d601a41278c3d18d2056c32c8603183d093e20981a9098a01a4322824f0b66182c034805f0c0610ec619838f010e033c8258f2705f60bcc3418141057204d2322c6450c06423a322c0690b6720dc62943e182961314037806d0b660f846e98d11087637921f0c5b30296131403783e11a4a140468181a90c8a346c60e860d064a196601080150256125409146458a0201bc01080150c8a30a4698860d02b6426c0918493183d1916280806f0c8a2f9c306806f00d633dc0a38cff17ce035405f80bd20960c747bb8d17044a1bec32c82b906ae348a322c603004200540ad8c490c89340e0378d031b1210ec6cf4d25a1020f861f083df0b66052c262806f1c2e34b421d8e2e8897051c768807487c316cc1e6814b00de382c69283e11a4e365c0378e0b1c521024692815b00d635640a3844a9a4f01bc714815b00d635643d884f7028e1e32689c5090a590f861e685b300de01ac6ac8d97028e10b47058d2502b638ac1f086030dfe1e44685c7550bf51136262843b88761d2a225c1b309e6123424387910f1217ec3a7871708ca11342258c519d9e20ae26586dd0d0d10ee037806b0bda1214234843a8b670f741ed83cd018202bc037882b0b66056c24790c09057030405784431a4d16ce0a584c518a20f741ed83cd00de01ac2d98e0f0c0620ac24d8469090a17b43a545b3818202bc2d94c5187ba0f6c1e680c1015e01bc85f8d2b1c5a056c2d9c82b0881) (ReplayFast.packedGroup 6 0x1e421e1c01303fe052c07880f5090e1e241e183d9080e12cc27980690f16134c65b81b318a10f0e00985fb0eaa1bfc243878907c60eac3c341ff802604c40a583a703fe0f2430183c302861e4438081310792180c009814b0786050c0d280f100720f4424d84611d9e19fc33b819102250f4627983c301aa052c09883c90c06004c0a181a501e23b3c340869903ae0d8c17d43c382620f2430181ff074e004c0a5806f00da009400a83d108ce1e4422683c31e2214242f685610efa17ec2c087550dfe192c1f185a7044a089c6b7444d82620f243018013029607fc233844c87a304c41e4860303fe0e9c009814b004a005423387910f1e17542fa87550eae1bfc39283e300723f54078878d093613ec23083d10469119e0348145107231fa15ec06900da31cc12f808700be13cc21d84fd18ce06cc20986590c861b7415c82bd099e31e43078d928793052c1e48467028a421a233c4670912119c0098789091a12e43c64467804a00541df8013079207fc226c14b01e201bc0358467090e1e34865874f0eae1b4c39284fb098a06cc11a84bd0962121433f877b0f1617c42f4868d1f821dfc3c981671dae1e021e4c3c90296050c00984bb0f0d0f260a5814300261e34246814b0286004c3c681a501e203d401280150f22121c1e187891d9e1a1c36e844d0792104c25984ca889b17442ea90850f1d0f26009814b02861e442438789004a00541e1876d034a07fc1d380f101ea17e43aa874d0dfe38ec1e487930c2e184c20a826f1d4a03541f143c980d617a426d9085208e1c8a1bace950c2507fe009814b004a00540ff814308723f543c6420d83b613fa0ffc0f507ba0afc009814b026201a4843860306f631d406f806900da31cc12f8025002a0f0428d852b18e201140ed822103fe1a7c3518eb10d7a083414882b906c60bd2163c37905f5093632485fa8027004c01280150417122c1df4199894a05ea05ec1a50415004e41c80f5033201a4126844d02622f3c06d81a50282052c07880130c8a149405e8439206d02f61e4825f179e036c0d2814101e202f40348021058e3dfc15e86850d021aac34c8f9703a20bf40c1818502f231ba163c069196a011c1c488370c062f3c1e4814119660b1c1ba856f0ada14240348bdb079b3d2429842c7834a03c4034805f0ee23bb40e8853d058e32641e6866a8a4b01a40cc824d01ea113441b8131179e0d8c1b28525080e0b1c659452580d2066412680f5089a052c5e783c904be036c0d281410a4a427a29ec0690042060c0c28ff718dd1496146876e802703d40cc83c900d20934226825f02622f3c06d81a5106e05040a580f100be021c01f818f1dda074c0e8843906c60d9465a8cb307120b1c33480130cea0eac08942c780d22f6c05f80bd082a104c6648cc51e863c542a1853d058e10c623885c8849b0664098814101ea052c034824d179e20dc0d28603212a423c1b1824b0c8a00fc0c780cf0d2d0f2603680690d12323217fc0bf00d22f4c1bc8f7683330664126c48f2101066607a83dd07b6052c01c8131028201b41f5819901aa0bfc1268de71bc2149403a837b1ace372a126c0d507b60f741f58665049a14947518430849b19941ee824d04963802126c3db07ba0fac0788d6706f609346fd42ff87b60f7417f83c919da359c67843c9831e035401c87790cfe0e4632f809885ff03c417f80d507ba01b466f839119b10bfe06a83db07ba0fac01c80f105fe3d441bd8dca85ff0f6c1ee83eb007203c41e4852505fe10c61bd8dae83330f6c1ee803901e201bc03687b11af236840cc8cd71ace0f246b941998332359c6b9419980da35e401c822303b606621e4c1db0446021c0668ea30ca219f4758863b1d9e0f24054820e87d70afc61243d1897a3d6433f420b81b63a92098c14b021234541f58069026232ac07a8407029601ac62f80f10212057c63b876d034a037421c8e9900d201ac62f81a500da322c02f80210d323b1c0e9826b04ca060c0c28ca50b663252098c06900d60fac62f806d191603d42188ca7071204c43438c77034a420427984fd07a232b2098c06907d6052c0358c5f01e231dc0d28ece802700fc04380f1034a093c06786610cba1a040098669041604c21f5c0c1015e110c03783eb01aa1f2a0ccc025002a0f040cc851b0cf61a940ff43eb81ea0f74037806d07d6190470e8dd71c3e3a8c6b38db68c83052c1f580f507b6030405f80af00da10c460d8dd105fe37bc7bb904b088910c606080af004a0054684442f871a0fa21f5c839029601ac328867d01ea0f746c68d5507c306941d4c0f11d9d08d60d98ece833302bc0128015014a0efc0c1819882cb38ac1ef8e2e81eb01bc07a8d8902ca36040378bf306f505960a5806f00d603d469c80f100da35dc08483e1216202f401082ff04be1944358867d1efe36540b28183046a33447fb81791afa0bf47ee423582960f8407a843102cb01bc0358d3901e20424858806d1aee0bfc32886530cee197c06b803900be044c23082351b2e0eac1d4809b079a33546be82471ae21dd431d40f582960f8401c806f00da01ac0a48839085e05941f580a9034a069c6a98d471abe352c1ef843905fe08946ac8d610ca2194c3018eb10cee190433c84610226003407a820d2016212424a87908cf301ac037806d1a8e009400a8f110786)) (q (ReplayFast.packedGroup 6 0x2edc25b89709a2f12c425e89689a2b28ec25a8a509a27344c48184b714a1344e25884bd120134465c384b51765342649a84b1126d340e2e2831299ff016c1e04cf9821239fa67bcb3519e312f449d4cef839e21c2676ca5f19cf12f44844ce1854a0d2c1894cdf99be255c25d897099bf130c25e8b8a99bb036c1064cd9865e38e4627874d09ea38ec7434cd199a212ec25e895499af12ec25e893099ab130c4774cd1970e130c4b64ccd999a2e342618972999b12ec25e8958978b2f1425d8b90998b3314664ca3b0986240a662c4bb097a23f2482ca3d09862412661c4511983017402c846e997b2e7c25a8b7a92bb32f425884b712b932f65cb84bd12b5192632485f699770cbc7a64cb3898232ca65bc4b3097e2dfa65ac4b3097e28e2659c4b3097225925c2c4b3097e2e12656c4b3097e12e45be488d821a2232636c17b18da0c5a654c3410d1105d60ba8351095616fc313471d8e3a1d32650c5070baa390a64fc3271d19129e25385c8993b17c480846c38d8638e264cc1c9038a222264bc5df0c45325614d82b08d470c7c3514c9186360a9419d8314991f323c648894f09762572648c4bd09862dca647c4bf097213044a94c8d80aa029263fc96109862de263ecb0f098624ca63dc28504a131e622b8faa8d8b0cbc3624c7581ca0292639c1f7056131c60fd884698df0d3c2f5862698db05ec7b446898d12189a635ce6d062606e40bd46c385361b0a633c50918cb17b42e448d98392071446c4c638abe17e2630ce910bf5214e14688528eff1dfc49c4c5f818a0d7a62dc5e90b911e463c886d498b303ec09147758c5a1dd262bc01310453156009882098a3004c3ff4c4f865e1e8a626d08f0a6509ee13d81b906b9312e017801d0251312608782b28c67172c319860c988311640194c3d9e0a17e261dc5db065e185261cc62f20a530de21685a2986b18c43114c338bda15820f7c1ef1ea530961958e8b1cf63d4a60fcf1b1db930762f3856087470e8c1ca852c98372f44603c7910ecd2fce2c1835a97db06dc080817a97cf1b0c2fd46c58d8a39fa3bcc3410ef12f863a885fa97b7158c6894bd38872168a5e8c5d921552f3e42385a5044214ea429cdf31afe13dc6fa484d8222043c4394845827e12122afc55f0e9d20ee22d85c89073017410248379fa60db2408c01d04091f064238af28f6b0a5412c47798c621de23d8c5cb10751e967d481ef1db5156e2ad8e388f473edc71c4795840614c23c9cd191a42184468f47918ea23a2a3c7c5831fe51e360318ebc8f17004c3e04789875e39023c3c5e30b911e062f6856c8eff071c459477d802620423bdc1cf10bd1de62ba86288eeb177c31347718a12411a3b7c58320511db62e985d71405112e06a844a835b06b4755476181b63e623afc5d919f11d5e06c907e8e83021c836473780ca3fea39ac0d90e6d0596216816488cf023c233472d80820272392c5cf209d1c8e0698f4e8e0300fc7cc46fb81a63dc2118c267046113460da84d085b706ec16d419983760662127c03f049d1af61978e868ccb06fc78a45418c621992083c1bb020d0af62a082bc8097012c83146a58c5a39f2351c1710d3f12ac2e383188d2f02240458fa88d131704189468782120ada342c17107a119ee2b184770aad19e60fd851e8ceb12ec3e14665868a41ba32cc273043d191601680190409190e2f48f6a8c83078c10e463d8b8a157231dc50b0a5d185e2d486139fda17ea002c0d7000a18f22d9c42b037e188427845a789ca3efa29ec62f0c4d149602c812a89ff12cc26084bf12a105961ee816489f7039c14b44cf945e2d34088894689470ec41d789be820f041c251446780d2038472d444d82a63b8a1f5c0e11f150f4622884aa879b145401943758ba60dd21e4c54520e90f0e300860c871f041c25386ce85b7108c25284f085af025403582db05ae07b42e483a300650dee11e825085ff160c30a87670d9a1cac16085af0a750b1e19182bf8c620dfa15ec5bd0b6e170c0f68273043507fe1c484071efa19840a5c6f7079504c60288eae81eb039c04140c18baa141c82b85f6802701ac034801301ea0af40988c5700d6030405783dd088234ea098c2bd002603d40a58131029203541ee803900d60304057806d004a005422081ff1a92358c1e0851b0a561e946a0413180d2004c0358bd1057a04c407a908103fe319421c837b18ba4264034806b00da316c0128015078214ac62c82210f690af641c8013057a01ac034909901ea07fc15f8d6718b10afe035801300d20af409880f503fe0afc84c86030296123c1638c5d00da316c110877d090e42d215ec0f5002607fc035813102960424012801507ba358c3018d3b213a0af424a83be857b004c07a806b07ba07fc15f8131057a0b1c6a642bd802601ac07a83dd00da422c6a441ff80d60e3c1ed83dd1ab5004e07a806f03fe0af41ed88390f6204c407a82bd07b60f740ff88391c5a180c1f5806d1bc2052c0a280130cca0b1c6fd42bd83fe004c0a580f1026203d408480690786050c1e483d1089a140427e8bd305fe330c63a9087057a0f342b742bd80d22f4c15e444d829607fc1e18143179d0af661a8ff905790f4608482bb0793180c84343c383fe004c09880f502960f0c1e883c909350f4608481cc879301a430190810df50f0e00983c3091a) (ReplayFast.packedGroup 6 0x172253bca7715093a7e1958a6a9b57267c4d783291379326e4d08ec11321321664d8c851b56368a74cc5f110753a561538e9485970b2c2e44e85890211d42e44c9b9d0a326a012c0250af13a56154803293430cbc19889a09d23004c3d64ac38502086a542cac306622a12746c4b909762dea742c2270442322a741ccaf1bee39f61128dda88b717c422d82a90b91396e5748edb149d390e09c82dc9c7f3ecc24d4e2b86560c02454c329115138a614689869937371c6d58c9a9c4f0abc7314e2580b604a2710cabb066229f253bc32f065629da70cc16b095d04f609e8faa9c1703f407f85c89b4b158c2f0855c93e711641d241ef9db60cac0f7485b853a0a6c5394855a04e3a2a2f1cda518750f0e1048e72804b142c1e1852f040214b402e857d072a00942128095064a173442489f30c1a18e442a859f017e00cc0b785e320f6172242ac50b0b9a178484285c920fa00ca424c3950fd710941f943c390aa009419285cd0a560f0c5ed86da838304f40e043c38a1615f4212859f004a09dc19282550b9a0f0c3f547ff86561e3a3f5c6391e910096285857d084a025442a820104061fac012852d072a0fcc3ff85ef0b2a421470547ff8a5a0e5421283f313e62122012c50b0afa109442a86130fd6080c100858110b6167c2a283250c6602540128c550ffe0fc470547ff98aa17bc04a8e1907e5009604a802507e2382c00988230ffe2e0c3f84e0b864a00cc705816f1c3b02840ce40258bde02541f980251c330e8426e8e118192028482d4e0b819205ac26c80331c03117c25544dd89ba04f4242485b864a18cc42d4d5582de117c7e64c578bee3a2c6aa4b8386560d6a42ac32504ae09440508f228fd7184c19286330a1615f4212820104061fac296839507e621544f9c425012a16fc22f8033017e42142cf485590aa17b44f949f593ea0cc450249f38b9a27ca3f5c425012a142c3f583f1170616fc22f803300da01bc05f80130b3e315441187dd0fe20cc471f4b8387e2142c2e688550a8627ce2e4907d055d21562128849812a167c05f803302de3f323f5c4250a1617341f9802f07420abc2e485430ad91a7e10489f28c270c94285823d0af21fac30981710d3e0c5c1418621037e3d9a309c5cd0a1608f42bc857d084a0fcc1ca852d064a184c2c8860d0c5a15b2309c6130fd61734285823d0af215f421283f3072a14b4192860d0c0218e2309c613064a18cc418c4871705184e285823d0af215f4212832507e600bc1ca85310c2620c412581a1090e123c7f24831847a142c2bc87eb0b9a15f421283f307420e542968831064a184c3068c57053218bc29881f7004a025412a80a1090e08f419288551091315e1928e6d062605a43ae48558b02315c18b832706b612cc42a4c578be605a4064885b8b2a15b242acbe7149d21262c0823d064a212406481691cda0c5c14c832706b62152424c5fb0e9e3a3c14183130532212425f82b1148921565f38a58906308f419282a51a4a3f6479d83128c27142c11e857d0af210941f980250b020c9441880a104aa0a14309484997ce28e2418c5f30fd6142c11e85790afa109404a83250b9a20c431c8fb89063166406483511c011fae285823d0af215f404a8581064a17347de8dff2096382c0b8869f062e1f9c73584c51eca315c42d88310fd621242ed88549c1708f4285857d0af210946ff8325012a0fcc0128395067e14b418b8169019216543f3856c98af37fc2c083250b9a05c434f83171cd613147b2837518ad0cfe19e833e9c0305a418b4dff864a028414a8254997b2e1465e4dfd865e0d6a6fdc5ed0ab12f965f282b09bf305c42574df5816602c41af4df3896612fc54c4df184ea0d7a6f7c34f1ee537ae5f385af1b95379619783668c27184c2d24de389a63f025c1cb83096612d45bc4b83973a12fc5c14de182b60bda24cc49905e1377e2f685c9079b144c1e64dcb9a16147a6dfc4590a2631926ddcee9087936de374865c9a171c7c6854db5a07a1cea6d7c9d1096a278a624c29b189136b60b0819a9b4b3a0c64a4d959b2a0d9a393c7270b51367e7428d9d9fa60aca6ccc2090a75365e02981289b2b192c3724d93818a110233dc5090cf536062f386249afb116462d4d7788b217226b9c4c500211ff602b819e862b0c643fe83149ae30a342d24d6f974e12fc5c64d6d835233726b3c4b9097628da6b1ca47097e28ea5c5cb8b097212ec5bc4b8b974a12fc5c54d61850208623a3c1390e8d32b600d8031077d2dce6568b73097612c45b84c9d8b9a32725a5cb3b09762d2a6afc4e51f81356e2ed861485ff176c17f4d598536175c1604d558baa299a3c1c0130f05007e048801f1a91354e1558312905f17d441787549aa310d421c8a269a97352c68a4d4d886a168a3c0c7810b91352e25d84b11471352618a831701260aaa6a3c44f18b50aae15582ad0065350625d84b1153134fe1d280329a77044c74f81d29a7318c41a086269a6b174c76f4d31823a0682697c299056134b685386149a573fbc7454d298b06168a5b9cb97096a2dca693caab096a2a6a692c2a5069e0c4a654c10b056d325e3168c968ef30c6c3bc86311951157e2af85fa9a470c9c3244d21a05a211a68fc4bb09622dfa68dc10b038a1b125dbcbb7096a12c45c54bb7976e12ec5c145158bde14542e44d179a2e)))) (q (q (q (ReplayFast.packedGroup 6 0x2134446890a90eb450c651485d90ea21724dcc32b065e29ca473c4b9097a23b243ac875039e071c473487593720714477485d90fa21d40e4885ca287057413c5141820a05e289fc0e90ea53a7e1978e9ea27b2aa45748329164d44ee1ee83d9197131962278c649cf738e473d8e348db302ec05b809501221b6289cc08f0126182412b4d83812a024c6c14d9d853a367289bc5cd209544d637b90aaa2670a9479c5131864a401a897c09301220a94736463d8b8218f2896c159024940ee05d80b9012a024c81d512b830e074a894c09301220c7418b512786360c5a877c5e70a2243ba892c031005e0aba878c50921e1448e891892909722492891c4bd224313045714c5d895e3174254511f963e12f44994275863a090c13a83190372032288ec961097225c26a9cd53096e12cc4924d53924e13045704d099a122bac25e89269a1312dc25889288473342425e84b7165105de18e81770472354a0bbc03302ee352288dc4bb098624a288cc50b005e08f41568fb11eba39b4212817707e5445e04980951eb91e561dd8794a22b08f418e837b2227095c07180a49e67139479942bda0060af42bc50878656421c7684f9597ba3e54616510387ba0f7c88148819102225c0888860a207440c6144f9587ba30a2014c0290126005c0478f9483c3076c0f082b0a22317342e5910f8ade3082886c5af0561442e2e685cb0add32460b88c909e3b3c74855510981ca441e20c8442a20b08f47de5103984e0174759420f83b6097c10746eb8de61baa099c0d902653ace2e685cf1d6544064b0810f121143fe2f782e6a1fb41d42424dfb8ade37ea87dc5110af143e60fd88549b3317746cc50f78a2243d62c8857898f70ca471a8367045e31ea879c5cf1c8d43c60f58560a1df16442ab4f3f80363cfa876c1fb1bd5325e2c885408cf719ec64b50eb886616a274cce9900651c9e3938522a1d317a42778626a0ff0cc42eb8db120123a2a211c42b08463e4a6e6c5e70b2215626d8c20920fd2f4e312858117a5328e6d88ca3191136c66e68225044636c26e6cda9044e3732873c2211925075627b81d4a1cb018406b825d1e4d3e7e0f18f9ea1c7173c30650e1898e429269dc0f1034a34ea86ec33105460c02253c4a70631333e11e83170626171408281990af9062e86e818b199d437e07d80ff095543760c78cce8da338d419486d09bef36e46fb82211bb5436e31890110c4d3d6e7ad859e999f334c0c28cce8317062c6b250cf8076433a86cc03b00ed1afe34d86bea1af00dc04c50d59c16048a869c3230339434621184a520e1433e1138074a19b00dc03b4e27816203142214cf38032389a181c2a3060531760dd8178988b33cc62e8c449c4f00bc1e046f1806200bc71345638de2199a13cc0e90105086628485630a5d07ae0f582790431432e0268128a14f1e3c14690a6a18f09dc7898e52858b018c03282c4a18b135c25542818502087a860c42307e53e460da84091f2142fe2c0835a86870d0c1be50bd87e212a285bc0df08123a5a85acec9060542ce02e8eeca16307dc12c400584be001273cc5db1cf23a1a336c0610cd942be0d983a8a15710341c683caa15303cc0d18166a13b04040cc5099836604da84bc4fd1cb133ce0a4814719e542562858578a10f421c370509181ae01e2847c1fb217142362888fb0a117058436f50878da61b7a841c1111cfd41fe15182c0a0f7058476b4e2d87b638b2836c013101f205c25d880ea0d31df4831c4b9102d415e2f4806f00d6413e22b84e509093eb60a290bc9f1b0a8c19482c09b4b0c747d64bcf8a1201bc0368da48e57141c3b287670ed21ca4395864b179d32ce7d8823d1a05205e00988168ec300fc3b043e182860f824aec6370a051d5e659895c88cf06fc233437b863a0dea396c0d10e591c0606787008013018c004467b8bc219ea099c3df007a01da001c1470eae0f743418133001e000c7c64837906e3b72826c29505260322806c62f201916762f3859d0c4940f6146882ea06f016c1df502d89c2140a7dbcfb70bed409e0858edea0230d241a380c8a01b135c2814d9d9b3a3b427fdc4c71d0d1ed605087b49ff3024404a84ae9d333a5474c4fed8b8e216200fc31f0122024c05b80b91ece007a7eecf51162212fc58e4fcd8656281a62ec149028631727d9c5c50b7a0b82346c68d0ca53e6619181a0911f0cac4474f97895212bc27181bb01912d2e5a584b9097e2cfa22ac45108aa1b3a7c5c1a1033a03ec7f24f8385521b3a7bfcdcf044632927b8d0b70c9135de2f88d769ed7348c3a34f69897626027acc4d31f7d32d665a8a45096a28da7a8c4b31e9f12d45874cf599ea31dc8598c469e9b0a747914f47897e2602229c3b908a611ba79dcf3b1e872bac25a8ad69e7712c425d8ad4907717b441d4f398122024c18c4e8d8c1206826b7ce8d1add3bb604a8eec9e470cac1814f1b934a12fc4d34f1589723c4625d8b0e9e0f0b7c3a382fa94070ca45014f059d2a3c0a700c16f1c013c0e22b904c8db31b64256427184e209dc2bc4d938162364a391c0430e453bfe0db8101027d3bbe0dc86ce9ddb0e5401943a187420fca012c50b00493ba613f821a9083176c4204ed186560da2760c3f11f691f2e3e58c769d7b05ac2554eb782da066a755c013190a1eb2751c5d3201a3a2a542c5ef1d2a) (ReplayFast.packedGroup 6 0xdc61b8837684ff17f470b421f84fe087a7f0ced11dcf3b9c7454fb38a36159a7c2c5830e562f427c1cfef0bed3d9e0848dac9ec7174c2fb87590dce37927abc5071b3139e61a9906e9b6b0b9409f4cfd89d2032427590da89d313a42cb8c3498c33e5c1f780c91897139c75e4c418afa15dc13ec27d0b3d2bde6da85a28d67022c359439da24a0e723f4c05b08da39c409447b188da3892170c2e105c609fc8b147499aea35140a38c8a8daf06e41af463d8c8615e41938fb28c330a8c3a4456380860ecc2b1809a89eb14142d58cfd0af110c61958e8b0e5e1d6427a8430888f0cac1d2872e88631b9c768435d9cf21d943b58e8f0da61b9c1ae8edc874b131427a8fbf02c2421a1aeced10d1e3c8a184d0ed1345041e179849105e103b608386070f6231041ae832303420a0c0df862118c20244215830905b610fc7b18ed9074a0e1407682e920910e960df904c8613173c07d8621037e0a0c21584d30d9e0c3c6258f62820f1ec46208283037e1884630810706c20c347ab85ed0861041e14181bf0c4231841ae8323034203ec19d8eef0f6231040838f571f0a3c0c16984770c79041e14181bf0c4231841ae8323034203ec19d8eef09a6129408387b1188205840488327085616042628f571f0a151480c8299054e34fc223811b0922056401983a50c3208bc82680ed085a1fa41ba8af70dae0c2257bcae909722bda3f4c6d706122b9c25c8af48daf405c36b46199eba0ef2223d0cb087e03b41938d6f0c32111c3f44d3f824211b469f47b18c420d743d883270b0231d23d8c3230f6131d60098c5506b6208a1aec35d1ead10c67c2843086bb0a0c0df862118c20d740b885b30cca10ac18f81a1061e0a942888725189615f2001c407000531ae0d281d298970fcc2478c4a98c306748699038988318840df828308563d947f0809121a63d9a5f2c10b021e24ca4eec29d17c9271e2a382808b37179c26f84a38b36188a1d5c4a30756274a225c1a508950eae4ee84a30756271a251c4a313b92ed631b9054961b0ca41988b0c973710641f94b97881e3f9a594c19d00a6066a0cfc05900aa067a07fc0ff18812bae18e823d2232184c6354ac381f605ea528c05318e9216602980a4909316041ba4837909215f226cc4d91d79059e02180cf030e3f8c0b345d182b244fa241c23d063a095a15ac7291d1e0ad428f44718bee0a3477c424d9b2a29442388d9517362b0c2eb8aab0a82278c2ea8bb5049a174431585f305f620dc42c8483193a3faa41bcd9517362b0c2eb8aab0a822ca423888d3049a278c14685d10c5613bc83786090b5a0a947c18aeb106e25940cd810918c20aca41bc1c5021620da238cd9517362b0c2eb8aab0baa2ed412689e30ba218ac277906f0c1216b42d585fb0e9e1ca4747847114a219e41598bb3021232747c1819b091625940888b9688e32e6c561824d0ba211c43154feba1da2eca126cd95049a278a7d9c22f060109366ca8b9b1586175c555854116520c9c146824c9b2b2e6c561875a97730c940cd4b9b8ba62e6a561c5d315862e6e5dc85d3090e32f25c0cd950b492b0e2ea8591176a121c5cd85d5097e2e023d4c02f003a048a2abc2bd12b6042c52242bd821a043c48042178a960f1a0bfc7a901f60b7410b817f054a0b842f79170842f0b741be8273042e006c00e821b0bde0b847c180c507e5085e19187a906fe181c1be819301f60af416e83231fda3ecc04a806d228617bc10b8a851dda0e6c2968557040a15d412b47a99f660b745618feb057a1ea40628fed20e211bc24d4feb9f6618dc8b9837f0c160c6c22d817e9f7b06ec3674ac3958617bc1708f83854a3e0a15ed15705c217bc2f582bc9587400c7de86cf005a00bc10d8ac3018e3faa15ecfb305ba0df4139900322d20af28abc2dd1fda0a9c15282a90d9e030c0dd9157027945d65618578a2e718dc191837ea2e3400c7de817f02fa00b4061821aa2df144428585649cb303ac72c47438b024252348c28f0e8508ce86e8ed704661a440b3516da1f609442c087e8a23b089c1f1489f847a15f244ed11d098212f45d2488f8b8a16f416f4709881206d43344693911e22741978331113d198e1918380800f102406983f70942059c3498eb50e12198c1f3800701353dd606e8f74a2d7015c77651698b3e10942be516799963fda8a5c03d07be452a8b2c3dd2295458e0f6821aa2c3039c0a980829e6b101c1ec8f34a2bf142c29842cb82aa04fc23a848105953ff61c983c89d5306a47fe455581d63aa22a7c54f0aaa1722848c22521214576728915b893a132a754c2771d51002600483caa2b30f647af50cf81ae433a8abc54b0435455606c866ca2a710141c583e8a2a301a407380c8a29f069c1308668a29b022c1338ec68d5b1ab40eb514b81b201e28a4c415079d40662a1901899970c9405081a08317062c6654a83956a2ce41948afa916f22dc5418331158122de197832b14e922a623e84730b91227644788a9116d223e447889ca28f38e455a4ecd81aa3b32448c31d1121213642688d08cdf1734337514580ae17342e791448257016c0955145872a0f128a1d0031ffe095a759c2fb10b139b62e582f3184136e602b8eb29af73a940048c83801e0f2a24ccdb91bb6088c65742cf89320b3a448ce6d03720c4a447c88f112122366bd8c82909b)) (q (ReplayFast.packedGroup 6 0x70c0e5c4c1115e286c55d8b250216307a0e1c4c1164d062624780c282e7030c247831d090e3d640b084f3064a439424e81730312070c0e583a5109a1e448a941cb821a042c1228a4e838710c40e19153021e1e444b1418982e6030c247831d064a3d647c3816109e6439424e81890862111c0e1c90b11ee1e643cb8e8b065609247f0875906b6105c0e181cb0dce02ac1318ef4888f0c7419290e501863d640b0848f02e63e1c243818909a6182c2238963097e2562223ce8b1a6a1e443a785b105320a6c49289210e2e119448683af0be23c0c3b8892a886321cc42f879110c506262438f5902c206241d284c111a21e4445243a5898222120c4c487031209142608a4e848b07147f0911e8313071424384d308ae13042618b7b1d163f843628d350eb229bc14c86e70be23eac1b49047064e153a0b9c3251a7a0c740618487091e3d647c384d30642439422b8173031217c47d5904705f6091210bc217220204340858a4c848b049c7c390d3228202c40dc82dd0aa61e4c0418cf5042d0626093835905ea29dc68c8189042f233c4388111111506267c38d4e81870c8418e83251a7a030c2f88447048a1ce40c48217097a10c466c890c842f062439c8321063a0c9469e80c30be2111c122821720f612f448741898e720c8418e83251a7a030c2f88447048a17b41d2818916662afc3b78a80874b1ce4190831d064a34f406185f1088e09142f688e68313062446289288313216c4dc818914e6346c24588a683130e9476e8d9d0d82062485a43a583220634843435d94062852122d0e5048a0d7452f8971166a2acc68d917686bb339c678849d097a0d741d2892c888f34f4190831d064a22c48728973121212f444e84b9124a111c4994909897a450a473ca5d141e1dbc4ff48b1863a0c944589121125122c606185f1063a34f419290e50bda25cc45884c112e223164b7891920fe23ba458c0c30be234f418e832521ca17b44b98ba517462a8c83f89da81871ce406188b086bb24b4484835d123922c61928d3d19bd085e25e891e8187085c0618321064a335a10bc0c30ba60c8418e8325126e2afc50f829d204e22c424590e68187115c06184ab098a0c8418e832521ca085c5e48217063a0c9421884bd11ed085e18e8325042e12f4462421788ae030c25584c504920c74192911b15ad030e0b080c3098a085c39c85d306420c7419288e7097a13042618c0712ee2afc58f829d0916409c4584c0786420c7419290e51793301c865497792ee2b5a473c8e7120624a449b8977a0863bc47a648e7897624c425c88c511ee23fc80c848b10bd231625d844712451ce618e832521ca333210bc325063a34f48728217048b25dc25e8bc8842f0c7419281611a7a0c8444e848b048a33dc676832b0dbe421c36a8e771dba0644677897082e725dc2608bb0818705cc22b84a9064a0c747c38485073610840b0832121ca182c82380c30e7214fc1e48217053223142fd874f0da6239c64e8fa9045e15e264ed11b15ae12f449148e78da6455c8b18a0f1e46287a462cd3d064a0c84640889c848b2bd425e892c81870c9418e8f87208e05cc22b84a9090a0e6c0378d3d064243947fc860b0a223c140618245198643ec2c08ccd19be341c1ad40c39a7a05cc18e83250c16115c7c38485208e144445491410372327405880c305320c8487288e70592154c87d822f199a3e1c0b091790916020c8bd8109118a33d48be917f8976236a8bece8b0e9e446c3698306a2f7337c2e98edf198945e66838e0891cf0b7417d82970916057465188e713a212fc4ed515993ae27b625d89eca28724248b1890aa1a7182c8a14217873610847c382170e72434c16e417388ae0c9418e8f87090a0c843059159018602c40b990470a2222a4157801b20023974052901aa2ef122c46d517186520c0a8b1c4bd11ee10c447c515988ae12a4192831d1f0e121430591410b9214441e34d3d891a0c9469e51238b06353269ec489191d341e89190e6974f341c7d68d3c92e725cc4b184bd174d25ce26084b912e5448e1959122a2af242c25e8a60a23f130450550e7a23e130425c8936a14f0cac8534c9d88ae12a4192831d1f7e3e1c7d5839b00de3fe48738c9d2192080c74a50e788ae12a4192831d1f7e3e1c1e38faa8f231e447a6454f8c16153c17350e588ae182c30484e51e66439c872507b8bb60cc439785f9098a1d3c7df86d320f5454e8a98925021e218a8a9c111021622921aec32905460d7435e51438a9e0b8a6a7cd191b0a050c6a748c599ea220c46288c9118e228c87c8878a27f33cc237512b9482042c4ab426784d6099c6e250e78ae212a2872c45709ca169c2f4862718b6434e0dc9140a19b2a0c82350cb941e287c8218a60a153389c0bc4a8388f63e1c7df48b7916e2a0a81cc4e51e66169c2f48f870b22411a08fc117023e00ca2fec1a30bf940660e78fe098cb173c6324ccf863a333a80bc22721cd3b360d28ecc9fdf022c87247b586461ed2786c40d1e193fb61fa91529fd7101c8ac4d9589e636527f3c1590ea537362888dcc9fc70334866402b830a42a200fc02b003d166e317859a830306dc0c04f9781ca3e820ffc3d903fd3a2622b8f96803f005c00f44dd8be213720bac4eb02e914561538514905720ac1d44e1780b23a222fec0cf22550dde02b83950781) (ReplayFast.packedGroup 6 0xeca008c0111d21004e31b83230709004662a833b002600440a08021002a0bdc09488d28027004c243880e80230cec0118013002201bc035844f1f5613140368327068a1cbc411406d8676004c2f882ed0fe201ac011806f090e205c2278fab00da0b7417385c50f160f0c82b84b110250f0e26280131046212442a90f903ee20643a5852e8047004c0a0877d0be20bb43f8849b00463dcc411878b0ba602fe0878ec28047004c0088327068a208c39784c5017e008a19dc783091e41a4245878285db0044036806b054a0cec17342cf84422f5a150c2f706f902fe037806b18f102be318860c80d3173c79840238966204a008c01100463bac03680691d2202fc05782970542008c0088c5100d60a3417d888d10a63112150c0230f050a7e0b09170849b101c1e541cb89a6411a02fc7291d1e443433c4023849a004c628806f00da01ac3d6878b004607ec40c805f0bde14242b0828d0b02072c19390ff054a1fc419588cb1045072e5c08c5080bf004412682ed18aa004c3d6878b004615b400981fb103207dc628806d00d601a480b852f219217142de881d05ce17546914023802209343c582ed18aa004c3d682b9059e0f0c40e90510baa1d3c3aa87291d1e1c841588edb0b5e0a6414f82a10fe230fc4118023039614e402f853a839716042ce405f802630fc40e806d0a6e31d419387468047004c3d6878b0ee601bc036806b00d2017c00a8023103208142908dc1191236a46a1803d0712072c31f867f21310f0e00985ef210a43b440c42cf98a20044126878b05da315400987ad0ada0a342f78be700da01ac14c85ad1ee10936009824d104223dc05f80af00da01a43d682cf052e328a167c0130fba23dc3c5829b0f5a314400a802303ee081464a8bcf0d82207436585dd04120f0c1608823064e177c3168775059e35ca47bc6030021239e3178d80849b093400848d18352074a0e5c53706e900464698021002a00443be88e702510046628878b002231540098487091642840e588d10fb9072e036806b03960b72468ce390eb21b9c361836d03ee0a1446848e7891e418a469c06b00d2057c67a878291a301b40348eaa90a7122484d4011817e02bc14b8c51092212343c1881721020044262908910a642ea465c06f00da1444462c59118392126037806d109230ca11fc5c710d208fc18c47fd80b61ff2458c23d1f960c5c2dd85c5054a06fc306875d1f6105960b28cc71c5a38ba0b2c165227632fa457c2a3053a27fa33dc5910cf5229e28781e30a5d22761948db1201241421b0c357186a0d82445c4bf168900266bd800b001121ce1c48872910f35dc74c487380ce1054762486d805e0662435c5c910d3117c22e803290c7013c102485f913e10947d8485b80aa0812426c4bb19a91a36015868d00711e5e28c823b0af11e4e18e823d04a91d8e04487628f2306e41869140800b0f7400245218a0e07ec290477186821dbe18d83128eaf130c25f89408aff31fc26084bf12ad0c561ac82ab062901d605d83ef095a12bc7b285c30afd00e601c80d5029201d239cc08b04ba3b1a38bc0eb08891b167868f192155167611e90948a9f07ec69085fe847317ac26b853c82c70d4c2ce40c3864a030c0b182391a7a345a232c2711eed08e62328239025e153a35fc4350b511a3e2d690a28bf33a7c56845b18b223e4a232c3250186058c689423982c6030c1928d1302c6030c190832508ca08e226dc56d0c7511960b184650916030c19287568313034c0c444658a9e119406183250c1216c42fc868f203212c448b894312d617ec2f8875520be192c26d468f864a17e42d880c3096221aa2fcc4bd0b63058c06183250b62234c25b886c8b63058c19280c30216259425a89528aaf248408588a08a9f030c18e83250a9d119618e832508ca030c2a7c1631a1111960b180c3064a0c84232823889b70c9c5e9446585460ca471c87a320161d3c3ac8143034a0f8436986e70d020c0c1b38699030a1a3c06d8f6e888f2a94260891a88630a3477a43a59dce0da215ec567194509362f982f282c7123c0b1424981b60a4435f81d6848b39c40954217819a407a0c4c3f7080a05320b9c53f1c99058e0618325063a123424381730312058c0e18245042e21ac2598868848b25a42598960842f354c2e985f90e9e3a3c76e87910492127c2ab4163831205cc246848701860c9418e8163042e221c2598884842f071410b824509662832122c1c5096e3f8452b4217949a3f84505416382c607140858d9d1aa5058e12282170222454c3c881631195091626088cf183e22920c4c173090e1234061831d0c12062412284c1049a0c9c7b984b7173d093612688cb119e22940b186df17c21b52126c1c50216093425b8b9c849b0da437086e31d1e1d447e442458982293c52688850bd2136c31381c503970c9c82e4189890e030c19281890387240425988fe83131234192848701860c740c4895b096a253a0c4c4f3096625a44358927049a0af47614173890e12340618325063a0c840c48173090e18240e184c1163a22bc5938abb021617a426d8627053a058c76e83271d95070e24381c283130c84192831d0311070e50e84b3143506260e58173926a12cc49940c3864a0c741908d3d21ca030c24381730312070c49e893b123e23e4432829d17ca34d20e1c48721ca))) (q (q (ReplayFast.packedGroup 6 0x175c4a68a351dbe12f40858b65092a2302180c2c300422a544fb8911183e2584085849511250b0e5358a070bae0a6c76f8957092a155a0d5c183004206ac18083090b1217e4119c3310546175c4b490290e5e1d3c3a6858b0da61b2c86e8ed705860b040d780f703be08ca2fcca3521da272a2c4c96f1529127e25d8a8c86130c8c0108b6b151e28bc198864f1ece307a180c309159906ae0c180210bf21eb44b4874f0e9a1b4c36585890f16175c151830306020b0c160816104ca06ac07b81df0fe608ce3978303093e08ca3f9c5d7146a3b7c0848bb88f1725a43a786d3152a27dc60f878b0dbd16264b4874d0d9638ec2fc87f314d6281c5688ab706b6175c6f58d590e5e1e3c3d186490b1235b23bec4c716bd1d1e31b86628893112430cc88b16a104460888ede889311243ab43858c6e0e12224c80f0042060c2248b53169a2a2451483311d16193c6f58c1f20521cbc3a781af093e07e4079858b0da608ca224c80f0efa25cc3a3896b0662174c74584bf0e5e1d3c3a684c50da61b2c76b90dd02c212ac22486190a0e289c87c86a91ab125ce3be880f12d625be4fb90f9132525ae01084bf168d203e56384bf15891d5e4078757167525a62fb8e8b0bae2a5249fc5930b2a03222fcc5f9127e29e2225c03b089524fe2fc8b0d156d24f62c9907308423e4a2fcc5f906523a7c54a47758b9e39122ffc5ff139104be25a893e80430084244812f127a25a44b58775097a2d8a3bac4bd0ee925ae4a588fb21da23a24b4c94712c712f45af4961922212f45464957924212f45654945928a130c25e8b3e928b251425d893e90271394409494f8bce258a4a0ce1b19d6387c0ff8e12894705a446542f589da032216bc2d707ee0fd467242d79c1a0ffc67441ed8bd213b4251412f825e0c8c0f6802085970c8c0f6c5cf015d06e61a38822825f00842448021091600840978487160a12ec57f412f825e0c7c0dc823d1a4906e60978d5f127a10fc0dc82f5025e24dc18f8183176e43b46f585fb03ee07f43a78e8f03da175c73f8109129e120c1e1837b1dc615941428caf1aae387c61e84f9089507b66a08a8c83730084243829c829f1bc41e0412f825e1224010412fa2620084227893d0042053c0f681b90212139409741b98b9e11bc1d384e5128213942f48961064a14440dc85c883db24f449b41b9833606ec2728fde825f24cc0978bb6829f255c49e89370042113c0dc81ed1f1225ac7008f890042113c75e85cf021204840a7891d05320b2c5a284bb16c50b2e2fd874f1d1e0acc14eca2d0976289a0a7c021089e17ac2e7829d208e07dc16b8969029e0b2c2b8862a92d70c942378377034107b622785eb0b9e24cc5db812f021211bc1d389610b22144422d81ec825f04bc79d496181822d842588b58926f2d7c25d8b40853b24dc6f58acf16da0a7485c41b98372255e24580208f5b2b345b48b07151e1eb451741b9804217a422781b883db18ac3118eef0c12066a0dcc0210b9e06e408c812112ae00cc0f6892b05ea04242b7896092d304242b28961a09212644d1897f025e27224abc5cf1073449440c41b98042173c23785e90de220e406185e9129e255c4b085e90372258e2c8862a837306e477b835692c317a487e83d71f46031c06283569073397441c4957890a253e77f819a92832d6c2588b62927b121c0104937946632845184933944e12d4515492d8a063c7c06441b98372066a16ec4d705b908fe0fb88468023004411f486b802221aa434c01110d1221e00888869257004470b411f8022047a03ac01100e90c560088314925300446304925802233f248fc0111a7d03fe00880fe879b00441e6491d8022377a487c0111d7d2436008916a9213004485945558022155213ac01104e905de008817691f3004454248f780223f1a469c01121b5232e008904c91630044808488d80223a22429c0111dd90cfe008833e9093004474a482380223842155c011055520860088d48903b004479240c980220322019c01100651dce0088e3680432d2c24680210ee5206628b8d7c80430084407481788c63ec2010c0211abe205a30ec61d1f61205e25984bf1679204e2f490cc901f130425f893e8fe33eec19d44ad9d7612b23eec01112ba15540094021804212345a54775945a43b44e240218f061d1c0108b4b16762d443ab84d70bf61d3c3aa83250e52192c3a58b4f21860ff42d18f310b0216d419d402196961d1c26b87830eea222c26084bf127e289c0108a870bd614f419283270bf604bc3a781090da6422c0cd40218bae17dc3aa864b0e9600845a147ad8652175c14e8edf0c9e1e2e084816117711e0e5a6877d897e2d023bac775158e123425c8aca8eeb2b3456783098612281a31ec5910c791dce5a68b51145243b44e0474b8c5e30e42c08c370a051d1e3a38b3d09662cea3a3c4b5097e2d223a1c4c3096e2cf233cc31d116119962e282a50cca15e231fc23d1a06227a2efc01110d242f401945bd89ae170c2de84a90ae20cea2a8c31f1f9d14e623185c88a430ab40914463802215421e1c59121190cee26b8fda85db08bc3a142dd9a7216fc3bc84a8858f17a47df8eff208d01be2c8905280db0d14163406b859a07aa011c0110f2608f444f857b0b8a22442aa4011a0da123400840218a0e41443a787290c32118c86140158712) (ReplayFast.packedGroup 6 0xb8a3efc8f70fbd1c7638e85f6926b12ec25a84c312c9240648084c3158d249e49a84c3096a249a49acad5096e248a498c935162212dc49841c38386130425b8a44963f17ac19d4b1396260ec458f496b9be625aa5a3cd411a4d2d0e049808f20252d06049808f04ad2cfe0258c8a967707dc36141118536044249ac4c3096a24d2599cb33097212fc5894b339e222c7a194c3291dc12cc60258f8104b12c3625d8ad2920323f425a8900923f179c48f85c8961308bc86e4b0783f63252582c0c320652bfe2848c6495a310cc14e4a03949e12fc521474b89ae1d2a4a9cee3209206824a8cf471305245e7ac849a9117222c53042f589de0bd2489c3db195d23665018913096a245a3bdcc990ef521be4a989508eff21bc46c877f16612b3e1908e1c913b175444e4acd8bb23e12517c0cd21ad075606e81d480070354001491f8b8228ba31fc31d0c7d1f6e31787da88d311a448f4837906e15e2565c0611d0109d604782749253115c494496d81b6453a0d7c1a91ee9001e0d7800690eb21d46fb41d5835207520bbd12902ed21be49c886f039e25b23bdc77b12052b1e25b8a38958b384c70d83d91c3d2ade68f8d10945f171c51790c49567016c1e2446b8b92398c235903695470cbc7044aa1875e0eb45694a9b823a2ee2342c68513b612ec4e64993930212d44c2496792ce130c4c949538962254a548ca9111fe12fc47e4a918982130c51b495f883a107c1b049559db6325453a478b996e2dd425a8b988e1325543c5431b86361c245c3478b8f16257a547c9190d863312546cd671ac52a1654f84bf15512a065c884bf175529de53b8a9b097e2a8a53bc4bb09722a5a422c6c108ae38044224919923212f42618a9a91d731f426084bf1261213642689d1097a23aa4aac4c1097e255248cc9130976246252bc3251d6d203e4078250809317cc0244a31944e130c47d4a2f89ae1e4429e4a03898612dc54c49b9889e12a4257866d09ce45024b3c967096a25524c9c4b716fd25de57884bb15b125ce2e9861492df12fc513496b954212d454b49698bae0a6c81a49639cfe21040a18c4e92c30c94819421ba006086a4abc05500b206824a3c4e5208d250e31b8e4491db21a425447ad8f5a2e2425f8ba284e709cc4e684c311d909ce26084bf11d5086e10d827304a1223e0598f6c86df0dbc7a2445b8b9a142c22d41bf837e13c2445ca0f0656287a40dd00322e9205610d888e901f323412a47f387761f7e42487248a673b5483b85328fb717ac1aa84e10c4d1eb625c84bb16ed1e7680082508f17130c5ba477d864634c23a1c44f09091c2625f8ba08d83115c625469188ae139c09e4685897212fc4e8466d8b9e11442e445ff897629822fcc5cf0ee623e21a9c353019116560298258869b0d2c1a680c88b13030c12b45578216071468044cf84a2216c12a4449897e275a1d2d01d08561502036c2e900d90cf676d8fd31de90cd626a83ef09510c6e25d84b916e90c261308708860703e4171428f863a32ca0fcc459123904be51484b31455020e3a1812f128501260248021051e25a40c681f90eaa192c4a286372096020c18d908d0b0216941ad8285064e0e02041c23d063616ec2db831310be3ec419e859e809306340fc828f061200844b483630eaa192c1818083074a159421f80491695020e810831b047a2ed46ff85bb0b6e0c4c42f833e809325a411e8dff0916020c17b8caf1bd2387c045804916c210d45a1404981b21d3471d87550e421d3c3948bd10b06141c42390c30f1e10246cc8049066a0ccc33643a5909e0e92181c2fd0fb61f7c18185a506b60dd42d1826101be3e421d2c23d211a37fc1d24309851e06340fc8a2f004225a4547829b0ba63b7c1848947099e121c4b14309903608f46ff830916ce42341d2c5930b2a0cfc0648169224d0c263a68e3b0eaa192c5e88d29098a10b4351895d0efa2d5a147c0210bf22daa0fcc18d089207e41478e8b0e9e3a3c184892f142e420c8158b01115612f424a8b0486133a2c3ac86e70e9a1b2c71d874f1d1e0cbc61d86bd190e0e941b38581082e17fc0d486c31cfe35640c8879d19b90a3e010894d146a0a6c260830916a507e62c4855703061124010818d0d0a07e458184b515fd07e6745874d1c761af461d84170b020cbc36585d7190e17fc361828f108219246ac90ed03f220540d986908d0b05c418f8e8b0d0a1b04193823d062d1b06745874d1c760d6c3c78581211a2c22342c74d1c7605c400f831f0d7a13147d38b2900210a3e745874d1c760cbc7fd86cb0e9e3a3c2eb8deb0c9239fc42083a503fa0a3c259864f828634ea2ffd08d146116262ab8449031a2c1c1978589169a17fc5ab8685098a1cba2ffc18d0b122d34258848716bd162625c84b316be378c5ab4557889200840c689690e9e3a3c51a8e7f02122d1c25a8f9d16b91126224891109862a1a224c021152a063422485570d0a131418183748aaf2a2c25a8a8688932a2425f8a86860716042c1908d15210c0624a82f685870fc42bb4233897a08ca0c6c449031a2da4549802116de28cc56782c316b606ac36085fe83570cc471d8ec91d0e13140d58302858712c4119c48716c506ae0b083d0831b06ac224802105860c04151830906621cbc26289690e9e1b4c181816107a23a3c1518233096e06341598a2a8613)) (q (ReplayFast.packedGroup 6 0x2be1a282be802310e418a85cd0be6445c8af850b07720eec23c8325002239ac0578c53006611b43c0401188720c54008847921e617cc31c86ff168d11e6243831488d7142c63088c4862b004453b801112d610e42e68943064a3cc4012822f222e457c18a801108d626444c78979184a267a0d5c03308da295a008c1ab087211e487985f30c76164c0088c7d0c711e066a38105033511e621c81ab0be6164c00880afa2be43cc2858639180e2d9c05741ab8b2606ac34240af89ca17a42458844802310e400883230b9a02ba008c0110b2606ac5f040118872164c0d580110bae17dc3a786d308f2150c8ac44799356117625d89a480231734191850b22be445c0b8845d0ffa0aac0088fa708f217222c9c5cd08720c9479885d70bea06ac0c18e4f004a457c309822f0b260a6c1ac84f30be60bcc4de8b31134236cc6528ea3089636122c9c97d1cf625ea2a1d02905db0bb486e431592860c7c0b8845d1e621ff4410801109b20c520d5c1ab0872164c2f984390356150c31d856d222e43cc2f38c070c71164e31d85f322be15b428583bb0772445c1928593006641f463245438b9a250c2a143e383da30e20d5c1ab0be610e45b985cd07c51bfe19290332272179e36085e6835710e430985d7064a40cc2fb846b0e9e3a3c0d585f30dfe1e0467c8bb88f0344e40b585e78f6a0c942f346ff8a16457c2e68c450c71179e2718929119608dc128446b887217342f983e3a0960f8a0d5c4390be618ec0d5846b0ada150c8798639180e30da2a1c63b22be15b41dd83b90a162d6488b848b0bce2e641388297064a31a40508f61006511ae0d58a8d0be610e41f1c2f30a1618ec5ac915f0b9a0c943098b311e6215b47388cad055e3214012827104860a5c0d0846b20ce150c7c941ab8bae10e42e689430f02291c3ba85f70e9a18c421f863b16b20f8c53086131a9606ac50743e38eaa1bfc8af83a709760f8c5134a47946e12ec5234781887217344a18461151910e621c91370f0130764fc84c311e9179e2cd85910bce16c419d9070887310e46474b9985ee41dc6424b8d8986239248cc0e704b110e624389190bf61d5437f8781064217cc62683bb173207ac1d38487087e30745c6894507c710e41f18617044e08946d34b8d993a17ec3a786d30f020c842f98c4d07762e64243822f0b9a08f456b90dd1cd62e3264ec4871232121c4a285f3193a31342fd874f0eaa1bfc74783a7183a175c64a8433223a20ba64ec48719893076243884c9263130c471424984c20d94124459384761e5c7ae859307e51e068af8c890c76142c2e685f31262115c60e8cad1ce20abc3c04c1d818617cc60e90e3090e18e264cce051c0e0f746524931a2be32242858837045e17ec3a786d3126130768af8c1d1913445463fc0570905307663f8c1d22be142c2e68c45995a39c41578354983b31fc6448c0788a2142c3ca85cd188a16446038c1d04760b0c08285a69913142c3ca9115102631fe31d85f318fb15b461bc50b186d31e6245907698ef36cc6e782211bd924c649888d898eb18ec2f9856c98d308ec0124c618a8a39447da4c5f8142028c49f82c2937b1d64373874f0da6267c4d78c7b137931567bf8db2905706cc4154c53847620da628c8f710d5312e049808f015a02e480d4c458b2242522bdc3c720ea15ea61fc5111bf5107620f841d0c51307628885911b9a398460e4c3d912205ea2ccc5990b2e032261cc2f511a52f865f08dae986f179c2c88c070b6230d67288560980f16445f3c1eb21f5217642e8d90923f11442de891e97cb08745ac88a697c312c425d89ce97af0d240bc4bd38b220b0a1abc62f0b2243ec03788e7046e0d5a1aac45718b5070606482f506aa07025b5cb6b00412f3e2e1851717930f0423744e1889e44fa1abc4e106ad2ed62bc857b0a2e0fca275c4eb1d792d7e88a80530905230e4618b5e974f00ec8b24931924e38d449842c3969a024c23182c300652e962f884d31eb23e1c8234b358a0e14ea571c5a709ca1e444a74abf897e2a724b8cabf09722aea49dc4bf15c5073e59a893b039e25c249dc8b5166a24ea5d1c871097a236a5d0c4d901910496236812496cf0f1c79b8576839307244384b6196ce2d846294ab381460682092c125156515ce28c8572973f3bfc23d83d0973b2e74198832f15712e76536832b14f515ce231857301262d325becc7716fa361a5b6c4d30bbd11760b8845d07e212ba3c3c0c718bd116622c87868b3f02cc05a859e8ae7118c2b980b916d92e668898250971344f4710832b065e29ba21ace3308692cd60e381c51669072646d81c911692df61ed8d88896f12dc25e8b7c948b291463b4b81805e0fc462e4b75a076221a5b6c517169a397c2cf44e387de138a5b2c84f16c92dae2b28b1096970ef45a54b698bda0f342b0400781e6001a29fc53f11512d9e5d38149028e33ea5b2c51103f320ec0fc8032968b14446324435968a10d45b14b619f5a31a2474c4c311d12d7e45c84351175230e21c843311852d660f589c721292d5e6458dd307ba375a5a9d1690af12d3e5a68e5322d2145c72f4b4d8af215ec04a8462969705940c64a45948a3632092c02f003a04925a4c0d503ad2b1e70f8caf07be384a13fc27f158e35ac6554b11995e387c1ee8e1a958f34341ec8ca6948b0f7c6c349659dd2) (ReplayFast.packedGroup 6 0x232a0f6c15f0c6200441698561090a055487983730be6159c610894316e505560af82d30ac21ed41918631205e22c40f6848502be15841a0801105a60d242f98567043e0554180844b08ab37dc5f0444b85ee1df408e8a9b01463bbc22a802f17910c06180801282ab12142f9801102be0b4c2b08323205e1ed44588567043e2dcc0c184f30026137c17b895d02aa21d40ae83bd075636f46ae8cb90896366a2f3c7b51cd640542da89248ac3057c16986310cc60a5432185910f6e43a42cc448582be18c479942d385a6121226ec1fb0d850b4e169848704e50b4e169848709b90b4e00884870e110ad611e8ccf0d110a5e2e78d4684eb16443ad417f8b22239a0afc17f0022057c15a8bc5052e09d215ac48702be11240bf90ed090e057c0088a80852f43b44f64275a1da275a0afc27502be0b4c74587550c961d3c0bf8321052e43cc89c85610f0212ec15a90f90bce2f8215ad0f322721ca44d281fb1942148c15a85f915b51e060bf82750ac20b4c14b90f32272057c74587550c961d3c19088150f0243e425a85e713c51e0687991390e5226ac0fd8523056a1f042fcc3a7021245b4237823b15661dca2b0c2d3052e43cc89c815f002215845c385e71a3d158625d82d3052e43cc89c815f002212d42f38bb2852f09d40af817f052e17e42b084b9102917e625d84bf21da276a14bc15f052d09d613a82d2852f004418d427586f6120c3da808f0146128c19f885f0b8a118c0b68fca82bf1fcc008817f04ea17e416985d302be0a5c2b08781134a02fc43c47819d161d3c87c81fb0f02228a14bd04b0b721ed425f829705261f7c4264297a0963a2c3a786d3064217cc3a3883704a20c9c14b822f1ea6269a2fcc27505a605fc008904b0f6a16e42fc82930f161f7e8108335174117e68258e8b0e9e1b4c19085f30e8e20dc1288327052e08bc2fc415f85a6412c2db87b50c6e00442f9815f0fbe21142be85790b0210941ba84c51ce909d613a82d2909b43b425a89d884eb408482585bb0b6e09d240acad721f227422ffc23d222a32245af8019003a3f443e285c5187a3f2a169c2d3090b12142ff47c5913e217c1f945ff802233422fccf5313590b4e3f9817f05a60044384456195a643e44e642d3a1da09ca15ec5d7155105fe0bf8a430bfe05fc52184bf090e293a0afc32102be20da13ac7b506f6120c42f8275094505fe42688211d161d5432585d30642004416987c5151a173c15e828506e23e0c25185810b0628240bf8a3f102a45b215ec821109a0b4c5468a3b0f8a26043da8e8b0e9a38ec19080110be60dec1288259141208dc11d80a30ee6205415e85610b0215d449f90e11c3228e22b0c5cf0ee614442fc8fd9005e17bc7c982c31ca20fb42b080c905920d0a40ac9810be627e40f5907f205228fc2c08c3e85a721344108011151a0b4c142886e82ff173c1b884a306f20a4c190879702fe090c2bc90fb102905fe3be819d034203ec0908463058615dc0c0817e90df174c568882e894708f431f9127051e109425142d3a1e644e474587550c960c841bd825104b208ec05188c505a616048208d4d14590b4e25d87730b9e17cc4c382bd0a6a14442f7886f0b920b24169837c857b400c2b382bd1bee0ba477142bda0060af2462c1eb118a16042c184bb10dd231674587550c9635341ad8a0f066227fa437c5f3187e2972426c8210022213424388c4909b208481085d3064200444c0904b109a16dc14b82851f0620bc2c08583085a15e44378a3e918b40842e98321209616dc42684bf13060a5c1428f83105e16042c1842d0af2292c437c95d0486108c0ce81bb11950a5e2f987df0642004c3a38259059a3b8c2b78296909b412c2db8e8b0eaa192c19085f3106e0a4c422916d16a5211619082431f32067476c8de122e520de19080130e8e094417b8ed91f5d20866628a910fe7173c82547df85d2443a37fc6ff14851216242884c876328fc1d88a4a889311244f04781821e0ad237fc4c312151b061d88e4089bb43b454844d58976274a25bc5831ead12168768cc4872f0c6c8768a8c852f2ffc604822317b901b60b2815d15890046008806d18ea0a5c28487950a620ee4625884915fd0a5e63a806d072e14242988e710b2243d42d89031072a207c81b80c3052e09647899070852f030c22b84e504b2253c2559167052d0e5e0368c750a1214c47388c4b0a5e004425b8e2509aa12145b9832518c20684051881f01420e5c7da84dd127d121663a85090a6201b426a8485196a20dc1178cbd1fba309449344d598ea14242988e71096e3894656806d1896030c26a86c10b27317c0d044d598ea14242988e71096e17cc036848509aa09c414b80b102f2245a26ac4570186096440f8c5c896f123c03685f30c722c12242cc750a1214c400885ef0b9a0a9463f8f7a88f3408c22888f88873214c476438582760b8218ac4d507de3f0a15fd11722be116c10a4245896e21ba10ac3bb07721f7a0fcc121034106fe0fc80330b8e0f54242415f85d20e12036c011222e457c285806d07721fca07fc21516a501b689b915f222e18ec00885f3057e0c84598856d048a179c6308e71195a445c24d813900da057c02d80ff10a638fc7da8423037e151c7214245802217cc8af832116620afc89b8245093604e40af42bf802217cc17491370935))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c43a086550ad22b2c01c81410e9213e4687813b0f6115a60748c8b01d6371c0568e7d190a14ac02e83c1005e2da42b445dd81d6371c13180e91916039466d8037010e35d406580b5015a30141c98e6708ee11fc2398dd91a8a1d2420b81a9159602f464280ef1cba2042297cc8b1bae2d5c1ef8e4d1ba113e66ba8c8b0e9205247958d0e8973229c6b042c3803a00bc01890fb0aee0b0c0f58e51186512be5f4860c872f16047c1431b8bba0cbc2c18d2c82df05bc3f38b8b095e1d3c747831b09722a3448b8eda86372dcc6478c9100da184c18d416f991e2dcc22584b902de12bc1cb874e895f17ec5c543979d1e2e2c5468edb03ee00441cb444b82e208f435142ffa1da26aa0cfc61709f23bca0b7cb73191e0c942e5816f0c5a18320b7c685191e35bc476831b02de29dc0cf8bdb0f5a082417f861312e1067e476831b191e2584257819f0732112a257c16f11da0c6c6478961095e067e0cf83be895f17042e385cb072a37e4378416f91da0c6c64789610db2184c25c816f0b8e1714154819f0a5e12bc546452f991e2584300852c895f21ac647896110a612bc0b0852f03ee1e941178f5c8a5f1804297419f8146080c49d416f8b9617944358961033e05bc3fe8c51014624ee8af805b1d1921ae656850e8ffb08041018c50833f179419285cb0ffa08040cf850b10d51ff62e585e50ffa3dec8af47fd864a1ff48af48ed8d0a23b46b78c8f064a2a340fd8b33067a12e40b882a5047a0c6225cc4b912762b5a25cc4b9161923b66b7868514ee2a340fd8b0711da1b1c38f85231e2a2c4a4b8c331065e25c2331c32504b20944051866290431d4471c480f805e33cc7e883f286930d2487442e590920b923bcc271101d1a8e33c86a28c7f0c8411e828f0c7e333c3bc84250b3e394c407477197261dc441049bd8b9a250a3b8c4870ee1269e21f84930779268606a8f3c930714ac1de4467894a43021c5c38b07f22e5c6db809a81db119c07643cf9ebe0f3c70a85371ba1253e12181a0928f142c44349358c2632248af492985360cbc6cf491f8c5a43ca48bc1f702a9242e0fb8010920f0c9c37548ff823a1f1247ec1fb067923b61468cba91cf0c7411e8c6c918b3f3450b48758406080401946ef8b923974082890880f7035403d43b580ce02342068ec6856b097c1108d0485230ffc1ec82b4838b036c79681c505210ad633086ef0dee0e2479a83b50a6a3eca0f2c31d0c620d040f282b490df3f2c2e2889e867b0a3419e45618b5e158427a471781861c5c12c481b87fe395479a40d181a21ce207fd00301fe206a399ce0b1fc9101620283f50e65215e1868fde882719f43798413190608d2426c03d00ee04cc06a8d78908b2e4454e832f16291a9664d8daa8503031c789421f843e0a0435245579616252c45f855714650c0e3d4812310920c0a213c42b084d20de6e984131bb11ace0ef82650d650e162f88849070a00ca287c50f040214c23b9c5c30f2a1dca410c4bf175920562858b529023017401947df8ad6395c24c47dd84e22d3a3dac7b504b102be19080ae85b311d416c477d82421ff42374771978e12ec5c9476d875e28da375c2a51b490d3e152834f1b49091649a82448d831bac00a4663847607b21cbc3970d0914161d783ad161d128e74786d30dbd07b670081ec866b16fc19a43b1823a24aa0f2c4a30f2501b6234806d059601b4234851b02aa0c8c4ab820503ce07943b881f70a3617ec3a787291d1e0ec476d8523154200821d8c523108e43dc1d8406d82aa07dc6f5806c823b00c4408406d82aa07dc2f986630bf61d3c394851b08d2372c2918505074e1db4360811d0efa3f44123843f009215bc0368e510af91b062f9851b05ee1b0451d843f0ade354470f46c183ee146c36080488edb2a34331c1550cc6055428d84690646255c10281e503d200c481081f70eda17dc650874f0e52412c3f987970a4615f46ff85b90762109449f84d907e51f062cc828e8dbf3b747b386de8f6f07dc19384f50a3d1ed67a48f8a8c3f07dc30f41918322215a3c0c3410569193e2c0908c88d31994662864f104228644fc88fd0f022a4448085cf123e12545218469189d1e0616981f719421162360c3ad1a16148a327c4c30c9e1996169866383ee37aa327c64f121623d42eb8663198a173c16981f71942241c48f89008cc70b4c0fb86c111fd193e16981f71d161d3c3948523075a37ac47d45e7845e179a321c2a50c3d0d4e31787db0bd61664311906f09be0d4a30fcda5193e0dea2fcc327050a19222f3c58121f5177e28888f886af0f0c1ab4561845e38aa242c0db0c9d11a60e2888288b328fc261890688ab18bc816444b8b961162214c45117010016112800488470464234430b8bd2251a180c30b0cc907b681f85de800b101c0024075816a01d20b3c1a302cd057e3ed882282ab057c0aa81ed05a60a542a08277203a44c417a41ed82be0b4c0aa83450c62198a0aac15f02aa16440af863105a61584180815503da43cc1b9862106921edc3ee8b728603057c0aa85910022057c16983230be640bc2b081550c42187c2b3828103da1ed4469841f12ba11542b0815f02aa188400882d30c3e0c8c2f9902f068207b43da88d3083e0d24214856705ee112c0ae8b4a83db0d1c2f3415582be15840aa863103da0d24829884f0846) (ReplayFast.packedGroup 6 0x1ec46e8405b817a375c204812b0196016c6ea838d07ee10f437c870e80b737741f48dc701ce019c02d8d75035202f46eb84090256032c05a85870b16206c6e8814b0e36133424e9070829704ac37b914880b7322c6ba81a9010e02f46eb84090256032c0d78ec70ca21bdc7f181491a1e0f3c02d846d0fa5002e0008dd31bb2002c6ec8dd5071a35d40d480e31b8e019c05e8dd7081204ac06581c51b8a052c39c41c59baa038c07080bd1bae07141238c8b190a2e9c6d141c5871a02f46eb840902561f8a054c5751bb9002e6ba81a901c6371c03380bd1bae102406585a11bb637742ba8dc504ba1ce400586f70151002e0718dc700ce032c00583890cd6374475c805703e502a609580bd1bae10241e540019bb2000410b8dd50152336c07181c48153376400082171baa02a464580e7038b371c131825d038a3772054c2171baa02a405e8dd708120aac328871922b90aae038812b05ad085e05e8dd7081204ac10b87110e1e195438282ab1b8e038c0738cdb19160b5e3008fe28557098c6ed8ddd017a375c7fe8fed1ba1085e09580bd1bae032c21e83f707ea336c6e880e31b8e098c10b4001817a375c6ec817319b603840718c8b1b8e00042d082ab1bba376c6ea8ffd080a3742000cc8b1aea02f46eb812b0196180403087110e1a19540d7800100ed0aae72880bd1bae30142d08ddd1bb615142b883550b3d05ce05e8dd71bb2102409580cb010e11fc6a28063036605ca10bcddd1ffa376a0b9c66901561c3424e843d07ee05ca0ccc5a11bb904ae0958dda82e739446ea412b842e02f46eb80b502563ff42a28dd10a5e0f1c07380e11baa0b5c6e38cdb1aea034432e86e91fd904ae10b80bd1bae032c05a8c051bba102c1cf8dd907923744726839302e614fc2a4847f1a8a018c0d98199191610bc6e380e319b635d43a4808709ee0d84687846d00b6382c155812b1b9e060c13789a086c3063c75383e0855702c405980ad055621241b0442f9bba0fa605e85a11bad066605e8dd70816032c07380e11b8e336c6ba8263010e191c0cc43c9817a375c1ef8c8b01ce16846e3439f88ee085e05e8dd701962d5c6e980e701c2019c20383d91b8e336c6ba8dd11bb6021c0cc865d0cbe07746ee82630cd606bc2ee41dd81ce371c03380bd1bae101c6ba80e119b6066432e86e90d62197c028821703ba10bc6ea41dd81ce371c6ba80e119b6021c06585751b8a09740ee866b1b46069476a81531a89077635881dc842f02f46eb83f71baa07ce1ca85750782371429581dd1b45066602880d107ee37541ca8761077e11b468740d18e5a093c6d18d0f02b23b5205ec0cb01d603940748dc719b6322c01b81f301a2433c03b82171b4639f405e87b90a56269c2b740bd817a37740758dc701d2322c0728cdb03e6034410b8e7d1aea17948678da3180a11dc7fe8545079237646e8847f08fa0f1c2b68387073e35146ea848909220fe4207873307d2343c3bb870681a307cc05e8ddd01d235d40728cdb01d6371c06586510ca61954374865f033217943518d0f08e63764068854d1ba2376c2a283c9078e0e1c6ea83f9081e0fa22a6c46d072640da068cc8b00c2021c3dc883708da25b40688ddb1b9e37144c18da31e5a060c0c38e711fee35a2239c4fd087d07162ba8dc4833335d42f2819908e6375435d81c488e7032c0758dc701ca336c6ba80e9017a37740f985e50d46343c0cc86530cbe02d40568c0507360f1c1e48e6708e6153474180fd10ee24ac2458da31382130479646bb9aea179406580eb1b8e039466d80e9191607cc3518d0f0cae1a6c328806101623aa4130825d1b9e371435d81d10306061c6b480fb1fe91aee075828b1b8d1a8e32b869b0ca6197c0c78f55049d06666e986570d36194433e81f3017a37740748c8b00c235d40728cdb01d6371c06586a3081a20dc6ea84fd08f6351478b8ecf1ad203bc16d81990c42060c7908dce8d471944379865501a23714342d0ab082315d46ea41f381d2322c03080e519b600dc0438d7501d6371c05880ad180a05043a4814909f2343c07c847f08f611d42408dd3106e37640d486850822194432a86f312da03447af83cb1b9e37146e8838705b207cc02d80328d0b03a46458d750e9205040a48d0f08fe03e42b4c7b10f71104603080e901d6032c0568079190a24ac1c382891d5902f60748c8b01ca336c01b80cb0ad202f46ec86850f72104403b841588f61d22208c6851ba6105405e8dd901d6371c13180e9191601840728cdb010e35d40658651082219a40d18d688d0b02f40e2c4771bb102f60758dc704c603a4645806101ca336c0438d750196105c0d4866b0cbe02f43808d0e817b35d40d480e519b6021c0748c8b082e032c0758dc704c615a46e880610e8219542c086f7079e1ee434281c5015a301402c847f1a8a11cc23e80bd1cba03bc019839b1f1e3752342c0e90c0311fc3a443cf99163f8c3a4847f079e374a208c6530cbe19442b48dd101d6371c13180e9191601840728cdb006e021c6ba80cb082219a40d28d45013a0fe46ea909d030628ba208c4150822374c8328dd4838b021c64580610cd21aec335865f006e371c6428da3038a2b2a2b4cd750ad217960d485dd834a376423d8d448ad317746e9841501d6371c131858101d2322c03080e519b600dc0438d750196)) (q (ReplayFast.packedGroup 6 0x18400087b1015237447af838b0dea1bdc02d8dd4814b01c420a8837001237640d481491a1e1d2407c80d500c205040008091036e3bfc6da80ad19b6021c0528183038e2fb40bc8ff7093a0d346e280ab099609a43768ddd0e263cbc2128dd716ae37541fb843c815b064c42c40a59ba603e401b80a51baa1ec40548dd121560fe43d940a5810e06dc07c806100021ec40548dd11ebe1bd437b805b8cbe3b1c391825b121e375a004c071082a37640d481491a1e1d2407c80d500c20504000800919b6021c05282a50f623744054847f1ba620dc056805b1ad206040db8f89121e07fc6eb405b81aa061c02d40ad84b63b1c37b8f5e815303e43d8807108fe1ee2052c00919b601c420a81491a1e1d2407c80d502823bfc23f8d691ba620dc0c3856900b7052c006c0371ebe0e4437a400980e210546ec81a90292343c3a480f901aa01840008053001206f40db8d6908fe029441b8dd30112373c029808f030600340f88033070e016c1e586f71d8e09841218dc680b7389c5ab400d8112371413381ad0ce2003435c82308013014c04785c5082a1d2407c814109f20b5415282a705ca11fc6e7812d024604a41c38dd3106e35a4236842301121ee41e586f7229a3b1c6e2826f0151000605680b1000217046ba805b19b6038464580ed030600240a0814909f2343c02983028013016c66d80e1191601840718dc7001237646ba81a9017a375c27b80e70812000409580cb016203bc6e28247190a01ec12486510cae373c34d885703ae35a4145876281df01840d484f708123fbc39c869b0caa075c146807a81db016c66d80e31b8e038464580091bb235d40d480bd1bae102409580cb01de1a6434d86551fde371407690d9048e368a076c00100b6336c0708c8b1aea03b408181410292343c02980a1024503be02d8cdb01da038c6e380e1001237646ba81a9017a375c27b8001019602c40ea81d306ca05046e782d509f1016e0048dd91aea02f46eb84f7081204ac06580ef087a1c3c32f809f01e6343c6ba80e70162060c0c3805a81df02f46eb83ff01de3742079c0bd1bae00246ec8d7509ee102409580cb007e063c0b38dd101de36ec04d40ef81ce02f46eb80b507ee41c46ea40e7801200042e3849d095603bc0c180bd1bae00246ec8409000202c4082879102f2373c18882a5036a37140738cdb01c2038c6458dc71aea3fbc27b83650d362d240a084f881cf000407781830f22373c08280b102f20c441338dc5001237640da80bd1bae102406580f31b8e039c6ba8c8b09ee01840b9914d038a374a079c00101de060c08280b102f20c446e2808b0f22373c13380091bb206d405e8dd701960a140798c8b1aea13dc07e8365031e075c6878141009a1482079c0bd1bae00246ec8409000217142e085c70256032c602807100c200dc8aa8189029a32146ea83ff0dde3742077cd75017a375c0048dd90812000406580b109ee06a40798dcf01de3514265871b0dba1a0434e83e103a6343c068874882cf0ffc6dd872281e700246ec81a9017a375c27b80f319b6032c07e81d303aa0d946e380e719161d2423f82171ba503f60048dd9035202f46eb84f7010e102409580cb0d2a1a7438c8715099a10f430883f71bba37542ba826702e619a40338dd281e702f46eb80091bb2102400080cb0162038c6e38d7509ee06a407680ef1b9e0d940ea86950e32132a077c10303520b5409f84cb02821b7434e81d281db02f46eb80091bb235d427b80e31b8e0384645812b019602d46a2874918d61a6434a8655082621340768dd30b42374472685451bb903460ac9048801302f46eb80091ba203cc0688c8b026619443798feb01dd03ce20a80d181de00246e880e101a2336a004c0bd1bae002420380ef88ee374a076cc8b02563f8c03d8cdb01c63a0a004c0bd1bae03bc23b847b1a8a002464580ed1ae900260798dd30002170409580cb016a02cc0738dc71aea069400482631bba18840ee8f5a81e7050483b81410002322c0a28d0f01fa1ec2077cd751b9e04ac06581a701de322c0738dc704c211dc23d8dd31a8a00240a0907681df02f46eb80ed88ee06bc6e9405b958635a2000c00100b6374c0f98cdb05ae0e7c6e880d1817a375c0738dc70332019c05e8dd7080e0ffc0688dcf0256032c07685b309e60d8421e40d19aea039c6e3808712da197406840ed817a375c1ff8389080e019c095849d01da35a425286c51ba903b602180bd1bae0ffc6ba80e71b8e04ac06581870d4e059c2b1826101de03cc2308dcf1a1e03b4026912c873f0b5c0738dc7017a375c02d8dd30b4237740ee8dda85af016c6e9800105ae35d21aac3550cc10d8638883558dee3faa16bcc8b017a06bc6eb42ab9ad243446ea41f3817a375c000805b1ba603846458d75035f11ec0018d4480b711dc000c0011bb202f46eb800b89ee35d2000cdd90002374c0058cdb1aea016c0438067017a375c204812b019606a415581af1d8e19ac38681c51d7210f464583f707fe039c6ea8dd11b8e01440f98dda8557016c05e8dd7081204ac10b8c8b01ce371c12e8dc505561c4437b8684855704ac05e8dd7019610f41fb8410842f06a405e8dd7081204ac06580b5038a1c4438d843d07ee0ffc6ea8dd122b641c20e2c071025602f46eb86f70caa3f8c0a087490292343c07c8feb0297) (ReplayFast.packedGroup 6 0x3712000c0011a8a00e423f803d8056010c66d8dd3007a11345ab403d800637541c686f7005609346eb40398056010c66d80371ba2015c047800b1bae13dc06e81a9098a000c0078d0f00121a640e981d7030606141458d691b8e090c125810117da10e40fa84a88003096c015800b1bae13dc06e81a90012000401c8dc7007a1a0434c86ac807b003c1f08d0e8073003c68780f1001600ac6eb84f701ba06a4004828b03ae1a643408234806f00ac0218cdb0016375c27b80031baa002401b8b3e805700ac6e8800b000637540078d0f0072336c1fc824f0cc2197c3408067007a374a01cc0390056002c0d480031baa003c68780471ba6016c1da80790d0201c43dc40478072000c6ea800b081e06a4046847f007a35143418063008e3c9a03cc039001606a40018dd500b644d41da40779b6e0f9a033c03900063754005840f03520234033805b0cd501c6226807a808f035459f4039814e003c687802b1ba2011c0018dd5001200e46a28071191611fc6e987b900f101c601c8d4500e245846e340718002098412e82631b9e37146ee80931e5d00e60018dd5001e343c1f08039191601f404d40398d06195c3408699014e096c0078d0f00563744023800b03520024000807100ee00e43dc841b088a13cc05681d68057002c0d4800f1a1e0024052802b1a8a0f8434086830d32195c05e825b014e07441b18e3d191602a401c402b9c7a00ac6b480b7017b000c6ea8e3d19160184052800b081e06a40468009134213cc21f40b7820206dc048800f0002096c064841f1bba098c13782691b8e373c6e28f771fee0c8c4a7402b991603540078d0f00c202940018dd50016103c0d4808d00121284346802b1d6a1a2c793869504b60744056c36301530a1c7bb8dc6814b003c6878183031e3e5c66d400b9bb211dc00580a50086026c5ab40a59bb2000484b409b8096336a005c00b1bb1010e0078d0f031e010a02dc0cf01aa2cfc66d400b88ee374c0018dd5001e343c23d90ab01363512001c00319b635d40078d0f031e016c021400380b6375c6ba80031ba2003c687800b08ee11ec6e98d45080e0f647af809b9cca0f82005cd7500b6375c06e80031ba200246ec81a909ee026c0e9818307d6322c099800b0ca1026e34a800b80063744379867d1fd6026c6e940038016000c66d40799e3a01da021cdd701a6003c687803f0012010c64580791baa0fdc7f480a50cc22d5c340809b88ee00f46ec4079800601e2021c0791bae003c68790771aea054c6a2804301a600fc04d40799bae374400486fb191602a403c8dd281530d54391409b87ee0f847cd809a80f3003c687803f001211dc23f8dd91a8a00f4078867f0cbe19dc39181131ba211840288f408087000c6ea403d801e343c004847f0079002e02b839500123f5440f848b2212010a001c00b0006016c6eb40038006322c63c80ac800702a46e980031a8a11ec6ec8d75001e343c0c784f700f1000e0018d74815b0e5402883be81530e542168b5700a2082c83b400b88ee37640008e51093a002c8838dd68017003c6878009081211fc6a2800b105501f60078d0f07c219fc32f83fb049d01ee1f08d4480b710640008442807b42bc6a2403782663c3c202400f801e00dc247805a806f003c2798009030601f466d8053032635d46b481a300f6374401e8dd701ba074c34c86550266322c0ac8036807b01ec6e8807d19b635d40c98d690346003c0c184f3001200042e88c8b007a03540e986990caa02a403b407b80fa336c0cb800f00f6301421d407b80fa336c6ba81931ad2068c0448183001e13cc0048dd701ba074c34c86550a9a374c03384071e7a03446458b5700f643641448da30496371a03ec00f00fa37440568d6901f6123c3d84079819a00247f180790cae376434d88d0815b35d40688c8b00fa374404b800f09e600240b085fd033a1a6430486550d023f8c056800f001213f43f48dd902a2351407b8234815b140c23b8b5680fb01f40678d7480fb003c000807d1a8a3f9c1d3818309e600240008c8b0df6375c6ba8c6b0d3219547f180a99fe21ee203ec00f030613cc004800102a211ec6ec807d191635d40d481d30d3219540548fe2814b3f8c0668f0080f303740048fe30ca6195c32f869b1fd217f4155400f801e05ba021c8c31bad00567f5804307fe1b02007c43f1bae01e4245843f1bae11b46e880a508c2002400088bb0ea6322c01e81330ca2194c33e86a1002a0ecc1db8dd3001e146c0108477118211fc6ec84c91d9e3512052c00107be3f9c645407988da0ff46e8405b890e049a004c0091ae9003680783b0801305040008009191600346a281430ea6343a01bc0011d5d00360048c8b028200346eb80010262374423f8dd31dc607fc66d400d8012322c0a08278801301c43a4847f001201c420a8dd90292343c3a480f901aa05046e980a51ad200dc006812708c211b41e88dd10f7200f41c481230f52014c66d81870716158c1ff8dd51736375a006c183016e03e406a87b100e21ee46e888371ba603e460284750902003466d80530a7100de0528071082a20dc6e980090292343c3a480f901aa05040008c0509f217c423a8e85006e336c0478053123a23dc6cb87b1091237443dc803d1ebe1bf432d807907621f7a01bcd69106e374c6ec81a901aa061c01b80f90112))) (q (q (ReplayFast.packedGroup 6 0x4064df89c9021a07dc008802113960b4c08089b11d161d343ac8e3b0dce04a44d190431dea12d426282850cc6270a094c9c9021a07dc0088021139604040948e8b0eb21b9c32189b08253272408681f700220122093c32b0ac10436086897e82270a940338aea821b27244df8deb01f200443d784bb096a27144e1800b1396215403389a2820326fc474810101f226fc4de84bb138904064e4897f02aa07dc28d806d0042272c42a9105134503f607c80fd150e12fc2458a8881fb2a5444980fd1526174c2fb874f1d1e004454381f7020232a4488410183ee3b6c535831f096a0adc1588a8b02120a640b88551048e0c6207eca87091a127a07cc783090e24da057c0f7015e29743f38112815f03dc0578a5b0fce03f407b40af81f21da407b83210202297c31a810d05d602bc53085831fe60c9c1bf410d8202297c07b853517ca261c4ff820900020bbc0538a2d0c0604b207cc0f7024e297c08689ff00da296c2e6811314ba04a4037898720fe03e2094c12714be044c52e80f7021a01b452d89ff0bae1c842ce86130b02261c10490511b321d342d786cb05820c9c31f411381ee297c086806d14b6142c4ff87cd1c721d3c3698113078624d444f885f00ce04a41f9411381ee01b452d850b00de22bc089863d14c1044e03780f700da296c2a189fe821b297c07b810114ba325c08980fd14b5040607b85350baa04040868a5a824f1f9c07b40af85d602ba07cce6b14c103de662816f1476287c87980f714b6184c5168987051a43ac3a286e71dc2222c316812714bd03de8798a3b143e28b456883ad01ee03e43168a61026616a4393873d0e7607dc39486d31c76120c28e806f1116158207cca3b145a0eb4568832514be03e430b85ab050a42c472040f7947628b41d68ad121e603dc52e80970296297c31c85b10bf60f943a7870b0801052e51d8a2d075a146c87980f714ba1f342f0862d0296352c05185cf0a22114433684790a2a0aa41f88e1918bd052e530843f14762b4407b8a5d143e27fc2ed832f15ee16048468f9306b20ddc7114127824e17ea099ce29143d03de29a8a1f0f9203dc53085d90152297c62b874f0e9a1d643698e3b0d961b9c09989ff18761af42c0858d098a052c0378ed11dea38d47c681a901b61aca0a5c23d0b3a0a3c7d88a5b0f0e170c2348fa7176904ce29a80a901ee297c62b874d1c7629843c783270dd6222a07bca3b145a287c219813314be261c1468a2d086616a43a286e702de247c07b4133943e175481e8986825b01cc2998c92825707dc169412994c2174c51685f70eaa192c2898a3b2082160416141278eaa192c2d48a2d086628ea089ccc90022080c1008a611d161d3471d85cd0f9a34540f68869098a177c85285811d8104362fb874d1c7629740798a6117a2131463a82010406043448181ed1a2904362618a3a820317cc07eca5f02022984745874f0e5203f2080c631198a1dd40b740fd9476297c51683ad122e148a07cca2d1a16411207bc4970ef637244c340f38b9a39aa076c067126901be0b780ed09122bd4485848915ea03cc0768c75141e122457a80f315e617542fa874f1d1e0ac414c80ed0402080c03785cd0ff2251a079c48915ea17ec3a78e8f141e122457a80ed0a1200440fb806f0bde0ac414c866d1e8501be2448af501da29cc2eb85f50e9e3a3c037801081df0a3487540ed81522bd450782ff15e101be0fb8c95141d01a67478b068027160c695400b89ae18bc037848f01da40343ed90250bd6002c2de823909ae18bc63780690026204c0e5892d0c160b62076c4d7058d01a626b8419083e1fc2009d00d0026107c26b900d21be01a407680f301de049a079d0a907a103be076801300d2403452884d721be18bc24a8e750a4a389c07584ad0aea094a076c01300d2403452890250c5e05d42aa87928027135c00985bd0c5e2c7c19d86290b7e43147eb857880d340342e884d708ae12a48628195078e0fc4798863300d217342b290370042039e5ee8c2907b6309a071c2fb12c9004e26b862f05ba039c00980ed09524094190860d0b6a002c19d89250aea0a5480680e504a9004e26b902512ba039c0b580e3068e0c8431782dd203a03bc49688cb0026056c09682f70c5e172c24987b481df0cd44af40ed8b7e117c5eb862681cf18bc86285b91cd1038e3178747083a232a06ec599102d03563cb81ec81a3122400140cd85e2087c1048000817b18c484940b788a212ac7e88cc318b102a6244816e814f220c05380a8815b09c479440a78976029a054c4bf1109029e2438888814b22b446488830bc6225204dc331113502362e68c6680fb18342dd831280f724fc8464079821a042c4fd407190da119a033c50b113e0804101911907e200ca02dc6370ee9011e02980fb0326048a021c5d50e3a14ea01ec093012a15f201cc0a304a900de1978d2c80571d6c0b7400f851a067a005c4d706760a0c29e40099bce38c429b8e2e800712340b740019aea00ac0218cdb0002018459f4001801600ac6eb84f701ba000c6ea840f035202340078d0f00120004763866b1e7a3ae40c181851ad200dc01e8046806f00ac01b8dd11bae03740018dd50016103c0d4808d001e343c00483930072011e84f8d44807300ac0218cdb006e374402b808f02022fb47c3803302ee0bf418781d91df6) (ReplayFast.packedGroup 6 0x13624580fb1026030c013902f003200242e7813d1072048c24385e902b20a5c86a804d0066040c0e68b670c1a310c276861b07e615da026c1970399009e00480fb0b9e04f40918487018605ec0268813032e122c17c860d02b20a5c01382ae82b3142c8b78158804f009c0918487052e09c45b38103188613bc276861b1cb245442bc8b6b0482136a0cbc51918a501361428019027a173c00480fb1072048c2f480c30b2243dc6c18b450a221e5c1178241048600cc0cb81051c16122c17c804d19ea062c08988650da221820bdc009090e048c2e7813d02f600642f4844f09164354237417b8a1645bc245815985f2364400dc1b708d21dfa00cc00901f6006c00c82af168a204c08b413d8b9e39aa07dc0c301f618c4165878081f708f4061813d21e603ec7e583170b8a187207dc13d1abe00c4243843f02460f0c30985650012122c17c80c3200e05a407d85c502b21f1444f87c1072a3944050894081f704f40b68d5f0062030c80390f30bd2113c2e788190a7203ec0518e8c827b08f41e18123090e002422785cf0bfe122c17c813d087e06bc0de8c5b10322244575916f0af605ec0108cf3158906f62e785e9089e39742e282ad0c0a227c484846e835f030c004848b078604f40d7823d0bd23f2c43783171ca20c043a141af847a2fb47e58317055a0d4409f413d89162e7c1854123818618b487140c98ade0bdc70f40539e12096201ec32f06b900c601880178a32005a016c20503d2005e11d8178801b33041024009805a0a9c1548017021200f400680950066121c1f88489001207dc0d78bb68013113c01e802d0552005c153800d012a00cc1cd848b0246122487983f1027a0fb424385c50186173c15f80530af208dc06482c916d206f406182590142110417d81550ee215b421a80088193030c0df8259014203240e083430c7106fe06181bd84860672029c095018615d421f82510b1209c405081c10c7205540df400d802e11b4245803d005a0a9c15485c50afa024c01989f307a60f542438577002e17c4061844f0b9e122421f827d1cd6014c2b28021001a013417d8ac680a717142b6852c801b0aa42e7800c807b005c01682a5024201642e2906100a6045c0618259090e173c87184e309121c5c16981c515c6204a00bc02d05520a9c15285c50be2030c2e78487007a1e5409d8017037a26e42448fd121c6138c661890d08ee0b4c12c85890e2e0f447fb85750c56071631c81bf886a0de42b78e1e837b00f409d811682f315e43f5857c802f00f4243813b048a00b424482a5007a04ec00b848705520a9c2e285f1018626e43488fd121c6138c5418cc3121a413c12c88cb0c7104ee06180a303f100f601682a9054e1714061844f007a2d0401981cd10a60e4c2be82370276332c4468bb9027b0aa41528fbd027a1b3a09dc02d054e0aa4061803d168200cc1528429022f121c122404d9dc62464757403d805a171401e844f08de00b415382a9042a0812016c02d009a1c94227846f00ba0542016c4890916045c5a285f10186113c2e78b41027600b429c413b8912122c08b804d090e1c945a282bb0912121c285805700a216240de80c303f1045e2458489009a1c9428b850b0a322d142f880c3089e173c08b8027003204ec322821b0ad602041c282e706e605e208bc04d0e4a142c28c844f022e081402e846e822f12240268487168a1c942f880c3089e173c5a085390a16146410d856b02aa038c12c80a319bd038e0aa80f5086a10fc6e18cc71bce34cc111816702923682026c7250a2e142c28c8b450be2030c22785cf022e038c2458487091201341bc8371001a086c16f404d8a2e142c28c80c3023e01640268053024216240dec56b0379047e01990070245038e061844f0b9e40bc08f85390242038a08bc117168a12242e7844f0e4a00b409d850b0a3217c406181bf05ce3e7c10d41bf86de0b8207dc0c3089e173c79c8fcb047a047c07d8047125616220dec2fb2006126442e40e3a05e1ea44958595024500b609d82a9005a17c40718eb2836f073c0e441af8abe352a0d6c2911ef906960f1885a834707ac32c8250833f11840b741998d3e284a03cc88100f2245408788f4832f040c41d41958a2215147288576831f26f40b74185851a24e20c0c0bb079a109a0bccca316c2059a0bbcedb00dd05d62858579102a167c3bc4113914612ec0378487097e229201bc28d0d7d003e0538037117e003c07c90ed02cd003e01b88bf1216059c2e68037117e1b0c44980cd0dc6030c306800f11822154450910511560a344838366801f18c431788ab001e22ea066ce770ea23f1415840378b9600dc31a8e68806f22ac08980cd1182059c146832f0bb60c6c01b8367117a16043708511211a15e43698b091141033608980210cf622f415c80cd02cd044e08980210c5a40cc1928867097a22ec00580828227224c0b388c1014e22ac08980f911fa05d418e88a0822723043c2817703ee0cf408988a082ef086449a88bd214e22820bac633117612ec45c41738662356a0b3c167090e21ec25f887882cf21f425d887881db445c076401587b2005201cc3250071056e4e384b882b304148564133818a04ca0a9c5ed037d05462858bce829b1adc5b6414b88d63732099c0c712bd04b6197872e825314442b9410d821a02a4080410d891a)) (q (ReplayFast.packedGroup 6 0x19e3a68e3b0126160403387bb0faa05cc3de86130139019e3a780b91d1e021449a806703ee34bc57540b98da61a5c74780470fae242c64a409b847a05d2049c50b0e9e1b4c04d91370125026e044808b0f761f542ce8fa50f79024e3a786d30d2e026c04984bd0171024e7d88092817316743cd409b8b3a01ba043c077010e44143a7809b002e1b4c34b87f70da61a5c25f87f48137005c3e384bf0f85021e03b874f010e1b4c882809b0f3212f426080af0fe61f1a04dc0470d2e43b43d540878e9e021c04d91370cea02ba04ec7c309861e6204dc74f010e4414369869701261e6c26080090fed024e2e689430fea12ec03740878da61f4434b91050ff501de0498047012a1d3471d809b101a01dc375832706b61e3c0434077812a1d3c3698076813702543a786d301260d3c03b40958bf6011a049c7d9008e024c40588210daa01dc40080ed096a2022049c0470fb2175c23485f70e9e1b4c03b844b101212cc00b88048123002c0b740878c9e1e9a023c0d1106603440238487097e20f203dcfcb047a0ab418b835101b901de3f786970f7d00c605080a3089605a40b6823d06f601ec01881290fb9018e25a883480af412c2dd8da4808f02a40234051802e05ba023c84b097620ca003c51b0be601b4003816e807f17cc00340339412112c51c402f9c6a3e3419486a8804f160426282850f2e008e192866312ae07b200ec4bd0f31006e0498095017202ec802400780120bcc00380170012121c245801a800f001c00e8017090e25142438cd3002e0064004843f1b1a008c6c481ff1b0e122c09240239b1a034c04380231b0e29147be865d09163f9c23f847701ea37d469b8d8f1afe3614031830880470e4c67f4015890e10fa003c01d002e0064004844f090e122c17c801b1a02334c01f80071b12009c6c5840d071a0054017849d2046317401980231b1900ce06983f700ee0272017c017022d005600d82f908c233cc6c383f9002a36346c9888f06be361442284692256231a013c009002e121c245801b05f200740038d8919a611840138033005e33cc5cd8d87002a3632019c009002e006424380270916006c17c801d000e113c2378f3f10a641c47248051018e031447387cb0319009e243848b05f22e7c7e884e11e7e214c484805105a603ea003c017090e0064004844f0b9e11fc23e8477000e108472883c7101e2d142888fd107a23cfc3778c89055d001e69b8d8f036634040788cd3010e362c20780071e96032c0758df501d235fc6c28cf504c23a92003cd8b1a6e363c0d98d0101e2018c669803f000e3634069818907ee096c04e86610d020ea409b80270dae353a013c333065a2c6a003c18b1a0236346c78cd31aca001c6c5401d802e0fac00c8009003a04245288c81091611b4243801b148a03e42348090803b002400e848b05f1007624380170032002424583eb003a006c01380f908d2155a013ca4516fa03947a5401d87d6023c6798f3f1f2e015c7d08377006602c46fa8399072604fc67a800f1932227c3494017802e030c00e819a802f005c24381190912113c061801d0efa00642e7860d0252227c11e885f0c7202548938acf067d005e023801d08da121c061848b089e1df401381190912006400485cf0252408421f80e1031a026c064856d02ca11fc23e8477073a411c00b8032813711b400e85cf0186122c227877d004e0de404d40e18232122422780c3003a1df400485cf0a1e14b401982af1b7e15b2064c0090186113c2e785ed18ca0abc0f3879c8137121c244801d087e09fc56384770ada3efc0ca4091801e2c2c5b78b63152624a451940279d5e03840ce401d8912122c004848705ee007408c80910242118c2e780c30c1a064c24580091dfe00642278639004e09542be8589169a0a4c16d91690bda39740a940278032173c061860d0c72007408c80910242002476c823d04760df41578033048236fc21f84db02aa071200ec44f08de009c1c983b9003a00bc243848b00123bfc00c85cf013617b43a181bb029e05c427880c720d6060204dc487004e030c245844f08de007404d83b90912002477f8565087e2d8446180c881373abc07081a0804f011c227846f0912121c24580091dfe024400c80c30b9e009c04d813b078210fc071820110ea14ac294810512a60bdc63288a9043a2c44741810c81c7030c1288ed90541026e227846f0912121c24580190012030c2e782950262026c1e08f3f0ade330473780e281370bdc21f8371034233d4125811311860044703809b11c1009e309802681f733d4026d17f118d011e24484870032030c2e786da804f113c237813b0781006600480c30b9e03ec41c80190916009c0268eff008e068409d824302a243dc1858178808f013406180190916401c2e7800901f620e42f4844f02420464023811f125608ec2c4404d8186006424585cf001203ec41c844f0efa169c0cd8119002e047a013c0c30032401c2e7800901f620e422780270efa169c01880330232066a013c0190916173c00480fb1072030c227804d004e11ba026c1210232011c029811e804f030c00c90070b9e002407d88390bd204ec0a8814f052e041415788750476094200cc04d168a006400481230b9e03ec41c80c3004e40bc2c88797006604142d381031ca23e4a081d0f70b2217a487790f10add) (ReplayFast.packedGroup 6 0xc7c0c1804d0be6184c225823d078601ec3c982571ffe159c179811d1bd233ac000826503be3a84657804f005901ee18f808f0142028c03d816d02d2037205ec2b10532221a04ec16f017a013404e862f1c8e0d5c4b085f30aca39b205ec09d064a401c049c34f0fb6002c0498352813b002c0e180bd05a607dc0058def013902f600585fb0e9e3a3c16981f7020a32d2058ca490966294a04ec6c312d50136079804c80a7189c2158624809b03a406f832300a618c481080b1009a257426f88cb017a06e41c0404d81be03f4058902100a618c427e804d01260274313813311a5027606f902109fa02c40298631009a416c2da809d02a902c605880c50886115207ec0df074a0d1407490210e8e1f6c46540e982de0b2c06fc05301d2150406f40e981d2165c16980fd201e232a07ec32100a618c41c0834501bd03a6318834881bf01b44b340918d8629d2029c4e50122037c07480b1207e0c8c46580a100a6008a074c0df207e18c445888d30c5216fc275859881bf0fbc7dd84e881234074036809100163342048c0910b9a18c482a86310eea40e205cc177015d015e07e89f6808730ec35e8417065e0a6c37386c90c9a0d9c1b48c951ce6036c0d480e8805711bc22981aa800723ac0b7813100062c942fd87550c9600ac591880700862c9c3178163069e1d2c2cd815e8087286c1928003164a17ec3aa864b0e9e1b4c747802b16463d3c58e844b1576215476e81f7021245b41178dad1f5100ae0218583164e16040154043824a010c593813106b60c9c375804315762c9c02b8b21143621540fb853518e9010e0018b250baa000c59280430b5e17ec3a78e8f1436015c590853518e631d2021c0431f0604c42fd874f1d1e286c4da82211db60d3c55d405780ae2c9c09889b5069e047a02bc51b0a6a183c06f80b900ae26d206fc5d90b063fcc39589b48173160c05c80df0b4502e62c180b90b4a037e39e8729143631c44da40b9881206d409885d90b060ae4401826101be02e43558e9b066e04dc3638123166a1cc43948a1b18e203aa091c13105720ad409141378bb2160c283871f0e42211c15a853a81cb160c28382b90bf6010c60d801319420d6c3aa82b50e42192c769875f1a52101c06f80e482630484092c0031649048653e8a1b0536049459185f3024104960988b211602000c5928a7d0bae2c3c219882f050a141472081f708d204dc59385f70e9a38ec09284c50cc63f72098c00302622c9209bc003164a29f42eb85f70e9e1b4c50d8137064e43dc1178f5307862aea09bc17f02dd04c600881f714fa1b0c50d412586ea3a4c2c0908d1711048e76d8a1a824326d48478b210a6a2c942b690510e9e3a3c15881f70c75047e50d854f1575046621d827e820b3b6c49341039daa41dc29840fb8bf61d643738985051a3bd43758a0c81eb080c008401d803a3cf2078c01d10e502ae00e80aa81d7007485b40e9803a0832072c01d0e6d038e00e878c81c3007433940c9803a3c9a063c01d0cd502ee00e8ec68173007433840b5803a0842059c01d1d2d02762808f48812b384c4898e1a811719040d14087875a1db2042c067011602540438084813717dc3a787551d1e192c76d806f157a26a401b8ad4810f28ac6ca809b010e2b2204dc62f0b9a3ee204ac02100cd024e05980b51045011e1a08047078618fa045c0d116b5022648586c2810f17dc3a78e8f12163b6a042cb3d09762d5203ecbb309762dfa033cb5d13d203445e08067177a43b452c406781a22f042fd874f1d1e019c03e81f7192a2962033c0d1178202140338c74810b296455780d1178217ec3a78e8f03ee3b6c577910513d203445e085fb0eaa1abc0fb808511ae01cc116828d165d02164f480d1178217ec3a78e8f14b207dc76d8aef00ce2efc5579105165e0a344f480d1178217ec3aa86af0452081c557874f1d1e3b6c57782a50baa3daa03ec0d100222f02033caaf0a6a03445e0807d00ce004203ecb2f14b227a414680d1178217ec3ac86e70eaa1abc3a78e8f1b923b840d3890b04523b6c0f0826b06720e0c109406783ee03445e085fb0e9e3a3c52c8edb220a2bba031c0c30135016e029886280af2c845938acd164501361a086290aaa02f2023c341064618c40f2823d0d120a3c050831703761662007c8c7001e22d426184bb097e21c446d805b119d003e00788d5008e12cc4674047801e2354258848711b5003e00788e100160132007c047001e044c6f1804c808f21c45d184c1090e233a007c87f118e0cac1468ee10dca192c875800e807f0194030822a803b00743a78094803b00fc031805706c6121c07b8017003900fe01f86d30d2e018c7478047192a00243eb40478da61a5c01f804703ee004403381fb0f5500fe747806300ae011c03e8363007d01f649a81f705620a640768aea80c7018c413806309661b4c02b836310521f0c34b84c10fea112c3cf4063897e018c03e816e80c712fc369805706c6022404583050fee018c261844b0f4101f641f800b00c501de004816e80af011c02b85fa80cf1f4434b87fa80af1d3c3698077008e021c036805701e618c419087d10d2e1fec1a0823d00f9015e3a7804700da1d3471d86d300ce1f9442885d701261fec11e8085064e015c42184bb1059021630a878f0109024e044808b1f4902162c090fb0f4d)))) (q (q (q (ReplayFast.packedGroup 6 0xae4234803b1272175c020800302222882020c5d70bee1d3c7478a212056122c459403b807604ac361403b857200ec234801914c900ee19782b908d2175c2fb87590dce0d9c01d818511e100ee19784c31dc2274a01ac23d063a0c5c241803105a500a61ad8c1f10aa162c02286b4800b0014888815d000a00a43058ed51dc60962002c0290b9a172c01a85cb00821734002804f007615bc616403b804217342e5856f220500d62b78c16800b172c2e680530b9600d42e680050ade3022002c04d0b9600d40308005007614d402085cd041e3ac4328909100ba15bc6168059229636e461340058a6a00d40208bd517ee2ff400285a117f62ffc2a28c0080c301840328bd5044a2fda032c227059d01860148bd917f2088c601404d808200a42e685cb0ace305c61685a1009a30c201ac0290c1600d480182510052173430581e3099d017602085cd0b9615bc7ca40358b96173401a80410ade017201ac0350082152c2a98c2d0b4230c202ecf95004100d629a80410052182c60b8c1517b2152c2a380d9182230641ee803500ba2f7c12881eb181601ac1688c0d17d609bc0d880f10e6a0184607405d8052305c60a80350c16025c12c4035805217342e5805d0cde06946078035035a2f7a030d1451825017602e866e80b300a430582588083010401485cd0b96173c027856f182e2ffc11380590756309a02cc5cd0b9e0ef2029c56f17b9013e8858bdc8083013c010910b01ce444488580290b9a182c20d8bdd182e018406b811d07ae14d423b847f185e2fbc0d980410aa630241128053081e30ac884857504a9014e12f80b501660ae41b18106808306cc0148c1701ae01842db85b50c16181c618855904c6105c02080c9095e1a0c0a283a8809f01742e685cf023a0f12020c0590cdd00a602985b5005201042db910b08fe1572014c0530052013c02085b50b760b8c1b990fe80a7442c01482070572013c1b182850b9a172c2e78c2106e60ba41688c2317ea2fbc0d38053001e029c0b381350bf61a043aa86990d5e08a411581fb1d9a130446640538c16181c0a3814317ba055c25740298052013c14a85cd0b9615bc61082f700a6123c22284351859014e02085b5127900a60278155009e01b401480410b9a16dc2dd85cb03ee09047258dfb0b020d6c029832714021dbc1988a1080a701b42e685bb06b62154193876f012100a6027802900821734149829500ca014c0368a65156a2cec027802900820a4c14a806502aa014a032c5b50c0e0f8a029c5cd0b96443c2e585cd179a29a44f881fb0b9e2ec402785bb06e6014c120876f15fa27741d7802080a717342e5856f17fd013e140860b16863c2c2db827108ca45442e585cd0b9e00842b78c2d17ba0f7c1de8c26808317342e5856700e230845fa83731846069c2e5804f0ee216dc3038293008203148748e5316a631046189003048630245f180650a6e033c614839b0b0a09bc06280e10dba0fcc24e84e709a230ba020c071052630845fa83731846069c01485b70b6a16ec30586071196100c0298b531b4a138c8018243048230245f1905917fe01941358041019e05f40638bf10cbe061c04c40718052172c7858e6d18420bec0a0813917de01c45fa808304ee155427d804c81070ae42da8607186218943118e79059a207417a8c09185a032c136840b01c501c62e58e6d1e1616dc2da85bb218e03fc7d88efd1e0d013e02785cf013a17ec3ac86e70eaa192c3a786d30b6e09c45a9807104862f8c04184f32006302414285a50b52102c047809f0b9e02740278a670b6e09c45a98285048208f45098ef502aa288a04fc0d3081609b426084bf013e198432e86671da61c0c38a858f087a174c3c481fb20f1023e8018c09045e173c04e8baf1496090c120823d17c62ffc57280d303b607ec7d48f5321ba3a72041c5cf02dd01c602782850b9a17ec3aa864b00e22f0c35f8b8e80e3013c2e785cd175201c4260897480e317342e7809d1796174c5d48a63091e237405f84b315f2378c5dd404f8b6e173c04e827116a6013c2ba8c312006302429b83c71851013e2ea85b7050a0e5c2bb404d985a2f740108f951e6e0f7c6134021804202a424680208093028405186eb054a0d347e5885f02da118a010c04f009a03e401080dd05390086027804d01f2008408690ed0fe6023a010c04f009a17ec3ac86e7004201c40248083146a285c462835b0e5e0d9c2c084c5050a1e5c01189328107013c02680dd01f10126038804f009a012401080f90106253447d892f124203946128b830bce2522041c4c3144e199407c4071809a037c3ab804f092a008402482a5047a3f2c18e8ce1010608f418a900505a601c41f88cc3078202da06fc04d009e012424382a50bf61d6437380f901d2000c06f8a2881d30a942fd87590dce03e42598de3025e2c0c06fc61f1bd503768768100817b0cac36f404d809a0374027850b01ea17ec3a78e8f222e173400881f7040202f206ec04d0012023e4b78a2880af321c021404d809e146c02680570033006404e404d809a04340278e390eb21b9c194801103ee1b0c06e8a06809b013c28d808f1c7201340448a16809b1d3471d874f0da6013c02680df122e1b0a06fca3501ba281c176817281bb184c518408f80ae013453c404f809e252c00b8618809f13041198b50805b) (ReplayFast.packedGroup 6 0x18401b8033000e01c40fb855f0d86063c03c4071806e2542030c037013a00cc0fb80070bf601843a7874d0eb2059c3698e3b0d961b9c0388979131a25f42eb8c3b190e00bc2c0807d8b3a25ea038c5fb0e9e01c4087868f18c501c6361899680cf1b0c44b40618042001c01985f3006e027417c81f70bf61d3c3aa8e8f0d5e192c0208073014e3b6c089859d0b0241040524041800a3b540fb8021195e08b424d852b0ada030c08c843b0a8a32ac2d08cb0806f121c00b803303ee2a3a01ac09d1d160af42fb40338022001e00e8007004211a403085f3008200cc1de8037006a0ebc25f84b300e200b201ac021003a00dc745874d1c761d3c36987290ba60184020809d00ce01f44fd87e1152e41146f5812703ee00d4537407d8be6008400e8033006e3a2c3a686cb0e9e3a3c02083bd00c20be404e8067000e13cc2348183065e01f40438a371c061e1c6fa84430866383a03ec32f0ba6325473f81fd108219242428fb6806f010400e803300c2027403384690bf61d3c3ac86d30dce00dc5548a4f16f637ac25a81f7005a0c942258c7b15d100de74784bf153e23246248a4280670014020809d00c20074234802100ce00cc08d81150252042401b85d31d161d3c3a687590e523a3c3698e3b0d961b9c03e8e7f1876021c2c080c1005e1e5c7d88a13055e2d9203ec08313f62a5c15985af208900de00e8041013a019c030803701062aa201bc09d0bae17dc3a78e8f1cfe280a019c00508d2050404e8e4717723a340b080a3010a175c2fb874f0e9a1d6436986cb22e200dc25f84b3006600b403e844b15bd00de2eb8469064a401c04e808f149e2ba401b8dea811f175c2fb874d1c761d640968c3b011e13142c080d4811f015c65a408588d20c94803809d010627ec5548deb1d1607dc3a780311d1e1b4c05e8a6e810711a4192809d0bf612fc4b58a850e9e27e42258e8f0da602f45364067803a001c2438021003a018400183af000e019c00584690be60ef425f8b1b091e01c600582f91bc60d645ce8e0280cf01840168f51008300742438006803b018400e80670082246c24384bd1561019e00b801d80c201c400e8041088d007600e8003097e2c5200ec1830282027403387cf140229941978e390f461cbc1ad874f0eb213140d484170da61b9c6f280db04c60074263802d1f823efc14f8a1080fb156c14d85d7058a1b9c6278dfd065e1cbc7518de5082e098c0d480db0eee02ea033c09d064a01f445b80670e9e1d343ac8e8f0da638ec373895506ce07dc1428251045e3d4c53a805715f501f604e80670e9a1d6471d807d154a015c5d5407d88960192038c09d00c201c4532806100e228040308071144201840208071013a019c3ac86e70e9a38ec6f28c3b0d7a0a142c084c50f2e008c0584071813a019c3a686cb0e9e3a3c03e808300e22a944b180028107019c3ac874d1c76226402b88b280e30274038407d813a2ad446f8969175501c6033874f1d1e312455f40679d16451a030c05300c201b4668406180a60184245805880cb12cc01640618be6005c24d405f800a250a026c15b17cd011618f823d0dd601243db8256805b0344016403f864e42fa01bc1f7006b0dec2fc803480530cac0148c24805b017c030802d006e26640448984806f017c016806100e200dc53f8e390e9e3a3c02f80450c2600440fb8082806f017c0168061007e019c00881f7006e175c3618471040e08240a58a54806f0014022805f002207dc4fe80cd0e7e0c947988a99006e2aaa01fc28d00be00b403080451d161d643738ef5007e184c538403f851a3d8c02f402d80c200b4002804500e200fc1928b4300be01840038d951e6217dc033874f0eaa1d343ac86d30e4238ec36586e700ca29fc4db84b7009a01f4288858106b640a41938abd11fe00d2032c28d133230ec6438581005e021201fc00500be018403280071b2a01147c185f70b021d6437383251e62019c009807d1dea00fc042c9a9211a279a01fc00500be011400383251e62019c0098d951f061604876803f211a295201fc05f000e36542fb87550d5e00fc3ac86e71dea3e0c2c5874d1c7620bc20584f314e22b5419786bd086e0dac0d480aa80fb0014022806100be001c1928f3100ce01c44db8b2d211a2af487c8a1c80cb0184016c9e5155a017c71c87590dce1d343658e3b0e9e1b4c2eb8071165600b4576889d005d00b60228aad00e22cac02f802d00ce321c0218a5280c3011403883251686019402f85fb0eb21b9c0308b2b13ca0a341b383270dd62bb41958067012601f2030c04500be17ec3a78e8f0c2600440fb8061010701c450e8edb1579018602f85fb0e9e3a3c00881f701060a340304083930a3b6c4d4406180be17ec3ac86e706ce0c9c1b6801103ee1d5432586af045a020c51c80fb00c1020e02f801103ee17ec3a78e8f00e20ac415b8edb0b5a052456a809b022612fc24a8ae080cb020c032808503f632d2042c9cf097e2762041c05f0bf61d5432586af00e2020c0428a1d14aa26142f78511051a35c41148581040e30d42bb40859bd6017a041cca100bd01c6002804520960142035ce8b0e9e1b4c81485e721b9019600b804480c343ac042405f90622eda022c11700890176004805982de014e002904a809f07ec02f404d94fe12dc596404589fe2dc4261895a8083)) (q (ReplayFast.packedGroup 6 0x44dc01fc077007700dc019402b922e2152014c09d069e00da005c02b005203b4005402f801200da005c02d0962002a015c00b00361352014c01b005213540054029802207dc014800b0bf61d3c7478edb08b900a67b4800b805200ac00584c31301002e00582d303ee17ec3a78e8f056e042c2618167092a2742015c00b090e23ba014c273001717ec3a786d31d1e006c0178029131200ac4dd832513a612d4016800b13de02f422589ac8057017c0174029805e26f40148325002200ec152802b02e20c64123819c805700b401d83250022080c10081f7168617ec3a78e8f096a12cc4c989cd056e0424015403b802207dc01d8325005e00445a180290be600fc6aa84d31f1221d42b683a2807f004410083251686080c43485f30a12020c247802107aa00f617d8103008100ee2fd874f1d1e00b425a89931db62692017c01b13d602bc2fd874f1d1e00440fb80b9056e04247ce8be08053006c014801d005e24c40178089171900be4c08089132900a6014801b005e02bc01e89ea805f006c4de801c805300bc01d802f00520c94309801103ee00fc01b8079004a1a941178449008625e40f7898e80872fcc361897b008a02640b940298052238c4728821006e1d9c04e88f300ae3b92014c02f0be60bcc01b809d00522634044899e8053006c0218979009a00a44c7404d81da2362021c32f17e6010c4c5804d00021aa41ad80458b0239ec03e40438536208469a86e3032100fe01780f7007b02244cd403b92fa02244c8402f803626244f5899d003626ec01d80050c5e025c4f7402784a202b412b4023801a055200dc01b002e11a4004801b808a00fc234809d0036013c013803f00da008c53d809d008626ca011c045004e00fc234809d00360c940118a9f0bae17dc3a7874d0eb21ca436986cb0dce00f456f802f047e31ea01ec0751709008e022803f08d2027400d804f1d161d64373874d0d9638ec3a786d3004e00fc234806d173a25cc3978581098a1e5c01e8a6d1dea0a14011896a807b00fc0368027173a2fcc37385d3013a146c017803c808b009c01f806d013a048454b8b7b0bae3a2c6fe85830e9e1d343ac858116ee1b4c36586e7211a00bc5694027807e11a404e801b004e01d40494027897e009a01fc03f097e027400d8059008a00fc2fd874f1d1e01a403580e509822b6c491832500ca171c14c82a70552282425982b302de00b408484d90b25019600d806b0982248c03280e515b614442f78061064a2ae400d85fb0eaa192c04f809b0b021e5c5948868813f14442f78061157205ac1c78f930b02026e6b889a480d717ec3a68e3b0e9e1ca4375823d064e13d4259802d00ea1fb41694069813a006c022803f15be13044ac804f80ea0192022c059007e17ec3a78e8f013a011425f8a431db607ec4eb4045807e12fc01f85fb0eaa192c3a786d31d1e12cc016804511d60c940728b17009e45b41178a191dba3d9c7d4404f83ee3b6c50c40458bf61d64373874d1c761d3c369872920863bd45c18127098a0a142c0851f0f2e07dc01182d2807f00fc2c0804e807f011404e8b7b01ca2ddc01f8ad30bf61d3c36990fb045e01a47a98a3680d3011401f8ad3013a2dec19580590005013e022803f15a602745bd88250bf61d3471d87550c962e0c1ad90a50b4634ac13081b501d643e451b403f813a2dec0728b770dd600fc8464045809e009c897809d0bf61d3471d874f0e52011403a8cbc804f009c8768f1b0bf61d3c74786d3009e02740b780530006009c8768325017a2782013c04f0bf602740b78053000612d401687590dce1d3471d8a4f14163bd45c180272085013e16981f71bd62a42021c51b057211a419282b900da175c2fb874f0e9a1d6439486d30d961b9c02184dd009e07dc423802f144601ac512404f857217cc03684dd0546175c2fb87590dce1d3436587550e421d3c36982f306b231ec51289f5205212dc16085811446081c04f90fa8087175c15c806d0bee1d3c01e804f140900f671c8751057211a402183250079010e15c85f306c60bcc1ac85d70bee2a8c3a789af142a01a457d403d857217cc1b182f30ece1cfc2eb85670bee14d43ac809b007a010c05081eb22d9010e02189af03f62bea050c2b906c60bcc1ac8a1512f60cbc8b6809f98ee315411b84fa807b0ae41b183591b661b0c01e409b8bae17dc3a78729057217cc1b182f306b21d9c39f81f70d86284450a8a0912f6390428f832f051a16a41ff84f5048e338a04cc5d70eca1d9c3b586d30d9a1b9c01740979d161d3471d80570eb1025601684b50f1632d425990ed1399024e25a802c80eb05c411e844b224e2b3c03a833e812301ec241402b8ee600aa002c0051c8d023e002860c810f00147274085800a2dd2041c00511f101e60028f3080e700142534071800a35da033c0051e05018600285c88083001421d81190a562c42019c03302dd00d6010852d158e025428685091ef100ce24785f3000e00cc01b807105ee00d4020806700c207dc24d80050982250c361886080cf001476a802100e6043c6578c470a4e15b42f68732808300cc03885f305ee008401b8007014e17ec03987550d5e010201ac03300e217cc17b8021006e001c01a87550d5e019c03c80a680cf17cc01b802100e200d43aa86af00660bdc0fb800700ce01e6039804080e3) (ReplayFast.packedGroup 5 0xce0038434805f001c2bf402b800e337a014c00716f1009e0038a40804b001c58c4023800e2932010c007154d00760038b948037001c5d84019800e2b72009c00715cd004600389d4801b001c4ef400b861e09ea003c00b003200840178a4f000e17ec3a68e3b0eaa192c0068a4b141628dc2c18c1b0ffe34a46a684c5000610b44ae80ae801700bc01180210036007400881f7000e0034005885515ca009403789bd0026000a012c023001a17ec3aa864b0042001c00d801103ee2154569912315c9008e010801b003a00440fb8019000e17ec3a78e8f002e396a010c19f0bf61d3471d801b003a0064003800d137a008425f8040804317ec3a78e8f003a006c00881f7137a00640128247064a1a1c0d0401b8032001c00d800b0bf61d3c3aa87591d1e1b4c32586e70046009c014802d00562e4459c80ef004100ae003800d0016006c0158af91582004e146801280570074192800d00363b6c05e81f7166e306c00984c5050a198a014c019001a17ec3a68e3b000e006c01e84b517222e3c3ff8b14804717ec3aa864b0e9e3a3c00c8007003605540fb802315f63b6c532402380a6001c006801b005200cc0158022806702bc8918a628053001c00d8ad9005628f2003c029003a0c7c0068033000e4414899844b047a01243c990c705022ed2019c613003b003400e80330052018a019c02f00660b4c0fb8037001a17ec3a78e8f1db605bc5d28d52803b006c00e80090075010e025807f00b500ee00d8708806f006c482803b00ba00da020ca3f148628243ff8a18807700ec00c800d00c631d4100850b01ea00dc2fd874f0da6116c0618085029a0a640168175096a08bc5218a091c56286201dc077006f00ec37f8037013900ee480800d001600ec22c907f183900ee01d80ed001a0b4c320800b0be606645048a130002414417987550642192c0439123015d00ee30782d303ee0034005801b14c62804322803b20fe0a145088793047a323402a859f1699008e037802315f100ee1048ef920a1008e8918ad8801b00ec00d801d001a09d401d80230012025201ec01b096a2b62011c03b001a00f4152884f05520a9c14c85c70bf61d64373874f1d1e002c0298027056207dc169800509b2317c01140278036299451084311421008e15981091d19003601e82a9054e0a9414c85c70bf61d3c369803b0a22006c2f9816f19a22adc4bb8023001a0c9487980270c7208bc5e9830702c21df201fc06110be227c1d0831d113e08f4039403d8a22019c63280950077144488b803b08b6004401e807110e900f601d803f222e144407a884907aa030c020848f002200842f9803c8083))) (q (q (ReplayFast.packedGroup 3 0xd2002c46d22bd00060028613063e060c1e18091069e08f403d808b0ace403c02382f3000237a4675826503be3a840218cae800b0c7c0288053003e00a40b4816d0036002c1868005005600841a5895708c62d4c2f7803e8043007c6f8875d006d006e02884871b4a014401482a5005e014c0168767051e1604259801b000630ec010402d9cee014401182990052014c639802b803e00c4241402980a2121c01584b5005100ae01c802b005900e602880530cf100de01c8816805312cc014402d895600b2017c171005900ae22b802c8047007401384bf002e008a00ec02f090e00aa007c01d097e006a003c007001d) (ReplayFast.packedGroup 2 0xe00380028017004c25f801880130024002816e801318bc061808e800f12fc0124005800a12242438032800b0054245848900120bdc70f84890ade122c244800905ee1224002848b000e113c23783bb090e00cc21f80811a3a32ac0a48d8c800b122424580050012113c00b860520920bdc046856d08da)) (q (ReplayFast.packedGroup 1 0x16400e8009001e00040058007000612fc195802300221b840064011864a128a006c32b1dc20032003c0030002009c00c832b064a128c3708ee10021) (ReplayFast.packedGroup 0 0xd1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27795 : (runProg 6 (evenMask 217) (s27795,get4 s27795 0) p27795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h80 h84 h86 h90 h100 h102 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u86 Z2807 86) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4427 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z897 86),(R Z5321 u90 90),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1947 u54 54),Z6398,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u108 Z3114 108),(R Z7725 u52 52),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4784 u90 90),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u71 Z1174 71),Z5436,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6790 u80 80),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3425⟩,⟨⟨(R u65 Z424 65),(R Z4944 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5588 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2497 108),(R (R Z7072 u28 28) u80 80),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3658⟩,⟨⟨Z651,(R (R (R Z5077 u84 84) u90 90) u102 102),Z651,Z651⟩,⟨(R Z1656 u80 80),(R Z5727 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2825,(R Z7437 u80 80),Z2825,Z2825⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4506 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z5346 u90 90),Z971,Z971⟩,⟨(R u71 Z2016 71),(R (R Z6562 u28 28) u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3257,Z7769,Z3257,Z3257⟩⟩,⟨⟨(R u86 Z287 86),(R Z4814 u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u57 Z1245 57),Z5465,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z6834,Z2310,Z2310⟩,Z3489⟩,⟨⟨Z484,(R Z4967 u100 100),Z484,Z484⟩,⟨(R u126 (R u86 Z1541 86) 126),Z5611,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7136 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3757⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5102 u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),Z5768,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2888 56),(R (R Z7481 u52 52) u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4631,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1103 86),(R (R Z5371 u90 90) u102 102),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6733 u80 80),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3321⟩,⟨⟨(R u71 Z329 71),(R Z4848 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),Z5515,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6868,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3563⟩,⟨⟨Z546,(R Z4992 u100 100),Z546,Z546⟩,⟨Z1583,(R (R Z5657 u100 100) u102 102),Z1583,Z1583⟩,⟨Z2643,Z7210,Z2643,Z2643⟩,Z3829⟩,⟨⟨(R Z754 u80 80),(R (R Z5128 u84 84) u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5837,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2957 121),(R Z7550 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4736,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5402 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6756,Z2136,Z2136⟩,Z3375⟩,⟨⟨(R u71 Z361 71),Z4903,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,Z5543,Z1390,Z1390⟩,⟨Z2437,Z6985,Z2437,Z2437⟩,Z3615⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨Z1605,(R Z5688 u100 100),Z1605,Z1605⟩,⟨Z2665,(R Z7276 u52 52),Z2665,Z2665⟩,Z3880⟩,⟨⟨(R u1 Z825 1),(R Z5156 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6074,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z3046 121),Z7607,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4439,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R Z5329 u90 90) u102 102),Z926,Z926⟩,⟨(R u7 Z1986 7),(R Z6442 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3203 126),(R (R Z7739 u28 28) u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4792 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1189 56),(R Z5444 u100 100),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6804 u52 52),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3434⟩,⟨⟨Z440,(R Z4950 u90 90),Z440,Z440⟩,⟨(R Z1473 u61 61),(R Z5593 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2535 121),Z7088,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩,⟨⟨(R u46 Z656 46),(R (R Z5082 u84 84) u90 90),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u1 Z1663 1),(R Z5733 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2833 56),(R (R Z7446 u28 28) u80 80),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4523 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5353 u90 90) u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R Z6646 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3261 u125 125),Z7798,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4825,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),Z5472,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6841 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3500⟩,⟨⟨(R Z490 u90 90),Z4972,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1554,Z5625,Z1554,Z1554⟩,⟨Z2596,Z7149,Z2596,Z2596⟩,Z3776⟩,⟨⟨(R u7 Z714 7),(R Z5107 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,Z5774,Z1714,Z1714⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7499 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1113 86),(R Z5376 u90 90),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2083,Z6739,Z2083,Z2083⟩,Z3333⟩,⟨⟨(R u71 Z333 71),(R Z4858 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,(R Z5524 u100 100),Z1369,Z1369⟩,⟨Z2411,Z6877,Z2411,Z2411⟩,Z3570⟩,⟨⟨Z557,(R Z4997 u100 100),Z557,Z557⟩,⟨Z1589,(R Z5664 u100 100),Z1589,Z1589⟩,⟨Z2647,Z7222,Z2647,Z2647⟩,Z3835⟩,⟨⟨Z774,(R (R Z5136 u84 84) u100 100),Z774,Z774⟩,⟨Z1768,Z5852,Z1768,Z1768⟩,⟨(R (R u121 Z2964 121) u125 125),Z7581,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4285 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4741,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5417 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2166 108),(R Z6762 u52 52),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3382⟩,⟨⟨(R u71 Z367 71),(R (R Z4909 u84 84) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1426,Z5550,Z1426,Z1426⟩,⟨Z2441,(R Z6995 u28 28),Z2441,Z2441⟩,Z3620⟩,⟨⟨Z628,Z5034,Z628,Z628⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5696 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7322 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3884⟩,⟨⟨(R u65 Z847 65),(R Z5171 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u53 53),(R Z6162 u52 52),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7650 u28 28) u52 52),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4474 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R Z5334 u90 90),Z942,Z942⟩,⟨(R u7 Z1993 7),Z6506,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3231,(R Z7745 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4800,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u22 22),(R Z5449 u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6813,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3446⟩,⟨⟨Z459,(R Z4954 u100 100),Z459,Z459⟩,⟨Z1490,(R Z5600 u102 102),Z1490,Z1490⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7100,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3691⟩,⟨⟨(R u46 Z665 46),(R Z5089 u84 84),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1675 1),(R Z5742 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2862 117),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4546 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1044 u22 22),(R (R Z5358 u90 90) u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u56 Z2036 56),(R Z6710 u52 52),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3294 126),(R Z7848 u52 52),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4831,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5488,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6847 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3517⟩,⟨⟨Z514,(R Z4980 u102 102),Z514,Z514⟩,⟨Z1566,Z5632,Z1566,Z1566⟩,⟨(R Z2611 u118 118),(R Z7156 u52 52),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3786⟩,⟨⟨(R u7 Z722 7),(R (R Z5115 u84 84) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z5788,Z1729,Z1729⟩,⟨(R u57 Z2947 57),(R Z7520 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4146 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z5390 u90 90),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u121 Z2115 121),Z6745,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3351⟩,⟨⟨(R u7 Z337 7),Z4867,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R Z5531 u100 100),Z1375,Z1375⟩,⟨(R Z2427 u43 43),Z6925,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3589⟩,⟨⟨(R u108 Z576 108),(R Z5004 u102 102),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1595,(R Z5670 u100 100),Z1595,Z1595⟩,⟨Z2656,(R Z7249 u28 28),Z2656,Z2656⟩,Z3860⟩,⟨⟨Z779,(R (R Z5141 u84 84) u102 102),Z779,Z779⟩,⟨(R Z1791 u43 43),Z5962,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z3018,(R Z7589 u28 28),Z3018,Z3018⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z141,Z4749,Z141,Z141⟩,⟨(R u71 Z1158 71),Z5423,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6779 u80 80),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3388⟩,⟨⟨(R u1 Z389 1),(R Z4915 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5566,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2451,(R Z7029 u52 52),Z2451,Z2451⟩,Z3641⟩,⟨⟨Z635,Z5040,Z635,Z635⟩,⟨Z1634,(R Z5709 u102 102),Z1634,Z1634⟩,⟨(R u117 Z2757 117),(R Z7404 u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3923⟩,⟨⟨(R u65 Z854 65),(R Z5192 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),(R Z6286 u52 52),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7690 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4374 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4490 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R Z5341 u90 90) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2007 71),Z6530,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7751 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z268 u22 22),Z4807,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1235,(R Z5456 u102 102),Z1235,Z1235⟩,⟨(R u108 Z2287 108),Z6824,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3471⟩,⟨⟨Z473,Z4959,Z473,Z473⟩,⟨(R Z1498 u125 125),(R Z5606 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7128 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3750⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5094 u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1695 65),Z5762,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2866 117),(R Z7463 u80 80),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4570,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1054 86),(R (R Z5365 u90 90) u102 102),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R u56 Z2047 56),Z6724,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z325 71),(R (R Z4838 u100 100) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5510 u102 102),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6861 u52 52),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3524⟩,⟨⟨(R u107 Z529 107),Z4985,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1579,Z5642,Z1579,Z1579⟩,⟨(R Z2634 u52 52),(R Z7195 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3823⟩,⟨⟨(R u71 Z745 71),(R Z5120 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z5822,Z1746,Z1746⟩,⟨(R u121 Z2952 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u86 Z1128 86) u118 118),(R Z5396 u90 90),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6750,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3357⟩,⟨⟨(R u7 Z341 7),Z4883,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1386,(R Z5536 u102 102),Z1386,Z1386⟩,⟨Z2431,Z6954,Z2431,Z2431⟩,Z3609⟩,⟨⟨(R u108 Z587 108),(R Z5011 u102 102),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1601,(R Z5682 u100 100),Z1601,Z1601⟩,⟨Z2661,Z7265,Z2661,Z2661⟩,Z3864⟩,⟨⟨Z811,(R Z5149 u84 84),Z811,Z811⟩,⟨Z1819,Z5986,Z1819,Z1819⟩,⟨(R u57 Z3029 57),(R Z7594 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4319⟩⟩,⟨⟨⟨Z164,(R (R Z4757 u84 84) u102 102),Z164,Z164⟩,⟨(R u71 Z1167 71),(R Z5431 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6784 u80 80),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3415⟩,⟨⟨(R u65 Z415 65),(R Z4939 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1445 u84 84),Z5572,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u46 Z2469 46),Z7048,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3647⟩,⟨⟨Z646,(R (R Z5073 u84 84) u90 90),Z646,Z646⟩,⟨Z1643,(R Z5715 u102 102),Z1643,Z1643⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7418 u80 80),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3955⟩,⟨⟨Z873,(R (R Z5316 u90 90) u102 102),Z873,Z873⟩,⟨Z1931,Z6358,Z1931,Z1931⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7705,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4429,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z909 86),(R Z5326 u90 90),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1977,Z6406,Z1977,Z1977⟩,⟨(R u108 Z3117 108),(R Z7733 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4788 u90 90) u102 102),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u71 Z1175 71),Z5437,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2228 107),(R (R Z6791 u52 52) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3427⟩,⟨⟨(R u65 Z427 65),(R Z4945 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5590 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7075 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3661⟩,⟨⟨Z652,(R (R Z5078 u84 84) u90 90),Z652,Z652⟩,⟨(R Z1657 u80 80),(R Z5730 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u56 Z2830 56),(R (R Z7442 u52 52) u80 80),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4510 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z5347 u90 90),Z973,Z973⟩,⟨(R u71 Z2018 71),(R Z6594 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3258 u125 125),Z7771,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4815 u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u57 Z1248 57),Z5466,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,(R Z6837 u52 52),Z2334,Z2334⟩,Z3491⟩,⟨⟨(R Z487 u90 90),(R Z4968 u102 102),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u126 Z1542 126),Z5612,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7138,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3760⟩,⟨⟨(R u7 Z707 7),(R (R Z5103 u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5769,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7491 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1105 86),(R (R Z5372 u90 90) u102 102),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6735,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,Z3322⟩,⟨⟨(R u71 Z330 71),(R Z4852 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),Z5519,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6869,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3564⟩,⟨⟨Z547,(R Z4994 u100 100),Z547,Z547⟩,⟨Z1585,(R (R Z5658 u100 100) u102 102),Z1585,Z1585⟩,⟨Z2644,(R Z7213 u52 52),Z2644,Z2644⟩,Z3830⟩,⟨⟨Z764,(R (R Z5130 u84 84) u100 100),Z764,Z764⟩,⟨(R Z1762 u100 100),Z5838,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2961 121),(R Z7559 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4271 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5403 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2141 46),Z6757,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3376⟩,⟨⟨(R u71 Z363 71),(R (R Z4905 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,Z5544,Z1391,Z1391⟩,⟨(R u107 Z2438 107),(R Z6992 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3616⟩,⟨⟨Z609,Z5020,Z609,Z609⟩,⟨Z1606,(R Z5691 u100 100),Z1606,Z1606⟩,⟨Z2694,(R Z7285 u52 52),Z2694,Z2694⟩,Z3881⟩,⟨⟨(R u65 Z840 65),(R Z5165 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6094 u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7613,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4447,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z928,(R Z5330 u90 90),Z928,Z928⟩,⟨(R u7 Z1987 7),(R Z6494 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),(R Z7741 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4797 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1191 56),(R Z5446 u100 100),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6808 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3441⟩,⟨⟨Z452,(R Z4951 u90 90),Z452,Z452⟩,⟨Z1484,(R Z5596 u100 100),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7090,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3672⟩,⟨⟨Z657,(R (R Z5083 u84 84) u90 90),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5736 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2834 56),(R (R Z7447 u28 28) u80 80),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4526 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5355 u90 90) u100 100),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),(R Z6666 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3263 u125 125),(R Z7801 u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4826 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z5481,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6843 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3501⟩,⟨⟨(R Z491 u90 90),Z4973,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1557,Z5626,Z1557,Z1557⟩,⟨Z2602,(R Z7150 u52 52),Z2602,Z2602⟩,Z3778⟩,⟨⟨(R u7 Z716 7),(R Z5108 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,Z5778,Z1723,Z1723⟩,⟨(R u57 Z2939 57),(R Z7512 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4667,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1114 86),(R Z5377 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2089 57),Z6740,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335⟩,⟨⟨Z334,Z4860,Z334,Z334⟩,⟨Z1370,(R Z5525 u100 100),Z1370,Z1370⟩,⟨(R Z2423 u43 43),(R Z6891 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3572⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5000 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1590,(R Z5665 u100 100),Z1590,Z1590⟩,⟨Z2649,Z7241,Z2649,Z2649⟩,Z3854⟩,⟨⟨Z775,(R (R Z5137 u84 84) u100 100),Z775,Z775⟩,⟨(R Z1787 u43 43),Z5856,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7583,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4743,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5419 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z6769 u28 28),Z2171,Z2171⟩,Z3384⟩,⟨⟨(R u71 Z370 71),(R (R Z4910 u84 84) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1427,Z5559,Z1427,Z1427⟩,⟨Z2443,(R (R Z6999 u28 28) u52 52),Z2443,Z2443⟩,Z3632⟩,⟨⟨Z629,Z5035,Z629,Z629⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5697 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7357 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3886⟩,⟨⟨(R u65 Z849 65),(R Z5172 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u53 53),Z6190,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z3057 121),Z7668,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4482 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z5335 u90 90),Z943,Z943⟩,⟨(R u7 Z1995 7),Z6510,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7746 u28 28) u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4801 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1210 86),(R Z5452 u100 100),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u108 Z2280 108),(R Z6816 u52 52),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3449⟩,⟨⟨Z462,(R Z4955 u102 102),Z462,Z462⟩,⟨(R Z1495 u125 125),(R Z5601 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2547 121),Z7102,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3692⟩,⟨⟨Z683,(R (R Z5090 u84 84) u100 100),Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z5745 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2863 117),(R (R Z7452 u28 28) u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4547 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5361 u90 90) u100 100),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u56 Z2042 56),Z6713,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z321 71),Z4832,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5492,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6851,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3519⟩,⟨⟨(R Z515 u43 43),Z4981,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1571,Z5633,Z1571,Z1571⟩,⟨(R Z2612 u118 118),(R Z7165 u52 52),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3787⟩,⟨⟨(R u7 Z723 7),(R (R Z5116 u84 84) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,Z5817,Z1734,Z1734⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7522 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4702,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z5391 u90 90),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u121 Z2117 121),(R Z6746 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3352⟩,⟨⟨(R u7 Z338 7),Z4876,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,(R Z5532 u102 102),Z1378,Z1378⟩,⟨(R u107 Z2428 107),(R (R Z6936 u28 28) u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3591⟩,⟨⟨(R u108 Z581 108),(R Z5005 u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1597,(R Z5671 u100 100),Z1597,Z1597⟩,⟨Z2658,(R Z7250 u28 28),Z2658,Z2658⟩,Z3861⟩,⟨⟨Z780,(R (R Z5142 u84 84) u102 102),Z780,Z780⟩,⟨(R u107 Z1802 107),(R Z5970 u80 80),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u57 Z3019 57),(R Z7590 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨Z161,Z4750,Z161,Z161⟩,⟨(R u71 Z1161 71),Z5424,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6780 u80 80),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3390⟩,⟨⟨(R u1 Z392 1),(R Z4920 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5567,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,Z7042,Z2454,Z2454⟩,Z3642⟩,⟨⟨Z638,Z5041,Z638,Z638⟩,⟨Z1637,(R Z5710 u102 102),Z1637,Z1637⟩,⟨(R u117 Z2758 117),(R Z7406 u80 80),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z5313 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u102 102),(R Z6322 u80 80),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3071,(R Z7692 u28 28),Z3071,Z3071⟩,(R Z4375 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4492 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z5342 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2010 71),(R Z6538 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3245,(R (R Z7752 u28 28) u52 52),Z3245,Z3245⟩⟩,⟨⟨Z269,Z4811,Z269,Z269⟩,⟨(R u57 Z1239 57),(R Z5457 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6829 u28 28),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3472⟩,⟨⟨Z477,Z4960,Z477,Z477⟩,⟨(R u126 Z1530 126),(R Z5607 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2560,(R Z7130 u28 28),Z2560,Z2560⟩,Z3753⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5095 u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1698 65),Z5763,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2868,(R (R Z7466 u52 52) u80 80),Z2868,Z2868⟩,Z4067⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4571,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5366 u90 90) u102 102),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u56 Z2049 56),Z6726,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3317⟩,⟨⟨(R u71 Z326 71),(R Z4842 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,Z5511,Z1355,Z1355⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6862,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3545⟩,⟨⟨(R u107 Z535 107),Z4989,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1580,(R (R Z5653 u100 100) u102 102),Z1580,Z1580⟩,⟨(R Z2635 u52 52),(R Z7197 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3826⟩,⟨⟨(R u71 Z746 71),(R Z5121 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z5823,Z1758,Z1758⟩,⟨(R u121 Z2953 121),Z7532,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4730,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R Z5397 u90 90),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6751,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3359⟩,⟨⟨(R u7 Z342 7),Z4887,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1387,(R Z5537 u102 102),Z1387,Z1387⟩,⟨(R u107 Z2433 107),(R Z6961 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3611⟩,⟨⟨(R u108 Z588 108),Z5013,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1602,(R Z5685 u100 100),Z1602,Z1602⟩,⟨Z2662,Z7267,Z2662,Z2662⟩,Z3866⟩,⟨⟨(R u1 Z814 1),(R Z5150 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z6010,Z1822,Z1822⟩,⟨(R u57 Z3031 57),(R (R Z7595 u28 28) u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4321 u100 100)⟩⟩,⟨⟨⟨Z166,(R Z4758 u84 84),Z166,Z166⟩,⟨(R u71 Z1169 71),(R Z5432 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6785 u80 80),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3418⟩,⟨⟨(R u65 Z418 65),(R (R Z4940 u90 90) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5576,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7051 u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3649⟩,⟨⟨Z647,(R (R Z5074 u84 84) u90 90),Z647,Z647⟩,⟨Z1650,(R Z5716 u102 102),Z1650,Z1650⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7421 u52 52) u80 80),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3974⟩,⟨⟨Z879,(R Z5317 u90 90),Z879,Z879⟩,⟨(R u46 Z1933 46),Z6374,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7707,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4431,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5327 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z6410 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3119,(R Z7734 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z194,(R Z4789 u90 90),Z194,Z194⟩,⟨Z1182,Z5441,Z1182,Z1182⟩,⟨(R u107 Z2241 107),(R Z6796 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3428⟩,⟨⟨(R u65 Z430 65),(R Z4946 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5591 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,(R Z7077 u80 80),Z2507,Z2507⟩,Z3663⟩,⟨⟨Z653,(R (R Z5080 u84 84) u90 90),Z653,Z653⟩,⟨(R Z1658 u80 80),(R Z5731 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 Z2831 56),(R (R Z7444 u28 28) u80 80),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4004 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4513 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z5351 u90 90),Z976,Z976⟩,⟨(R u71 Z2019 71),Z6610,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3259 u125 125),Z7777,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z295 u102 102),Z4816,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 Z1274 121),Z5467,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,(R Z6839 u28 28),Z2336,Z2336⟩,Z3495⟩,⟨⟨Z488,Z4969,Z488,Z488⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5615,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2589,Z7145,Z2589,Z2589⟩,Z3762⟩,⟨⟨(R u7 Z710 7),(R (R Z5104 u84 84) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z5772,Z1706,Z1706⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7494,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1107 86),(R Z5374 u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6737,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3326⟩,⟨⟨(R u71 Z331 71),(R Z4853 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R (R Z5521 u100 100) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z6875,Z2401,Z2401⟩,Z3566⟩,⟨⟨Z548,(R Z4995 u100 100),Z548,Z548⟩,⟨Z1586,(R (R Z5661 u100 100) u102 102),Z1586,Z1586⟩,⟨Z2645,(R Z7217 u28 28),Z2645,Z2645⟩,Z3832⟩,⟨⟨Z770,(R (R Z5131 u84 84) u100 100),Z770,Z770⟩,⟨(R Z1763 u102 102),Z5842,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2962 121),(R Z7568 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4272 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4738,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5407 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6759,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3378⟩,⟨⟨(R u71 Z364 71),(R Z4906 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1392,Z5546,Z1392,Z1392⟩,⟨(R u107 Z2439 107),(R Z6993 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3617⟩,⟨⟨Z620,Z5029,Z620,Z620⟩,⟨Z1614,(R Z5692 u100 100),Z1614,Z1614⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z7297 u28 28) u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3882⟩,⟨⟨(R u65 Z843 65),(R Z5166 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨(R u121 Z3048 121),(R Z7616 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4467,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R Z5332 u90 90),Z938,Z938⟩,⟨(R u7 Z1990 7),Z6498,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R Z7742 u28 28),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4798 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1200 56),(R Z5447 u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6810,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3443⟩,⟨⟨Z453,Z4952,Z453,Z453⟩,⟨Z1485,(R Z5597 u100 100),Z1485,Z1485⟩,⟨(R u121 Z2541 121),(R Z7093 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R u46 Z659 46),(R (R Z5087 u84 84) u90 90),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u1 Z1672 1),(R Z5737 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2842,(R (R Z7448 u28 28) u80 80),Z2842,Z2842⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4531 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5356 u90 90) u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2030,(R Z6682 u52 52),Z2030,Z2030⟩,⟨(R u126 Z3291 126),(R Z7810 u52 52),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4827 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),Z5482,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6845 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3505⟩,⟨⟨(R Z492 u90 90),Z4977,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1558,Z5627,Z1558,Z1558⟩,⟨(R Z2607 u118 118),Z7153,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3780⟩,⟨⟨(R u7 Z719 7),(R Z5109 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z5781,Z1724,Z1724⟩,⟨(R u57 Z2941 57),Z7515,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1116 86),(R Z5380 u90 90),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2093 57),Z6741,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3339⟩,⟨⟨(R u7 Z335 7),Z4862,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R Z5526 u100 100),Z1372,Z1372⟩,⟨Z2425,Z6910,Z2425,Z2425⟩,Z3575⟩,⟨⟨Z574,(R Z5001 u100 100),Z574,Z574⟩,⟨Z1591,(R Z5666 u100 100),Z1591,Z1591⟩,⟨Z2651,Z7243,Z2651,Z2651⟩,Z3858⟩,⟨⟨Z776,(R (R Z5138 u84 84) u102 102),Z776,Z776⟩,⟨Z1788,Z5862,Z1788,Z1788⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7586 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4744,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5420 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2177 108),Z6772,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3385⟩,⟨⟨(R Z386 u80 80),(R Z4911 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1430,Z5560,Z1430,Z1430⟩,⟨(R u107 Z2444 107),Z7011,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3633⟩,⟨⟨Z631,Z5036,Z631,Z631⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5700 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7378,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3895⟩,⟨⟨(R u65 Z851 65),(R Z5177 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1909 117),Z6206,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7688 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4483 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,(R Z5339 u90 90),Z954,Z954⟩,⟨(R u7 Z1996 7),Z6514,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7747 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4802 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1222 86),(R Z5453 u100 100),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u108 Z2281 108),(R Z6819 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3469⟩,⟨⟨Z467,Z4956,Z467,Z467⟩,⟨(R Z1496 u125 125),(R Z5602 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2548 121),(R Z7105 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩,⟨⟨Z684,(R (R Z5091 u84 84) u102 102),Z684,Z684⟩,⟨(R u65 Z1692 65),(R Z5752 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2864 117),(R Z7454 u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨Z35,Z4559,Z35,Z35⟩,⟨(R Z1049 u53 53),(R (R Z5362 u90 90) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u56 Z2044 56),(R Z6716 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z322 71),Z4836,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5498,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6858,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3521⟩,⟨⟨(R Z518 u43 43),Z4983,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1572,Z5636,Z1572,Z1572⟩,⟨Z2613,(R Z7170 u52 52),Z2613,Z2613⟩,Z3789⟩,⟨⟨(R u7 Z725 7),(R Z5117 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,Z5818,Z1735,Z1735⟩,⟨(R u121 Z2949 121),(R Z7524 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4703,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u86 Z1126 86) u118 118),(R Z5392 u90 90),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u121 Z2119 121),Z6747,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353⟩,⟨⟨(R u7 Z339 7),Z4881,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,(R Z5534 u102 102),Z1379,Z1379⟩,⟨Z2429,(R Z6939 u80 80),Z2429,Z2429⟩,Z3593⟩,⟨⟨(R u108 Z582 108),(R Z5006 u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1598,(R Z5680 u100 100),Z1598,Z1598⟩,⟨Z2659,(R Z7252 u28 28),Z2659,Z2659⟩,Z3862⟩,⟨⟨Z782,(R (R Z5146 u84 84) u102 102),Z782,Z782⟩,⟨(R u107 Z1805 107),Z5974,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z3020 57),(R Z7591 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4755 u84 84),Z162,Z162⟩,⟨(R u71 Z1163 71),Z5425,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6782 u80 80),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3412⟩,⟨⟨(R u1 Z395 1),(R Z4937 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1443 u90 90),Z5570,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u46 Z2458 46),(R Z7043 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3644⟩,⟨⟨Z641,Z5042,Z641,Z641⟩,⟨Z1639,(R Z5711 u102 102),Z1639,Z1639⟩,⟨(R u117 Z2761 117),(R (R Z7413 u28 28) u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z3931 u102 102)⟩,⟨⟨Z859,(R Z5314 u90 90),Z859,Z859⟩,⟨Z1925,(R (R Z6342 u52 52) u80 80),Z1925,Z1925⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7694 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4379 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4494 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5344 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2012 71),(R Z6542 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3246,(R Z7760 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R Z270 u22 22),Z4812,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u57 Z1242 57),(R Z5458 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z6831,Z2295,Z2295⟩,Z3475⟩,⟨⟨Z479,Z4964,Z479,Z479⟩,⟨(R u126 (R u86 Z1535 86) 126),Z5609,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7132 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3754⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5096 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1700 65),Z5766,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2869,(R Z7469 u80 80),Z2869,Z2869⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4583,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5367 u90 90) u102 102),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2052,Z6731,Z2052,Z2052⟩,Z3318⟩,⟨⟨(R u71 Z327 71),(R Z4844 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,Z5513,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6864,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3547⟩,⟨⟨(R u107 Z538 107),Z4990,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1581,(R (R Z5655 u100 100) u102 102),Z1581,Z1581⟩,⟨Z2640,(R (R Z7200 u52 52) u80 80),Z2640,Z2640⟩,Z3827⟩,⟨⟨(R u71 Z748 71),(R Z5126 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5827,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u121 Z2955 121),(R Z7544 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4733 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R Z5398 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6753,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372⟩,⟨⟨(R u7 Z343 7),Z4889,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,(R Z5540 u102 102),Z1388,Z1388⟩,⟨(R u107 Z2434 107),Z6964,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3613⟩,⟨⟨(R u108 Z592 108),Z5014,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1603,(R Z5686 u100 100),Z1603,Z1603⟩,⟨Z2663,(R Z7270 u52 52),Z2663,Z2663⟩,Z3868⟩,⟨⟨(R u1 Z817 1),(R Z5151 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,(R Z6022 u52 52),Z1825,Z1825⟩,⟨(R u57 Z3033 57),(R Z7596 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4761 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1171 71),Z5433,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6786 u80 80),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3422⟩,⟨⟨(R u65 Z421 65),(R (R Z4941 u90 90) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,Z5586,Z1447,Z1447⟩,⟨(R u108 Z2485 108),(R Z7058 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3651⟩,⟨⟨Z649,(R (R Z5075 u84 84) u90 90),Z649,Z649⟩,⟨(R Z1653 u80 80),(R Z5725 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7427 u80 80),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z3978 u84 84)⟩,⟨⟨Z884,(R Z5319 u90 90),Z884,Z884⟩,⟨(R u46 Z1935 46),Z6382,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u108 Z3105 108),Z7713,(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4432,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5328 u90 90) u100 100),Z917,Z917⟩,⟨(R u7 Z1984 7),Z6422,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3200 126),(R Z7736 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4791 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,(R (R Z5443 u100 100) u102 102),Z1187,Z1187⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6801,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3430⟩,⟨⟨(R u65 Z431 65),(R Z4947 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5592 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z7080 u52 52) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨Z654,(R (R Z5081 u84 84) u90 90),Z654,Z654⟩,⟨Z1659,(R Z5732 u102 102),Z1659,Z1659⟩,⟨(R u56 Z2832 56),(R (R Z7445 u28 28) u80 80),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4006 u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4515 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R (R (R Z5352 u90 90) u100 100) u102 102),Z982,Z982⟩,⟨(R u71 Z2021 71),(R Z6622 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3260 u125 125),(R Z7780 u52 52),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4819,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),Z5471,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,(R Z6840 u28 28),Z2339,Z2339⟩,Z3498⟩,⟨⟨(R Z489 u90 90),Z4971,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1553,Z5616,Z1553,Z1553⟩,⟨Z2590,Z7147,Z2590,Z2590⟩,Z3763⟩,⟨⟨(R u7 Z713 7),(R Z5105 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z5773,Z1712,Z1712⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7496,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4655,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1108 86),(R Z5375 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6738 u28 28),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,Z3328⟩,⟨⟨(R u71 Z332 71),(R Z4857 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,(R Z5522 u100 100),Z1368,Z1368⟩,⟨Z2404,(R Z6876 u52 52),Z2404,Z2404⟩,Z3568⟩,⟨⟨Z551,(R Z4996 u100 100),Z551,Z551⟩,⟨Z1588,(R (R Z5662 u100 100) u102 102),Z1588,Z1588⟩,⟨Z2646,Z7220,Z2646,Z2646⟩,Z3833⟩,⟨⟨Z771,(R (R Z5132 u84 84) u100 100),Z771,Z771⟩,⟨(R (R Z1764 u100 100) u102 102),Z5845,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 Z2963 121),(R Z7578 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4739 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5411 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2164 108),Z6761,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3380⟩,⟨⟨(R u71 Z366 71),(R Z4908 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,Z5549,Z1393,Z1393⟩,⟨(R u107 Z2440 107),(R Z6994 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3619⟩,⟨⟨Z621,Z5030,Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5693 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7300 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3883⟩,⟨⟨(R u65 Z845 65),(R Z5167 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z6142,Z1893,Z1893⟩,⟨(R u121 Z3055 121),(R Z7625 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4470 u100 100) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z5333 u90 90),Z940,Z940⟩,⟨(R u7 Z1992 7),Z6502,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3211,(R Z7743 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4799,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1202 56),(R Z5448 u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6811,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3445⟩,⟨⟨Z456,Z4953,Z456,Z456⟩,⟨Z1487,(R Z5598 u102 102),Z1487,Z1487⟩,⟨(R u121 Z2542 121),(R Z7097 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨Z663,(R Z5088 u84 84),Z663,Z663⟩,⟨(R u1 Z1674 1),(R Z5738 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2851 u53 53),(R (R Z7450 u28 28) u80 80),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4535 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5357 u90 90) u100 100),Z1023,Z1023⟩,⟨Z2035,(R Z6702 u52 52),Z2035,Z2035⟩,⟨(R u126 Z3293 126),(R Z7825 u52 52),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4828,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1282 u90 90),Z5487,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6846 u28 28) u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3512⟩,⟨⟨Z499,(R Z4979 u100 100),Z499,Z499⟩,⟨Z1560,Z5631,Z1560,Z1560⟩,⟨(R Z2608 u118 118),Z7155,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3784⟩,⟨⟨(R u7 Z720 7),(R Z5114 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z5782,Z1726,Z1726⟩,⟨(R u57 Z2946 57),Z7517,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4676,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1119 86),(R Z5381 u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6743,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3341⟩,⟨⟨(R u7 Z336 7),Z4866,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,(R Z5530 u100 100),Z1373,Z1373⟩,⟨(R Z2426 u43 43),(R Z6922 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3579⟩,⟨⟨Z575,(R Z5002 u102 102),Z575,Z575⟩,⟨Z1592,(R Z5667 u100 100),Z1592,Z1592⟩,⟨Z2655,(R Z7248 u28 28),Z2655,Z2655⟩,Z3859⟩,⟨⟨Z777,(R (R Z5140 u84 84) u102 102),Z777,Z777⟩,⟨(R Z1790 u43 43),Z5958,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7588 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4745,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),Z5421,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u110 110),Z6774,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3386⟩,⟨⟨Z387,(R Z4914 u84 84),Z387,Z387⟩,⟨Z1439,Z5565,Z1439,Z1439⟩,⟨(R u107 Z2446 107),Z7017,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3635⟩,⟨⟨Z632,Z5037,Z632,Z632⟩,⟨Z1633,(R Z5707 u100 100),Z1633,Z1633⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7398 u80 80),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5182 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1911 117),(R Z6226 u52 52),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z3059 121),(R Z7689 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4486 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R (R Z5340 u90 90) u100 100),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z6526 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7749 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z247,Z4803,Z247,Z247⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5454 u102 102),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 Z2284 108),Z6822,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3470⟩,⟨⟨Z470,Z4958,Z470,Z470⟩,⟨(R Z1497 u125 125),(R Z5603 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7121,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3708⟩,⟨⟨Z695,(R Z5092 u84 84),Z695,Z695⟩,⟨(R u65 Z1694 65),Z5761,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2865 117),(R Z7461 u80 80),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4057 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4562,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5363 u90 90) u102 102),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u56 Z2046 56),Z6723,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z324 71),Z4837,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5509 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6860,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3522⟩,⟨⟨(R Z519 u43 43),Z4984,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1574,Z5638,Z1574,Z1574⟩,⟨Z2632,(R (R Z7192 u28 28) u80 80),Z2632,Z2632⟩,Z3818⟩,⟨⟨(R u71 Z742 71),(R Z5119 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1738,Z5821,Z1738,Z1738⟩,⟨(R u121 Z2951 121),(R Z7526 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4704,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z5395 u90 90),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6749 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3355⟩,⟨⟨(R u7 Z340 7),Z4882,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R Z5535 u102 102),Z1381,Z1381⟩,⟨Z2430,(R Z6941 u80 80),Z2430,Z2430⟩,Z3594⟩,⟨⟨Z586,(R Z5010 u102 102),Z586,Z586⟩,⟨Z1600,(R Z5681 u100 100),Z1600,Z1600⟩,⟨Z2660,(R (R Z7255 u28 28) u52 52),Z2660,Z2660⟩,Z3863⟩,⟨⟨Z783,(R (R Z5147 u84 84) u102 102),Z783,Z783⟩,⟨(R Z1814 u100 100),Z5978,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3022 57),(R Z7592 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4315⟩⟩,⟨⟨⟨Z163,(R (R Z4756 u84 84) u100 100),Z163,Z163⟩,⟨(R u71 Z1165 71),Z5429,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z6783 u28 28) u80 80),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3413⟩,⟨⟨(R u1 Z398 1),(R Z4938 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5571,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2463,Z7046,Z2463,Z2463⟩,Z3645⟩,⟨⟨Z644,Z5056,Z644,Z644⟩,⟨Z1641,(R Z5712 u102 102),Z1641,Z1641⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7416 u80 80),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3947⟩,⟨⟨Z864,(R (R Z5315 u90 90) u100 100),Z864,Z864⟩,⟨Z1928,Z6350,Z1928,Z1928⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7695 u28 28) u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4495 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R Z5345 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2013 71),(R Z6550 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3255,(R (R Z7761 u28 28) u52 52),Z3255,Z3255⟩⟩,⟨⟨(R Z271 u22 22),Z4813,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u57 Z1244 57),(R Z5463 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2299 46),Z6832,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3488⟩,⟨⟨Z481,Z4966,Z481,Z481⟩,⟨(R u126 Z1536 126),Z5610,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7134 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R Z703 u110 110),(R Z5101 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),Z5767,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2876 u120 120),(R (R Z7472 u52 52) u80 80),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4587,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1067 117),(R (R Z5368 u90 90) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6732,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,Z3319⟩,⟨⟨(R u71 Z328 71),(R Z4847 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1361,Z5514,Z1361,Z1361⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6867 u52 52),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3548⟩,⟨⟨Z540,(R (R Z4991 u100 100) u102 102),Z540,Z540⟩,⟨Z1582,(R (R Z5656 u100 100) u102 102),Z1582,Z1582⟩,⟨Z2642,Z7208,Z2642,Z2642⟩,Z3828⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5831,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),Z7547,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4735 u90 90),Z88,Z88⟩,⟨(R u7 Z1135 7),(R Z5401 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z6754 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373⟩,⟨⟨(R u7 Z344 7),Z4893,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R Z5541 u102 102),Z1389,Z1389⟩,⟨Z2435,Z6966,Z2435,Z2435⟩,Z3614⟩,⟨⟨(R Z593 u80 80),Z5015,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1604,(R Z5687 u100 100),Z1604,Z1604⟩,⟨Z2664,Z7273,Z2664,Z2664⟩,Z3875⟩,⟨⟨(R u1 Z823 1),(R Z5155 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z6058,Z1831,Z1831⟩,⟨(R u121 Z3045 121),Z7605,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4323 u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4766 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1172 71),Z5435,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6788 u80 80),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3424⟩,⟨⟨(R u65 Z422 65),(R Z4942 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R (R Z5587 u100 100) u102 102),Z1461,Z1461⟩,⟨(R u108 Z2486 108),Z7063,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3656⟩,⟨⟨Z650,(R (R (R Z5076 u84 84) u90 90) u100 100),Z650,Z650⟩,⟨(R Z1655 u80 80),(R Z5726 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7434 u28 28) u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3990⟩,⟨⟨(R Z887 u22 22),(R Z5320 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1937,(R Z6394 u52 52),Z1937,Z1937⟩,⟨(R u108 Z3107 108),(R Z7716 u52 52),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4422 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27795 ok27795)
