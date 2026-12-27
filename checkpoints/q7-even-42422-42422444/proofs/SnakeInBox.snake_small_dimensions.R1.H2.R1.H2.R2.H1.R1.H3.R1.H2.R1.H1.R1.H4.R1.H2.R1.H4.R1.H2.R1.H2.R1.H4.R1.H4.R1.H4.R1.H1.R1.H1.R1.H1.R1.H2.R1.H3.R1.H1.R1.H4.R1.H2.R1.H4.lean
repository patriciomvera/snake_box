import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s29795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13422878792) (lf 90117) (lf 90117)) (node (lf 3288670217) (lf 1035947767908483112) (lf 3288670217) (lf 3288670217)) (node (lf 1695947) (lf 1130493676758532122) (lf 1695947) (lf 1695947)) (node (lf 679987) (lf 855785095008075808) (lf 679987) (lf 679987))) (node (node (lf 900799099506311300) (lf 116558433779736) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1532083) (lf 1053967664244621364) (lf 1532083) (lf 1532083)) (node (lf 15101239449) (lf 1130534360165761072) (lf 15101239449) (lf 15101239449)) (lf 1148555359906676926)) (node (node (lf 12013756563) (lf 109962706092076) (lf 12013756563) (lf 12013756563)) (node (lf 9371810785588751483038) (lf 8412697194487219961932) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321377) (lf 7305631303900850290696) (lf 15101321377) (lf 15101321377)) (lf 3506477)) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1103478674856214536) (lf 1630279) (lf 1630279)) (node (lf 13355992209000642732106) (lf 882786895388655636) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3424613))) (node (node (node (lf 1335431) (lf 17046683659) (lf 1335431) (lf 1335431)) (node (lf 11879686309) (lf 9150422824656682041388) (lf 11879686309) (lf 11879686309)) (node (lf 1843405) (lf 1130500274231050272) (lf 1843405) (lf 1843405)) (node (lf 958549) (lf 855785095410728998) (lf 958549) (lf 958549))) (node (node (lf 918828891648401540) (lf 918817891967991832) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12752191654) (lf 8412670162993851039802) (lf 12752191654) (lf 12752191654)) (node (lf 122610245066955) (lf 1130514570432561222) (lf 122610245066955) (lf 122610245066955)) (lf 3416479)) (node (node (lf 10256524826167014998022) (lf 15033172020) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 141300197630113) (lf 9150593983432754987092) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772475619) (lf 8191102041038283653128) (lf 15772475619) (lf 15772475619)) (lf 3522875)) (node (node (lf 1008894837821472912) (lf 136354743648356) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512069) (lf 134699569823756) (lf 13490512069) (lf 13490512069)) (node (lf 1941739) (lf 8781388850795878055956) (lf 1941739) (lf 1941739)) (lf 3342703))) (node (node (node (lf 4630814725) (lf 1026926277217255488) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 9371999926323713490988) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 1103490771363348516) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 1071964475802632260) (lf 1007675) (lf 1007675))) (node (node (lf 1433735) (lf 7822338305145354944536) (lf 1433735) (lf 1433735)) (node (lf 12685107355) (lf 8265060189303468556360) (lf 12685107355) (lf 12685107355)) (node (lf 15101305051) (lf 7305541231908302716936) (lf 15101305051) (lf 15101305051)) (lf 3244303)) (node (node (lf 101715631349897) (lf 139650460008506) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161600707) (lf 9150639022727563657306) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820014244) (lf 8781532959386884407304) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227975)) (node (node (lf 1859747) (lf 125351036878888) (lf 1859747) (lf 1859747)) (node (lf 129206375243971) (lf 1103512759985618956) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503516619794991923246) (lf 891800691847462934) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441021))) (node (node (node (lf 581639) (lf 1053958868151468043) (lf 581639) (lf 581639)) (node (lf 35737416622121) (lf 1035937872303685684) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827027) (lf 1130512369261789222) (lf 1827027) (lf 1827027)) (lf 2007261)) (node (node (lf 1187981) (lf 11543085096) (lf 1187981) (lf 1187981)) (node (lf 11732696719620923834398) (lf 9371927884122838220872) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321375) (lf 792708304429301768) (lf 15101321375) (lf 15101321375)) (lf 3195163)) (node (node (lf 119859250946194) (lf 126457259802696) (lf 119859250946194) (lf 119859250946194)) (node (lf 125907840311491) (lf 134703328747588) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121016421) (lf 828750301761896460) (lf 8121016421) (lf 8121016421)) (lf 3359067)) (node (node (lf 88859811084653856798556166) (lf 954873077803057192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980293) (lf 137999715434518) (lf 13758980293) (lf 13758980293)) (node (lf 2105583) (lf 130854232637462) (lf 2105583) (lf 2105583)) (lf 954846692946640920)))) (node (node (node (node (lf 155659) (lf 14227767307) (lf 155659) (lf 155659)) (node (lf 12550791331) (lf 1117015860944044072) (lf 12550791331) (lf 12550791331)) (node (lf 13893198023) (lf 138001058578458) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 1071957877122252832) (lf 2007251) (lf 2007251))) (node (node (lf 221195) (lf 126454038577176) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 1117019159478976564) (lf 12550824083) (lf 12550824083)) (node (lf 16711950537) (lf 138004682702958) (lf 16711950537) (lf 16711950537)) (lf 17249067201)) (node (node (lf 46732801122323) (lf 123156845821996) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926223028256) (lf 8486529206778466173004) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101304993) (lf 6125057697579801018376) (lf 15101304993) (lf 15101304993)) (lf 3309873)) (node (node (lf 1318945) (lf 125358956118106) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347334) (lf 1103486371437723656) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407411962059) (lf 5903651739295679725588) (lf 131407411962059) (lf 131407411962059)) (lf 3309929))) (node (node (node (lf 1597603) (lf 126452897726504) (lf 1597603) (lf 1597603)) (node (lf 11611185293) (lf 8633995055385167888428) (lf 11611185293) (lf 11611185293)) (node (lf 15101141137) (lf 1130507970812559392) (lf 15101141137) (lf 15101141137)) (node (lf 2007253) (lf 999900283486847014) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 8633913979596758794264) (lf 385041) (lf 385041)) (node (lf 16711622809) (lf 9150611983537613340730) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 1130534361642156102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178761)) (node (node (lf 1252017190627065862) (lf 16643981364) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9445602264933595480224) (lf 9371972926716181774420) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772442787) (lf 7231916385199915925512) (lf 15772442787) (lf 15772442787)) (lf 3309887)) (node (node (lf 1008911880453030032) (lf 139653412798566) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490512009) (lf 1130491476795719692) (lf 13490512009) (lf 13490512009)) (node (lf 1941733) (lf 8191102047635353419796) (lf 1941733) (lf 1941733)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 1008916276754251848) (lf 13221568645) (lf 13221568645)) (node (lf 1450159) (lf 1026922976333217844) (lf 1450159) (lf 1450159)) (node (lf 51132995510293) (lf 1130525563267301412) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056379) (lf 8781650087062056714310) (lf 2056379) (lf 2056379))) (node (node (lf 1695919) (lf 9150503878454858579992) (lf 1695919) (lf 1695919)) (node (lf 12550824091) (lf 9150503904843137646664) (lf 12550824091) (lf 12550824091)) (node (lf 15101305037) (lf 5903624711100845686792) (lf 15101305037) (lf 15101305037)) (lf 3178773)) (node (node (lf 828750302635262088) (lf 119859653066816) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8338874188302428700867) (lf 9371972933313251541088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6912794663) (lf 5903624713299868942348) (lf 6912794663) (lf 6912794663)) (lf 3162443)) (node (node (lf 29140078370853) (lf 864793387331960872) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576194228418) (lf 1103472078591655956) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 17114718443) (lf 882796790993436694) (lf 17114718443) (lf 17114718443)) (lf 3359103))) (node (node (node (lf 1122313) (lf 1035951068658057312) (lf 1122313) (lf 1122313)) (node (lf 11215841098488869093392) (lf 1008918473160097844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14899888326) (lf 1071947979034574886) (lf 14899888326) (lf 14899888326)) (lf 1810621)) (node (node (lf 11879587985) (lf 13422362664) (lf 11879587985) (lf 11879587985)) (node (lf 106115691405471) (lf 9371954905720602493000) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070879) (lf 909801896485765128) (lf 14967070879) (lf 14967070879)) (lf 3211553)) (node (node (lf 2214846487) (lf 116561923440716) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 1130484879457419272) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121016361) (lf 6494001588452941152268) (lf 8121016361) (lf 8121016361)) (lf 3490139)) (node (node (lf 15503515811) (lf 1144024264971190312) (lf 15503515811) (lf 15503515811)) (node (lf 14832738501) (lf 138000520839190) (lf 14832738501) (lf 14832738501)) (node (lf 140753462198448) (lf 828753601236353050) (lf 140753462198448) (lf 140753462198448)) (lf 1116976279532273688)))) (node (node (node (node (lf 548883) (lf 15301927012) (lf 548883) (lf 548883)) (node (lf 128655344124076) (lf 1117019159478976552) (lf 128655344124076) (lf 128655344124076)) (node (lf 16040845519) (lf 1130512368456482842) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 7305658340891777351716) (lf 2056371) (lf 2056371))) (node (node (lf 9887797105876965343236) (lf 900803493189976088) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1387172460461588500) (lf 8412580091001303466042) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 1130525565012131902) (lf 52232909840411) (lf 52232909840411)) (lf 2105569)) (node (node (lf 10182981059645284720644) (lf 136350985551916) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 106115691389105) (lf 9371981929517390020684) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 7453223270889304653832) (lf 1859683) (lf 1859683)) (lf 3473717)) (node (node (lf 53330676293649) (lf 139652607492186) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503777987) (lf 1130512367248523272) (lf 15503777987) (lf 15503777987)) (node (lf 9224444023324234498250) (lf 828750302298767380) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 918828887084204043) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511117) (lf 9150539918246993887276) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1103512761327796256) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 8191246172719034187814) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 7527172385566955733016) (lf 647199) (lf 647199)) (node (lf 11585104751532957909018) (lf 8043681241621995257920) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956382669815962) (lf 5460866824533992112136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293449)) (node (node (lf 18143619768329) (lf 112162668904506) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 8412724223781565628506) (lf 4765294659) (lf 4765294659)) (node (lf 7315693605) (lf 882806691161735176) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 11208532131) (lf 864785690750451752) (lf 11208532131) (lf 11208532131)) (node (lf 1646729) (lf 134702523580428) (lf 1646729) (lf 1646729)) (node (lf 15906676909) (lf 891813891221798932) (lf 15906676909) (lf 15906676909)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 1053952271081603083) (lf 11074183301) (lf 11074183301)) (node (lf 1433767) (lf 918839882200645684) (lf 1433767) (lf 1433767)) (node (lf 102762974726246480931749908) (lf 101166210785318) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056429)) (node (node (lf 2214731789) (lf 8634058094784834912280) (lf 2214731789) (lf 2214731789)) (node (lf 12953559213) (lf 8412670170690432434248) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034767) (lf 7231790284410349322248) (lf 53332690034767) (lf 53332690034767)) (lf 3211543)) (node (node (lf 10404369013426501148682) (lf 128655746220096) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 46734412161093) (lf 9372063005305799114848) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 828743704692031500) (lf 131407143526567) (lf 131407143526567)) (lf 3457357)) (node (node (lf 125905692565667) (lf 1035930175722176552) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 138001058529300) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 882802288551657494) (lf 16040911055) (lf 16040911055)) (lf 3539327))) (node (node (node (lf 79790579942186610048679940) (lf 1117019160485757030) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 106114751766673) (lf 1026937269984591924) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745049) (lf 1103489672657010736) (lf 1745049) (lf 1745049)) (lf 14093884496544902529118)) (node (node (lf 1543675923) (lf 15033172008) (lf 1543675923) (lf 1543675923)) (node (lf 17114341567) (lf 9150620998433449492552) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 828747002958528520) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 4228112411) (lf 126457528238156) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 720650715021967368) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778593321) (lf 7305703363693911605260) (lf 6778593321) (lf 6778593321)) (lf 3375457)) (node (node (lf 22542605918217) (lf 1144026463994478632) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 134703462531094) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 6493992592248802672672) (lf 974947) (lf 974947)) (lf 425991)))) (node (node (node (node (lf 1204357) (lf 15704580202) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1008900880973856812) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695945) (lf 1071941381964808218) (lf 1695945) (lf 1695945)) (node (lf 1126034062429536434) (lf 7453277329477995986980) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 112711552868493) (lf 8264916047727113371672) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819259559) (lf 8265060181606887161914) (lf 12819259559) (lf 12819259559)) (node (lf 104576584816600607743361050) (lf 1103492972534120516) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195139)) (node (node (lf 116558434312338) (lf 13422362676) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115557171377) (lf 8412697198885266473044) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 7010510420318724866056) (lf 15504023779) (lf 15504023779)) (lf 3391803)) (node (node (lf 106113677910169) (lf 136354475212896) (lf 106113677910169) (lf 106113677910169)) (node (lf 4899528773) (lf 1130525561388253192) (lf 4899528773) (lf 4899528773)) (node (lf 7315742765) (lf 8191075026037589147668) (lf 7315742765) (lf 7315742765)) (lf 3244399))) (node (node (node (lf 2483134469) (lf 116557292929076) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 9150593961442522431532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 134702523777060) (lf 14295916739) (lf 14295916739)) (node (lf 2056315) (lf 1071957878195994672) (lf 2056315) (lf 2056315))) (node (node (lf 1302673) (lf 8412616101106624823320) (lf 1302673) (lf 1302673)) (node (lf 12819341499) (lf 9150611986836148224064) (lf 12819341499) (lf 12819341499)) (node (lf 6241869901) (lf 6124949611188743929864) (lf 6241869901) (lf 6241869901)) (lf 3244301)) (node (node (lf 10805780629) (lf 125356808634426) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 9371954915616207143002) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 1071957875511640072) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3547567)) (node (node (lf 1368227) (lf 1053936877918584872) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 1103490769752735756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833839) (lf 8781541973183208931348) (lf 61030076833839) (lf 61030076833839)) (lf 3219847))) (node (node (node (lf 1105927) (lf 1053954470104891403) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 954873077803057204) (lf 16040452263) (lf 16040452263)) (node (lf 14832804037) (lf 1130507971215212582) (lf 14832804037) (lf 14832804037)) (lf 2105581)) (node (node (lf 3288604689) (lf 9371972893730832941080) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956091) (lf 9371900862525073948744) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577569822) (lf 693629111150755848) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326231)) (node (node (lf 120409073868947) (lf 116561655005256) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926090784102505085681668) (lf 9372063007504822370404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130857387704486) (lf 7453151215494289850380) (lf 130857387704486) (lf 130857387704486)) (lf 3424597)) (node (node (lf 125355399856260) (lf 1035933474257109032) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551661581) (lf 137999044263958) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485287) (lf 104465953177622) (lf 140203773485287) (lf 140203773485287)) (lf 10200743947))) (node (node (node (lf 79791760605869320014209030) (lf 102264782405656) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 864788446912544912) (lf 1117012562409111604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2040009) (lf 1130514568956166192) (lf 2040009) (lf 2040009)) (lf 140203773386943)) (node (node (lf 1812127763) (lf 16643981352) (lf 1812127763) (lf 1812127763)) (node (lf 140200551866543) (lf 8412670172889455689804) (lf 140200551866543) (lf 140200551866543)) (node (lf 193520556818464) (lf 6493974564656153624584) (lf 193520556818464) (lf 193520556818464)) (lf 3375405)) (node (node (lf 6375858207) (lf 119860995244116) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 1103472077786349576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 7453376395475658784780) (lf 1925227) (lf 1925227)) (lf 3514795)) (node (node (lf 2751782921) (lf 1053958868151468072) (lf 2751782921) (lf 2751782921)) (node (lf 7449731147) (lf 138003608223766) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 6494001599448057430048) (lf 1007699) (lf 1007699)) (lf 12483354682))))) (node (node (node (node (node (lf 155653) (lf 13691314252) (lf 155653) (lf 155653)) (node (lf 12550791341) (lf 1144034160575987752) (lf 12550791341) (lf 12550791341)) (node (lf 1695943) (lf 1130494776270176282) (lf 1695943) (lf 1695943)) (node (lf 111830139851395718072385586) (lf 882806692772347936) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 900803497552822404) (lf 119856968712216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466531) (lf 1117018059967332404) (lf 1466531) (lf 1466531)) (node (lf 16711852233) (lf 134703329247300) (lf 16711852233) (lf 16711852233)) (lf 17249067257)) (node (node (lf 14161240211) (lf 112161729380396) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 9150566957436944203852) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 7453205256490795139080) (lf 17248821471) (lf 17248821471)) (lf 3178801)) (node (node (lf 14966579355) (lf 136353669906516) (lf 14966579355) (lf 14966579355)) (node (lf 12027628456416746422278) (lf 1130500272620437512) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13355992207901063921738) (lf 891794094777614356) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3457381))) (node (node (node (lf 1597575) (lf 94560953106443) (lf 1597575) (lf 1597575)) (node (lf 12685025453) (lf 8486367059599694495788) (lf 12685025453) (lf 12685025453)) (node (lf 15101173905) (lf 134702523744288) (lf 15101173905) (lf 15101173905)) (node (lf 958517) (lf 882806693175001126) (lf 958517) (lf 958517))) (node (node (lf 112161729937549) (lf 1026904284635496472) (lf 112161729937549) (lf 112161729937549)) (node (lf 12752142502) (lf 8634058113476532584506) (lf 12752142502) (lf 12752142502)) (node (lf 122610245066907) (lf 1103503967784779846) (lf 122610245066907) (lf 122610245066907)) (lf 3449251)) (node (node (lf 10256524826167014998022) (lf 15301640244) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7121298999747529801888) (lf 8486529211176512684116) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007363) (lf 8781397851398063046664) (lf 15504007363) (lf 15504007363)) (lf 3162431)) (node (node (lf 1008911880453079192) (lf 139653278580836) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512069) (lf 137998104707084) (lf 13490512069) (lf 13490512069)) (node (lf 15906726117) (lf 6494001592850987663380) (lf 15906726117) (lf 15906726117)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 1035933476472012864) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 900822184887795764) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1130512369127571492) (lf 14698569923) (lf 14698569923)) (node (lf 2089211) (lf 1071965575314260038) (lf 2089211) (lf 2089211))) (node (node (lf 1695879) (lf 8412634115505134338072) (lf 1695879) (lf 1695879)) (node (lf 12819325107) (lf 8412634141893413404744) (lf 12819325107) (lf 12819325107)) (node (lf 14832853205) (lf 7453115184498247565320) (lf 14832853205) (lf 14832853205)) (lf 3260687)) (node (node (lf 10805780617) (lf 109964048269376) (lf 10805780617) (lf 10805780617)) (node (lf 15235342531) (lf 9371999951612480929882) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 8781541966586139164680) (lf 1892455) (lf 1892455)) (lf 3260743)) (node (node (lf 1351717) (lf 126450682724392) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 1130534357749841932) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503584176538449985582) (lf 999889283538255894) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473789))) (node (node (node (lf 1122439) (lf 1035947770123173978) (lf 1122439) (lf 1122439)) (node (lf 35737416605737) (lf 1053952271081603124) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728711) (lf 1130514568285077542) (lf 1728711) (lf 1728711)) (lf 2007229)) (node (node (lf 10805715081) (lf 426024) (lf 10805715081) (lf 10805715081)) (node (lf 11732696719070832476190) (lf 8412724213885960978504) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202833862815) (lf 101164196741128) (lf 140202833862815) (lf 140202833862815)) (lf 3244315)) (node (node (lf 981886983952621714) (lf 128656283091016) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125908377182403) (lf 1103458883646619656) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040457) (lf 7305631306099873546252) (lf 6913040457) (lf 6913040457)) (lf 3391835)) (node (node (lf 10847144904496058220550) (lf 1026930672914726952) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14832738507) (lf 137999849668630) (lf 14832738507) (lf 14832738507)) (node (lf 1958065) (lf 891820483057057814) (lf 1958065) (lf 1958065)) (lf 1008889888475185176)))) (node (node (node (node (lf 286731) (lf 14630469643) (lf 286731) (lf 286731)) (node (lf 15772115119) (lf 1035953265466703912) (lf 15772115119) (lf 15772115119)) (node (lf 14966972619) (lf 1130507970409906202) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 7305793446681575456800) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 128653061865496) (lf 614411) (lf 614411)) (node (lf 1387172460461703204) (lf 1117021358502264884) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1117015867118911640) (lf 1103489673596534846) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 2105593)) (node (node (lf 46732801155093) (lf 125355869110316) (lf 46732801155093) (lf 46732801155093)) (node (lf 1441187619047604256) (lf 8634103159368411021388) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2105569) (lf 6493992579054663139336) (lf 2105569) (lf 2105569)) (lf 3375413)) (node (node (lf 35736342749209) (lf 126458467762266) (lf 35736342749209) (lf 35736342749209)) (node (lf 12027736546106338197510) (lf 1103489669972656136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943843) (lf 6051252713483388846100) (lf 16040943843) (lf 16040943843)) (lf 3342697))) (node (node (node (lf 873787397950718084) (lf 126450682626059) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12684992653) (lf 9150503889449974857772) (lf 12684992653) (lf 12684992653)) (node (lf 1646737) (lf 1103489671583268896) (lf 1646737) (lf 1646737)) (node (lf 8523817079) (lf 1071957877524906022) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 7822284261949826400280) (lf 647185) (lf 647185)) (node (lf 136352328261784) (lf 9150639005135377612858) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029675162) (lf 1130525565817438282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211529)) (node (node (lf 1253401) (lf 17046683700) (lf 1253401) (lf 1253401)) (node (lf 9445602264933327044768) (lf 9150639019429028773972) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8634112179769926238370) (lf 7305703361494888349704) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326271)) (node (node (lf 1335331) (lf 136355146301546) (lf 1335331) (lf 1335331)) (node (lf 1646789) (lf 1103472078054785036) (lf 1646789) (lf 1646789)) (node (lf 1941709) (lf 7231916391796985692180) (lf 1941709) (lf 1941709)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 1026930672914726923) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 1053944574500094004) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509879364) (lf 1130534359360454692) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 893021)) (node (node (lf 927837191354318982) (lf 9371864807339775852568) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 9224227824150620029082) (lf 9371864833728054919240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 6124985639985762959368) (lf 14832804045) (lf 14832804045)) (lf 3195157)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8634112177562782056544) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 6051198665889813790732) (lf 65428391780423) (lf 65428391780423)) (lf 3195211)) (node (node (lf 55528357437477) (lf 918836583665713192) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173398221003) (lf 738671711003901972) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040943823) (lf 891803990382395414) (lf 16040943823) (lf 16040943823)) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 1117015861950873696) (lf 22541666230281) (lf 22541666230281)) (node (lf 11215908654132681310224) (lf 1026932871938015284) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1843413) (lf 1130534359494672422) (lf 1843413) (lf 1843413)) (lf 9445858999802391134396)) (node (node (lf 1319057) (lf 13690830888) (lf 1319057) (lf 1319057)) (node (lf 140200686117051) (lf 8486529204579442917448) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587343) (lf 999873890375352328) (lf 17114587343) (lf 17114587343)) (lf 3244321)) (node (node (lf 4228128799) (lf 119860458373196) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 134699301388296) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912811049) (lf 828753600296828940) (lf 6912811049) (lf 6912811049)) (lf 3162463)) (node (node (lf 15503581351) (lf 954875276826345512) (lf 15503581351) (lf 15503581351)) (node (lf 13758931085) (lf 16443179030) (lf 13758931085) (lf 13758931085)) (node (lf 958563) (lf 828759098794573850) (lf 958563) (lf 958563)) (lf 1105960)))) (node (node (node (node (lf 548899) (lf 15301640203) (lf 548899) (lf 548899)) (node (lf 128655344107682) (lf 1144042956669141032) (lf 128655344107682) (lf 128655344107682)) (node (lf 15101190349) (lf 909811795379175450) (lf 15101190349) (lf 15101190349)) (node (lf 1859795) (lf 8781397866791225835556) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 918817891967893528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819308723) (lf 8633941019886220738618) (lf 12819308723) (lf 12819308723)) (node (lf 50033349713947) (lf 1071961173174108222) (lf 50033349713947) (lf 50033349713947)) (lf 2105537)) (node (node (lf 117108257235077) (lf 139649520484396) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691389089) (lf 9150639015030982262860) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 8781388844198808289288) (lf 6913040483) (lf 6913040483)) (lf 3506485)) (node (node (lf 10625612834976808763408) (lf 125359358771296) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15503843527) (lf 1103492968507588616) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 7231844334202947633172) (lf 1941613) (lf 1941613)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 1026915279751708683) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 8412697176895033917484) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1130534359092019232) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 8781650069469870669862) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 647215) (lf 7822320290746845429784) (lf 647215) (lf 647215)) (node (lf 1414197357364863002) (lf 8486403099391829803072) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 1810525) (lf 630578716099051528) (lf 1810525) (lf 1810525)) (lf 3326217)) (node (node (lf 18143619751945) (lf 116560715481146) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033730115) (lf 8486511200076538052698) (lf 5033730115) (lf 5033730115)) (node (lf 6778560549) (lf 891813890416492552) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 1351843) (lf 900814488306286632) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 1103486371706159116) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 7305793440084505690132) (lf 15906480301) (lf 15906480301)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 1117002667811340360) (lf 13221666949) (lf 13221666949)) (node (lf 1564847) (lf 1026926274868150324) (lf 1564847) (lf 1564847)) (node (lf 12544308438262509764628) (lf 134702523793446) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2056413)) (node (node (lf 3288473613) (lf 8634085116382599184408) (lf 3288473613) (lf 3288473613)) (node (lf 105565801365676) (lf 8486457146985404858440) (lf 105565801365676) (lf 105565801365676)) (node (lf 69825498701915) (lf 7305577260705321746440) (lf 69825498701915) (lf 69825498701915)) (lf 3227927)) (node (node (lf 85232590957989897410068490) (lf 136352327729216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 9150621013826612281444) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 7010429357724455305228) (lf 127008828350631) (lf 127008828350631)) (lf 3490125)) (node (node (lf 125905692565637) (lf 1053944574500093992) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 1103489670777962516) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 891809487940616214) (lf 16040911023) (lf 16040911023)) (lf 112159246352395))) (node (node (node (lf 79791760533807327459983364) (lf 10200875032) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953460909) (lf 1053958868151468084) (lf 12953460909) (lf 12953460909)) (node (lf 1843401) (lf 1103490772168654896) (lf 1843401) (lf 1843401)) (lf 14093884496544902529086)) (node (node (lf 1812111379) (lf 15301640232) (lf 1812111379) (lf 1812111379)) (node (lf 12819325103) (lf 9150639012831959007304) (lf 12819325103) (lf 12819325103)) (node (lf 53332690051105) (lf 7453178234893030866952) (lf 53332690051105) (lf 53332690051105)) (lf 3260711)) (node (node (lf 6375596059) (lf 128656551526476) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1103469878763061256) (lf 125908377182341) (lf 125908377182341)) (node (lf 8120770601) (lf 882806691430170636) (lf 8120770601) (lf 8120770601)) (lf 3408225)) (node (node (lf 2751782949) (lf 1008922871206674472) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 138001997414422) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 828752502127362080) (lf 974931) (lf 974931)) (lf 1105972)))) (node (node (node (node (lf 1335429) (lf 15704342539) (lf 1335429) (lf 1335429)) (node (lf 1351106279510409228) (lf 1026915279751774252) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1843407) (lf 1130534358689366042) (lf 1843407) (lf 1843407)) (node (lf 2007157) (lf 8191246171619522560036) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835717) (lf 8412490000317058220056) (lf 112711552835717) (lf 112711552835717)) (node (lf 104465954128038) (lf 8412634134196832010298) (lf 104465954128038) (lf 104465954128038)) (node (lf 122610379350171) (lf 1103503967650562116) (lf 122610379350171) (lf 122610379350171)) (lf 3252619)) (node (node (lf 954846693886673028) (lf 13690830900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115557105825) (lf 9150566961834990714964) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772459235) (lf 7231871349203642138632) (lf 15772459235) (lf 15772459235)) (lf 3440955)) (node (node (lf 123705863954585) (lf 139653010145376) (lf 123705863954585) (lf 123705863954585)) (node (lf 40136939708425) (lf 1103512759717183496) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 6125057704176870785044) (lf 7315693645) (lf 7315693645)) (lf 3260783))) (node (node (node (lf 4630618117) (lf 126452897726516) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 8634103141776224976940) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 101166076616740) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 882809992917844030) (lf 1040507) (lf 1040507))) (node (node (lf 1433745) (lf 8486403077401597247512) (lf 1433745) (lf 1433745)) (node (lf 105016045559963) (lf 9371972915721065496640) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321749) (lf 6493884492663606050824) (lf 6510321749) (lf 6510321749)) (lf 3260685)) (node (node (lf 101715094446217) (lf 126456320278586) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161584323) (lf 9150612001129799385178) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 7305793433487435923464) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195205)) (node (node (lf 12013854883) (lf 1116987273641295912) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1130514566540247052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 792718200033984534) (lf 69826438324303) (lf 69826438324303)) (lf 3375485))) (node (node (node (lf 73735) (lf 1026937272333533268) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 981894675969933364) (lf 16040583343) (lf 16040583343)) (node (lf 14832803989) (lf 1103489671985922086) (lf 14832803989) (lf 14832803989)) (lf 2105565)) (node (node (lf 9731940489) (lf 8634112137980363456536) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956063) (lf 8265123239698251857992) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321435) (lf 720650709317632008) (lf 15101321435) (lf 15101321435)) (lf 3408153)) (node (node (lf 102265185853586) (lf 119860189937736) (lf 102265185853586) (lf 102265185853586)) (node (lf 97926681115941660810297348) (lf 9372063008604333998182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 127008761233574) (lf 8191020978444014092300) (lf 127008761233574) (lf 127008761233574)) (lf 3473749)) (node (node (lf 1026915284114751620) (lf 1053947873035026472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285601153092) (lf 137999446966294) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131407411994831) (lf 107764488110102) (lf 131407411994831) (lf 131407411994831)) (lf 83571943833624))) (node (node (node (lf 110510650499205) (lf 105563317338136) (lf 110510650499205) (lf 110510650499205)) (node (lf 1466419) (lf 1026943867054456884) (lf 1466419) (lf 1466419)) (node (lf 1646745) (lf 1103503966308384816) (lf 1646745) (lf 1646745)) (lf 1153061709118554334)) (node (node (lf 10403094675) (lf 17046683688) (lf 10403094675) (lf 10403094675)) (node (lf 140200551866527) (lf 8486457149184428113996) (lf 140200551866527) (lf 140200551866527)) (node (lf 193520556802080) (lf 828750301493461000) (lf 193520556802080) (lf 193520556802080)) (lf 3391789)) (node (node (lf 10805829787) (lf 123159530176596) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 1130493675550572552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084363) (lf 8781541968785162420236) (lf 61030211084363) (lf 61030211084363)) (lf 3539297)) (node (node (lf 26940786647049) (lf 1117009263874179112) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 134706147213334) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 828753601639006240) (lf 1007667) (lf 1007667)) (lf 12482723851))))) (node (node (node (node (node (lf 286725) (lf 13690830859) (lf 286725) (lf 286725)) (node (lf 12550774947) (lf 1026943867054456872) (lf 12550774947) (lf 12550774947)) (node (lf 1827023) (lf 1130500273828397082) (lf 1827023) (lf 1827023)) (node (lf 2056437) (lf 891813892027105312) (lf 2056437) (lf 2056437))) (node (node (lf 900803498022609030) (lf 123155503644696) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466515) (lf 1144039658134208564) (lf 1466515) (lf 1466515)) (node (lf 14295834777) (lf 138001864130628) (lf 14295834777) (lf 14295834777)) (lf 2105599)) (node (node (lf 945853788618653843) (lf 116559775957036) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 35738356162593) (lf 8412724216084984234060) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321377) (lf 8191075019440519381000) (lf 15101321377) (lf 15101321377)) (lf 3211569)) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 134702523547656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355992209000575549514) (lf 909808493555531796) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3506533))) (node (node (node (lf 1335443) (lf 109960223064104) (lf 1335443) (lf 1335443)) (node (lf 11879686285) (lf 7822320301741961707564) (lf 11879686285) (lf 11879686285)) (node (lf 1679505) (lf 138001058627616) (lf 1679505) (lf 1679505)) (node (lf 2040053) (lf 891813892429758502) (lf 2040053) (lf 2040053))) (node (node (lf 112161729912964) (lf 1053925882802372632) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953526425) (lf 8412724206189379584058) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 1130525565549002822) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 1252013892092182534) (lf 15435874356) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9445602264933595545776) (lf 8634103163766457532500) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 828759097586614280) (lf 15504007331) (lf 15504007331)) (lf 3244351)) (node (node (lf 1008911880453079184) (lf 128658296356966) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646791) (lf 1130488178260787212) (lf 1646791) (lf 1646791)) (node (lf 15906726093) (lf 828753600833699860) (lf 15906726093) (lf 15906726093)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 954873081225707592) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 954865381221548084) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1130514568150859812) (lf 14698569875) (lf 14698569875)) (node (lf 2056427) (lf 7453376426261984362564) (lf 2056427) (lf 2056427))) (node (node (lf 1433759) (lf 8486421091800106762264) (lf 1433759) (lf 1433759)) (node (lf 105015911276699) (lf 8486421118188385828936) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 8190984947447971807240) (lf 14832853197) (lf 14832853197)) (lf 3293455)) (node (node (lf 12416458905) (lf 112163071557696) (lf 12416458905) (lf 12416458905)) (node (lf 14161633475) (lf 9372063002007264231514) (lf 14161633475) (lf 14161633475)) (node (lf 7449927751) (lf 666609712141336588) (lf 7449927751) (lf 7449927751)) (lf 3293511)) (node (node (lf 29139809902627) (lf 136347495333928) (lf 29139809902627) (lf 29139809902627)) (node (lf 129207314800843) (lf 134700106694676) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503584176538181550126) (lf 792724797103849494) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506557))) (node (node (node (lf 1368199) (lf 1144034161180262490) (lf 1368199) (lf 1368199)) (node (lf 35737416605713) (lf 1144024264971190324) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827015) (lf 1130525563401519142) (lf 1827015) (lf 1827015)) (lf 1941725)) (node (node (lf 11879456905) (lf 12482723880) (lf 11879456905) (lf 11879456905)) (node (lf 12953575611) (lf 8486511190180933402696) (lf 12953575611) (lf 12953575611)) (node (lf 14967070927) (lf 882780298318888968) (lf 14967070927) (lf 14967070927)) (lf 3277083)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 1130480481410842632) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040425) (lf 6493992581253686394892) (lf 6913040425) (lf 6913040425)) (lf 3440987)) (node (node (lf 10847144907794660253702) (lf 1035937872303685672) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980237) (lf 134701985955862) (lf 13758980237) (lf 13758980237)) (node (lf 1941681) (lf 999907975236206614) (lf 1941681) (lf 1941681)) (lf 1026904286984699928)))) (node (node (node (node (lf 548875) (lf 15033491552) (lf 548875) (lf 548875)) (node (lf 102266259734690) (lf 1117018059967332392) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040714443) (lf 1103489671180615706) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 6494001601647080685604) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 136349643374616) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703188) (lf 1144042956669141044) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 909831586588475454) (lf 1794139) (lf 1794139)) (lf 17249018081)) (node (node (lf 10182836929063844724740) (lf 126455380754476) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 175926222913568) (lf 9150611993433217990732) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843361) (lf 828752500516749320) (lf 1843361) (lf 1843361)) (lf 3391797)) (node (node (lf 35736342700049) (lf 128657491050586) (lf 35736342700049) (lf 35736342700049)) (node (lf 15503794375) (lf 1130511267736879112) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 6125039689778361270292) (lf 16040943819) (lf 16040943819)) (lf 3359083))) (node (node (node (lf 1089541) (lf 136348502523944) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 8412670155297269645356) (lf 103915728511141) (lf 103915728511141)) (node (lf 1843345) (lf 1103503965234642976) (lf 1843345) (lf 1843345)) (node (lf 8121147495) (lf 7305766428382346068006) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 8412580072309605793816) (lf 253963) (lf 253963)) (node (lf 1531963) (lf 9371999934020294885434) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1130534361910591562) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227913)) (node (node (lf 18143619768341) (lf 105565599039546) (lf 18143619768341) (lf 18143619768341)) (node (lf 9445602263833815416992) (lf 9371999948313946046548) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876069) (lf 7453277314084833198088) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 2617548835) (lf 139653681234026) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 1130494775330652172) (lf 13490495625) (lf 13490495625)) (node (lf 1941677) (lf 7305703368091958116372) (lf 1941677) (lf 1941677)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 1035937874518523976) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 1116994970222805044) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509879316) (lf 792724802137096230) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1711434936395595868)) (node (node (lf 1187857) (lf 9371900836136794882072) (lf 1187857) (lf 1187857)) (node (lf 12953559227) (lf 8043735289215570313288) (lf 12953559227) (lf 12953559227)) (node (lf 1008927827197329612) (lf 6493920521460625080328) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3227925)) (node (node (lf 10404224882845061103626) (lf 125357211287616) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 42336097181763) (lf 9150621011627589025888) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231)) (lf 3260747)) (node (node (lf 55528894308389) (lf 1008908577555300392) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173263995074) (lf 1130494775867523092) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16040943791) (lf 999890383049900054) (lf 16040943791) (lf 16040943791)) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 1035953267681312868) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 1053954470104891444) (lf 11879702701) (lf 11879702701)) (node (lf 1745097) (lf 134702523875376) (lf 1745097) (lf 1745097)) (lf 2089087)) (node (node (lf 1450129) (lf 14227767336) (lf 1450129) (lf 1450129)) (node (lf 12953575599) (lf 9150611991234194735176) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 1071931485487022088) (lf 17114587295) (lf 17114587295)) (lf 3277089)) (node (node (lf 6375612447) (lf 123158993305676) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 137997836271624) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121000009) (lf 7305658327697637818380) (lf 8121000009) (lf 8121000009)) (lf 3277151)) (node (node (lf 1035923583015338118) (lf 1026932871938015272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738445) (lf 134702925594646) (lf 14832738445) (lf 14832738445)) (node (lf 958547) (lf 7305793443383040573466) (lf 958547) (lf 958547)) (lf 327691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436144742) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344124066) (lf 1144050653250650152) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695949) (lf 1130514567479771162) (lf 1695949) (lf 1695949)) (node (lf 1859763) (lf 828759099465662500) (lf 1859763) (lf 1859763))) (node (node (lf 9887797121270329483274) (lf 1026904284635398168) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416606375) (lf 7822320309438543102010) (lf 12416606375) (lf 12416606375)) (node (lf 104576584825608357357961290) (lf 1130534361105285182) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162371)) (node (node (lf 83572884127876) (lf 12482723892) (lf 83572884127876) (lf 83572884127876)) (node (lf 141300197744825) (lf 9371999943915899535436) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 6494001586253917896712) (lf 7181475939) (lf 7181475939)) (lf 3522869)) (node (node (lf 10625756950164884619280) (lf 126458870415456) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8486430125394151096454) (lf 1130514566271811592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 7305631310497920057364) (lf 7315742821) (lf 7315742821)) (lf 3506539))) (node (node (node (lf 4630585349) (lf 1053936877918584843) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 8412724198492798189612) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 1130494776941264932) (lf 1745107) (lf 1745107)) (node (lf 17249018041) (lf 882806693846089776) (lf 17249018041) (lf 17249018041))) (node (node (lf 81605370723245044590002182) (lf 8043681219631762702360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414197357163462682) (lf 8412634137495366893632) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 6510321755) (lf 5682227753418909384712) (lf 6510321755) (lf 6510321755)) (lf 3178765)) (node (node (lf 1261025489527668744) (lf 119859250413626) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 5033746499) (lf 8634085152666482901082) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 909828288926007304) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506497)) (node (node (lf 12013838499) (lf 954857684640038952) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1130507969470382092) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 7453376399873705295892) (lf 1957999) (lf 1957999)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 1144024265575612488) (lf 13221798021) (lf 13221798021)) (node (lf 1958063) (lf 1053947873035026484) (lf 1958063) (lf 1958063)) (node (lf 14295916741) (lf 101166210834470) (lf 14295916741) (lf 14295916741)) (lf 2056381)) (node (node (lf 2214731785) (lf 8634103130781108699160) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 8634031099575349706824) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 7453151213295266594824) (lf 69825498701903) (lf 69825498701903)) (lf 3277079)) (node (node (lf 120407194820755) (lf 139650862661696) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 9150639028225121796196) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 7231790286609372577804) (lf 131407143297191) (lf 131407143297191)) (lf 3375445)) (node (node (lf 94569074278532) (lf 1116994970222805032) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132458688525) (lf 882786899080019988) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718415) (lf 909823886718533654) (lf 17114718415) (lf 17114718415)) (lf 116557292929035))) (node (node (node (lf 79791760605864921497911300) (lf 94568200896536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879686289) (lf 1117009263874179124) (lf 11879686289) (lf 11879686289)) (node (lf 2040033) (lf 1130512369932877872) (lf 2040033) (lf 2040033)) (lf 14093884496544902398014)) (node (node (lf 3422724115) (lf 15435874344) (lf 3422724115) (lf 3422724115)) (node (lf 12819325087) (lf 9371999941716876279880) (lf 12819325087) (lf 12819325087)) (node (lf 193520556818524) (lf 6051252706886319079432) (lf 193520556818524) (lf 193520556818524)) (lf 3309863)) (node (node (lf 4228112407) (lf 136353133035596) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 720650715424620552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621351947657871400) (lf 891813890684928012) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3440993)) (node (node (lf 26940786663433) (lf 1026937269984591912) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 138002265882646) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 7305649331493499338784) (lf 974899) (lf 974899)) (lf 425995)))) (node (node (node (node (lf 1597573) (lf 16644104312) (lf 1597573) (lf 1597573)) (node (lf 1351139265060642852) (lf 1116987273641361452) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 1679561) (lf 1103472079396962336) (lf 1679561) (lf 1679561)) (node (lf 991349) (lf 828759099599880230) (lf 991349) (lf 991349))) (node (node (lf 94567664820356) (lf 8486276976612030644248) (lf 94567664820356) (lf 94567664820356)) (node (lf 12752191666) (lf 8486421110491804434490) (lf 12752191666) (lf 12752191666)) (node (lf 121510733439179) (lf 1130525565414785092) (lf 121510733439179) (lf 121510733439179)) (lf 3260675)) (node (node (lf 116558232961156) (lf 14227767348) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288670369) (lf 8412724220483030745172) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635)) (lf 3473723)) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899528713) (lf 1103463281961631756) (lf 4899528713) (lf 4899528713)) (node (lf 7315693613) (lf 7231862348601457147924) (lf 7315693613) (lf 7315693613)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 918836587625283642) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 9150611975841031946284) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 1103486373316771876) (lf 1794259) (lf 1794259)) (node (lf 1007723) (lf 891820490707484740) (lf 1007723) (lf 1007723))) (node (node (lf 1695889) (lf 8633977029991542095896) (lf 1695889) (lf 1695889)) (node (lf 12685107379) (lf 9371999937318829768768) (lf 12685107379) (lf 12685107379)) (node (lf 6510321741) (lf 828739306377019400) (lf 6510321741) (lf 6510321741)) (lf 3162383)) (node (node (lf 10268876937) (lf 128655343566906) (lf 10268876937) (lf 10268876937)) (node (lf 15235326147) (lf 9371972930014716657754) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 7453367386077380771848) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162439)) (node (node (lf 15235080355) (lf 109955995041832) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 1103503963892465676) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291535) (lf 747685501624123414) (lf 69826438291535) (lf 69826438291535)) (lf 3391869))) (node (node (node (lf 188423) (lf 1035944471588290644) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1008916274136809524) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 1130511269750145062) (lf 14295802005) (lf 14295802005)) (lf 2105533)) (node (node (lf 10805715085) (lf 9150638986443679940632) (lf 10805715085) (lf 10805715085)) (node (lf 11732417495893935505438) (lf 8486484168583169130568) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140202833862875) (lf 738665108095549448) (lf 140202833862875) (lf 140202833862875)) (lf 3522841)) (node (node (lf 119857371898002) (lf 123158724870216) (lf 119857371898002) (lf 119857371898002)) (node (lf 125907571876035) (lf 9372063010803357253738) (lf 125907571876035) (lf 125907571876035)) (node (lf 130857387475110) (lf 8781316788803793485836) (lf 130857387475110) (lf 130857387475110)) (lf 3490133)) (node (node (lf 125355869642884) (lf 1144019866924613672) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285601153036) (lf 134701180551190) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140203773485263) (lf 108863999754262) (lf 140203773485263) (lf 140203773485263)) (lf 864774700399067160))) (node (node (node (lf 684626317392527492) (lf 109961363914776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3959857203) (lf 1117015860944044084) (lf 3959857203) (lf 3959857203)) (node (lf 2039961) (lf 1130525564072607792) (lf 2039961) (lf 2039961)) (lf 1153061709118554302)) (node (node (lf 12013707411) (lf 11543150636) (lf 12013707411) (lf 12013707411)) (node (lf 17114325167) (lf 8634031101774372962380) (lf 17114325167) (lf 17114325167)) (node (lf 15101321437) (lf 7010483398720960593928) (lf 15101321437) (lf 15101321437)) (lf 3440941)) (node (node (lf 12819112095) (lf 125358553464916) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 1103473177297993736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133265261609034) (lf 792714901499068436) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375461)) (node (node (lf 3288670245) (lf 1008926169741606952) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 138004682096662) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 7305658338692754096160) (lf 811091) (lf 811091)) (lf 12886007872))))) (node (node (node (node (node (lf 548869) (lf 14228185172) (lf 548869) (lf 548869)) (node (lf 15772115117) (lf 1053965465221333032) (lf 15772115117) (lf 15772115117)) (node (lf 1958095) (lf 134702523695130) (lf 1958095) (lf 1958095)) (node (lf 2007267) (lf 999900283084193824) (lf 2007267) (lf 2007267))) (node (node (lf 106507) (lf 125354526933016) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 1053968763756265524) (lf 12550824099) (lf 12550824099)) (node (lf 16711852185) (lf 134703463465030) (lf 16711852185) (lf 16711852185)) (lf 17249067233)) (node (node (lf 1220629) (lf 119858310889516) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 9150593979034708475980) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843421) (lf 8781370829800298774536) (lf 1843421) (lf 1843421)) (lf 3244337)) (node (node (lf 999903581619609754) (lf 123159932829786) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12027736542807803314182) (lf 138001058430984) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040960235) (lf 999880487445118996) (lf 16040960235) (lf 16040960235)) (lf 3539301))) (node (node (node (lf 1597587) (lf 125351036780555) (lf 1597587) (lf 1597587)) (node (lf 12684992677) (lf 8412634126500250615852) (lf 12684992677) (lf 12684992677)) (node (lf 1843401) (lf 1103486373048336416) (lf 1843401) (lf 1843401)) (node (lf 2007269) (lf 909828290939273254) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 8412553050711841521688) (lf 253969) (lf 253969)) (node (lf 16711688377) (lf 8634103149472806371386) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 1103512763877933126) (lf 120410684874907) (lf 120410684874907)) (lf 3383707)) (node (node (lf 1252017190694215686) (lf 15704342580) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 9445602264933595545760) (lf 9150611997831264501844) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772442819) (lf 7010555456314998652936) (lf 15772442819) (lf 15772442819)) (lf 3277119)) (node (node (lf 8265006124671624741008) (lf 136354877866086) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490512009) (lf 1103469879031496716) (lf 13490512009) (lf 13490512009)) (node (lf 15906726061) (lf 7305658332095684329492) (lf 15906726061) (lf 15906726061)) (lf 3506547))) (node (node (node (lf 11074084997) (lf 981894678989979720) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 1008908577555300404) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1103503965503078436) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 8781541999571487998020) (lf 2056411) (lf 2056411))) (node (node (lf 1695903) (lf 8633995044390051610648) (lf 1695903) (lf 1695903)) (node (lf 12819325083) (lf 8633995070778330677320) (lf 12819325083) (lf 12819325083)) (node (lf 15101305045) (lf 5682263782215928414216) (lf 15101305045) (lf 15101305045)) (lf 3326223)) (node (node (lf 12416393353) (lf 116561118134336) (lf 12416393353) (lf 12416393353)) (node (lf 15235375299) (lf 9150612004428334268512) (lf 15235375299) (lf 15235375299)) (node (lf 7449927719) (lf 5682263784414951669772) (lf 7449927719) (lf 7449927719)) (lf 3342663)) (node (node (lf 29140078338083) (lf 139646432870440) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982156300482) (lf 1130488178797658132) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040943847) (lf 101166210138134) (lf 16040943847) (lf 16040943847)) (lf 3539325))) (node (node (node (lf 1630343) (lf 1026943869403299936) (lf 1630343) (lf 1630343)) (node (lf 91880723694654925561987088) (lf 954875276826345524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967005383) (lf 1103512761730449446) (lf 14967005383) (lf 14967005383)) (lf 1941693)) (node (node (lf 1187977) (lf 12885426216) (lf 1187977) (lf 1187977)) (node (lf 106115691405487) (lf 8634085142770878251080) (lf 106115691405487) (lf 106115691405487)) (node (lf 17114587355) (lf 891787497707847688) (lf 17114587355) (lf 17114587355)) (lf 3178785)) (node (node (lf 2214846491) (lf 139651399532616) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 1103463281693196296) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121016393) (lf 7453223273088327909388) (lf 8121016393) (lf 8121016393)) (lf 3473755)) (node (node (lf 10847144907794593103878) (lf 1117002666804314152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 96765278027798) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105521) (lf 828750302701420570) (lf 2105521) (lf 2105521)) (lf 1035911486239457304)))) (node (node (node (node (lf 286739) (lf 15033171979) (lf 286739) (lf 286739)) (node (lf 128654538801314) (lf 1144039658134208552) (lf 128654538801314) (lf 128654538801314)) (node (lf 16040714439) (lf 1130511268944838682) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 828753601907441700) (lf 2056403) (lf 2056403))) (node (node (lf 9887652990688889487364) (lf 139648178307096) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11363716796102272647188) (lf 1144050653250650164) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51133398212635) (lf 1130514569895690302) (lf 51133398212635) (lf 51133398212635)) (lf 17249018049)) (node (node (lf 10182981044251920580612) (lf 128654404042796) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691421881) (lf 9371972922318135263308) (lf 106115691421881) (lf 106115691421881)) (node (lf 17248821409) (lf 7305649318299359805448) (lf 17248821409) (lf 17248821409)) (lf 3424565)) (node (node (lf 53330676293657) (lf 136354072559706) (lf 53330676293657) (lf 53330676293657)) (node (lf 13893165251) (lf 1103490769484300296) (lf 13893165251) (lf 13893165251)) (node (lf 15772442827) (lf 6493974571253223391252) (lf 15772442827) (lf 15772442827)) (lf 3391851))) (node (node (node (lf 872488965) (lf 139646432772107) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 8634031084182186917932) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008919579920498832) (lf 1130525562998865952) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523800679) (lf 7305793449980110340134) (lf 8523800679) (lf 8523800679))) (node (node (lf 385055) (lf 8633941001194523066392) (lf 385055) (lf 385055)) (node (lf 1414197357364863026) (lf 9372062984415078187066) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 9224362949183415074970) (lf 1130534363252768862) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260681)) (node (node (lf 13745439023113) (lf 109963645616186) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 9372062998708729348180) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 855785093397463048) (lf 7315693637) (lf 7315693637)) (lf 3375425)) (node (node (lf 3422855203) (lf 139654620758136) (lf 3422855203) (lf 3422855203)) (node (lf 13490495625) (lf 1130500272888872972) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 855785094202769428) (lf 15906676941) (lf 15906676941)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 1053952273028038728) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 900825483422728244) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 1130500274633703462) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2105595)) (node (node (lf 1140957193) (lf 8412697165899917639704) (lf 1140957193) (lf 1140957193)) (node (lf 12685107373) (lf 8265096218100487585864) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 828743704423596040) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 10404368998033136959498) (lf 126456722931776) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734412128323) (lf 9371999954911015813216) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599)) (lf 3293515)) (node (node (lf 55528894341157) (lf 1026922976333217832) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173398212802) (lf 134702523645972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17114718439) (lf 101166881308694) (lf 17114718439) (lf 17114718439)) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 1053967664244621323) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953460911) (lf 1008922871206674484) (lf 12953460911) (lf 12953460911)) (node (lf 2040021) (lf 1130507971886301232) (lf 2040021) (lf 2040021)) (lf 69826438225983)) (node (node (lf 1204243) (lf 14630469672) (lf 1204243) (lf 1204243)) (node (lf 12953575583) (lf 9371972920119112007752) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161129118) (lf 5903651732698609958920) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162407)) (node (node (lf 2080595991) (lf 125358016593996) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 1130488177992351752) (lf 117111747289221) (lf 117111747289221)) (node (lf 8120999977) (lf 7453232280287582666764) (lf 8120999977) (lf 8120999977)) (lf 3318163)) (node (node (lf 26940786663461) (lf 1117004865827602472) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906480269) (lf 134703328296982) (lf 15906480269) (lf 15906480269)) (node (lf 1007735) (lf 6125057710773940551712) (lf 1007735) (lf 1007735)) (lf 11543085067)))) (node (node (node (node (lf 1106053) (lf 15435874315) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 900814488306352172) (lf 1417261) (lf 1417261)) (node (lf 15101190345) (lf 1130525562596212762) (lf 15101190345) (lf 15101190345)) (node (lf 1728691) (lf 7305703376888051138596) (lf 1728691) (lf 1728691))) (node (node (lf 9887797121270128132100) (lf 1035911484024356888) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819308711) (lf 8412616119798322495546) (lf 12819308711) (lf 12819308711)) (node (lf 104576584825608357357961242) (lf 1103490773510832196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3187075)) (node (node (lf 954846693886673028) (lf 12885426228) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691323553) (lf 9372062994310682837068) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 828753600028393480) (lf 7181492323) (lf 7181492323)) (lf 3359035)) (node (node (lf 87046201075363972919787536) (lf 128657893703776) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646665) (lf 1103503963624030216) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 7453205263087864905748) (lf 7315742797) (lf 7315742797)) (lf 3162479))) (node (node (node (lf 1409392645) (lf 109960223064116) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 8486511174787770613804) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1130500274499485732) (lf 14698586323) (lf 14698586323)) (node (lf 140754200461496) (lf 891813893100847152) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1187975) (lf 8265042148516679974936) (lf 1187975) (lf 1187975)) (node (lf 105016045559987) (lf 8412670166292385923136) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241869909) (lf 5903588682303826657288) (lf 6241869909) (lf 6241869909)) (lf 3195149)) (node (node (lf 101715631349909) (lf 123157785346106) (lf 101715631349909) (lf 101715631349909)) (node (lf 13356277955) (lf 9150593986731289870426) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 999900281473581064) (lf 125909316706469) (lf 125909316706469)) (lf 3522881)) (node (node (lf 15235063971) (lf 1008900880973791272) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1103489670241091596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 8191246162823429537812) (lf 69826438324327) (lf 69826438324327)) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 1026932871938015243) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226791) (lf 918844280247222324) (lf 12819226791) (lf 12819226791)) (node (lf 14295916693) (lf 138001058676774) (lf 14295916693) (lf 14295916693)) (lf 2105589)) (node (node (lf 3288473609) (lf 9150611964845915668504) (lf 3288473609) (lf 3288473609)) (node (lf 35738356244527) (lf 9150539933640156676168) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756454942) (lf 8191020976244990836744) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293463)) (node (node (lf 120409073901723) (lf 112163608428616) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042086981) (lf 9371999957110039068772) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387704518) (lf 7305577262904345001996) (lf 130857387704518) (lf 130857387704518)) (lf 3391829)) (node (node (lf 125355869642914) (lf 1026926274868150312) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551710733) (lf 1130512368053829652) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718383) (lf 1071953475719790614) (lf 17114718383) (lf 17114718383)) (lf 10201653272))) (node (node (node (lf 79791760605869319544422404) (lf 10200973336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12953460881) (lf 1008926169741606964) (lf 12953460881) (lf 12953460881)) (node (lf 1843353) (lf 909823890007081008) (lf 1843353) (lf 1843353)) (lf 14093884496544365527102)) (node (node (lf 5570207763) (lf 15704342568) (lf 5570207763) (lf 5570207763)) (node (lf 17114325179) (lf 9372062992111659581512) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457348640) (lf 6125039683181291503624) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3326247)) (node (node (lf 6375596055) (lf 139651667968076) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 1130491476527284232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621361843262521384) (lf 7305793435686459179020) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3490145)) (node (node (lf 3288670247) (lf 1035944469373550632) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 134705073340438) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 8191093047033168429088) (lf 1007715) (lf 1007715)) (lf 12482723847)))) (node (node (node (node (lf 1204359) (lf 16643981323) (lf 1204359) (lf 1204359)) (node (lf 1351139264859242508) (lf 8633913990591875072044) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 13758963857) (lf 1130494776672829472) (lf 13758963857) (lf 13758963857)) (node (lf 958565) (lf 7305703377987562766374) (lf 958565) (lf 958565))) (node (node (lf 112159850864772) (lf 8633850929201975492632) (lf 112159850864772) (lf 112159850864772)) (node (lf 12349489318) (lf 8633995063081749282874) (lf 12349489318) (lf 12349489318)) (node (lf 121510733373595) (lf 1103512763743715396) (lf 121510733373595) (lf 121510733373595)) (lf 3318163)) (node (node (lf 116558434312324) (lf 14630469684) (lf 116558434312324) (lf 116558434312324)) (node (lf 141300197695665) (lf 8634085149367948017748) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 7453232278088559411208) (lf 15369789603) (lf 15369789603)) (lf 3506491)) (node (node (lf 864779649745617040) (lf 128658162139236) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4899512329) (lf 1130484879725854732) (lf 4899512329) (lf 4899512329)) (node (lf 7315497005) (lf 7305649324896429572116) (lf 7315497005) (lf 7315497005)) (lf 3309935))) (node (node (node (lf 4630683653) (lf 900825487650652224) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 9150638997438796218412) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 1103489671851704356) (lf 1728707) (lf 1728707)) (node (lf 1007707) (lf 999906881764573252) (lf 1007707) (lf 1007707))) (node (node (lf 1302663) (lf 9371846792941266337816) (lf 1302663) (lf 1302663)) (node (lf 103916399648923) (lf 7822338331533634011208) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820749) (lf 7231754255613330292744) (lf 6241820749) (lf 6241820749)) (lf 3211535)) (node (node (lf 12416393365) (lf 136351925076026) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 9371981937213971415130) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 8191237149027105013768) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211591)) (node (node (lf 1466531) (lf 123151745187880) (lf 1466531) (lf 1466531)) (node (lf 120410282221763) (lf 1130525561656688652) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291503) (lf 101165807435798) (lf 69826438291503) (lf 69826438291503)) (lf 3416479))) (node (node (node (lf 319495) (lf 1053958870097805396) (lf 319495) (lf 319495)) (node (lf 35737416622125) (lf 1026930672914726964) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 1103490771497566246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007277)) (node (node (lf 11879456909) (lf 9371999915328597213208) (lf 11879456909) (lf 11879456909)) (node (lf 96114251527134608856825886) (lf 8634058121173113978952) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17114603743) (lf 747672307484508168) (lf 17114603743) (lf 17114603743)) (lf 3162395)) (node (node (lf 119859250970779) (lf 125357748158536) (lf 119859250970779) (lf 119859250970779)) (node (lf 117111747289283) (lf 16845283350) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071983720075411622) (lf 891789696731103244) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539285)) (node (node (lf 10846892702916925472774) (lf 918844280247222312) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 100344827939107644646129676) (lf 90168208162838) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9372022478413690945710) (lf 122058139484182) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 900803497418096664))) (node (node (node (lf 7379382255801213173892) (lf 112160387203096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3557187619) (lf 1035953265466703924) (lf 3557187619) (lf 3557187619)) (node (lf 16711950549) (lf 1071953476592713776) (lf 16711950549) (lf 16711950549)) (lf 1153061709118423230)) (node (node (lf 14161191059) (lf 105564659515436) (lf 14161191059) (lf 14161191059)) (node (lf 17114325151) (lf 9150539935839179931724) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 7231844327605877866504) (lf 1843423) (lf 1843423)) (lf 3457325)) (node (node (lf 14966595743) (lf 126458065109076) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167501956) (lf 1130494775062216712) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13355992209000642732130) (lf 101165002047508) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3391845)) (node (node (lf 2751766537) (lf 1026940568519524392) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 1130491477735243802) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 828759099197227040) (lf 811059) (lf 811059)) (lf 12885426187))))))
set_option maxRecDepth 524288 in
private def p29795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23742b4820103fe07e446d8c051802300c0f482731f0207527c1c12f17b13e0608386530c0a1914307805508be3dfe4938f7d9116042c4c04f7b8c9a1eb43df87bc9ef3183c2344f77871a11a2319c61d086612dc31947638f7e1d8a7bac5b50ab13dce302860d0ca219142b7853b1501234e5e3831317fe04b45ec48d18c8e190c32288df11a2134c23a88d29ee316d42f447af8f621eba7b7c6c501693db632288f68eaf1efc3ab4f6b8c4609f41464f698c220a8a75cc31118111c5e15883071d721c5a7b3c27d05151a86350864c9ecb191c32480fb02c13b6606e8ed88f931f2c3e48ebe9ce339c45b74f63880e032a7abc0451ead3d461fd83f71ea13d862aa84689d8703ec7614f5f836207527aec0b91db13d3e3118f4e9eaf018c7ab4f4f84fa3d3a7a2cf4517b2059c5ed4f5b824203e40788bc69e8709747a14f1984a61924322821503563c627acc7a90de13d5e073807c9eab1bac356c7a90d593d0602f81f51e813d4e02e81229ea3318c7428c609e4b01747924f4981de03e47a44f4f85161a941584f4d8f961c5a7a5c0eb0a1a069a7a4cec318053d1e06c80d716ed3d160b4816f17fd3d0e328864f0bd13d0601880709dbb184477d829e8d6f1ee435b4e5d9dba09a23d2c6470c8a300c60a854d1d0a3042353c6030c9a39743d246758d4e19d279fc61d0d4e3afa34dc0b50d821a6c37881e49e7b1af43db86b49e47034c10c82689943243449281cf13391a7e1fc83fd19411a5e37786f50d2e1a7c35487451e453cee36080b49e7302d435e86c10d2e1a6c35487411e473c8c03a4f378f521d0279ac1ab04293cce19a838a9e63009410a4f2f98f23a1463a4f099e120772796c07100060482382c6b70f721c12795c40101953c9e79380b49e531ea43694f278da61ea43604f25816a1b0434d86d302511c2634f87089e47001c1c24f2184ae3b7a78fc7b70d9d3be602e8ef89e3b04ac03e4f1580ba00cc06a81311db701c405a8edb0d511b963ce86e49dbf192432281b904293b0676082719e2a312c63581f31e2a312c63581ad00be077410b86490c8609c405380af02ca3b7c6198f031902094c1808eeb86063a02138ceeb03ba09c41128c809e370c04644c311053d09c678a8c4b18d606b4324864504a608540128ec3183602241388f1901b230cc77d8c8884e319241298645042a008413883f31dae032c0c28cae9e3308f402f80b51e2f1b0434d86f103bd3c56775822903b93c4e0b781209e23095c14f4e8184ce3a040ef4f0f8f6e1bba786c06300f91b863dc86e09dd72f0c0ee8f091e0630cc0688edf049a021c10b86490c8e19143218221042a312c012802900723b0c60d808f0d6a1a5c36f8eeb0602031c0c283cf195e2ff46568f0b81f212440a74eeb83ba3bac784c6550ca21924322823904a63c12138c1dd0caa194432486450c8602e405d830104e20384783c2391e0b06cc10a473d8f6e1cf2781c17d0c92190c126831706011d36372879d0e993c0637381949dff1844032829e9dfb02e413c4efb8c92190c0be831306013be607c8ef7816a3bd6360869b0da6048a761c1811d853bce026809c9de31b543ce86f29ddf04840388eed8d9e1edc35446cb8f721b2a775c31119110776324864503b93ba634f86f49dcf3a142344ee58f9a1e3e3df878e9dc71bd405a869f0d890776129821083af075c00d81dc9dc31924323815e9dbf05a45fe4edd816a1c0c76dc7b70d793b66025809c9daf191c32283fb07ee32a47428cac9dab018c0414ed388ba046a768c6510c1a181402380490a7d3b3e26984f49d9b0074765c02903a93b260248e6e9d8f19cc353c7c90d4e1eee3dd864c9d8b038c03e4ec38c92191c0b14ec1852e3222758c0c7060119f634285cf0cf91a967588716837706ec0de86188c6711343ae86330d4a1eca75fc62b0e1d1c363df870c9d7b09741834ebb836e00aa75cc6a70e5d3ade0c783089d6b13d4759c7570f7e1dca387c63b0ce91a8e38783090d461cca758c7cb0e153abe1468e778c9a39dc3874ead8c3a18ca755c4c50cd51d663d887589d53190c33e47618f961d82753c66706513a9674f86189d471ec43874ea184ee09bc0654e9f804a009c2954e9d838209541074e9b84a6083274cc251041d3a5e27a87af0f621dd274ac6830c6d3a4e00c802706ed3a4616581b31d1f094c1074e8d8366089c1064e8b80c63a26072807c9d0f03f408a450f867e143a742c409067e0f3a741c2691d031bbc3db87028e471edc3914e7f8e8639f63ce86d49cf7030c0154e798c9a1e0473bc7b10f8106de0da81b70c3139d60a2848a9ce71044065414181c6018c0a0807c9ccb038c03181431cc91dae09c848a83531edc3b541a3835202e40d1450f88120f1a281c50f0a1219aa27ec50309fa19aa738cb9509222e62731c3391cc50e86201806707420cdc1ca4e6f80c6039c1d680809cdb05fc2828e6b880a13ba734c06308060e9c1ca4e6780c6039c732c3ad00fd398e1f08e6188020f1a725c64d060e1ef43df87308d431f04351870f0f7a1a843d68e4a9cbf19343b08e5d8f961eea72dc255042139660dc820c8eff1efc3bf4e57843a193437f87a30f853956264866a885312d424b4417882e10a40654e538f5639463e587c89c9f040c0ae443b887210ec0154e4d8c3a392e31985f50515) (ReplayFast.packedGroup 6 0xfd45f04f3581ae0fec2a48be098d7191432482150042195432886450c92084410a80cb036631aa64acf350182325279ac6450c92325401082149dc7008c0654c9583c6195432886450c92095410882150366101c64a4edd884a032a64ac0cb0bc631ae070823898b319243228255042a00a4323840d079d1b1e36380b497eb2fe42488bf4985319bc26c4c1f8cde0b8a091c05b0262048a5fec0c70172191c32283cb013e2eec2488bbe97d3307c648817d185d078e7c081e297c308041ce88d180b63ce2393c0b50d861e7439382dc8d3f1a7c65483f519591c5e35e80b48dab1b54122824718b11b5663582431929078e36a81e31da20594062805b0c8a19245ec8be317f2022438b8f93042a06cc5f081f111a22ff412285471866035c0678f9517d123460f18ed117b21b545fc80c70c8a1924062821517c606cc5f081f11f261c5c044816500b6190c2ef8543185230cc11e88d098673b8c0f04c2981ae23462f18be88dab06147b441e383c63b4406288d10daa302c76e8bfe983f05fc0c28c288dab1b540fc88d10daa30cc38b80f902ca016c79a8c1f03bd3cd611e824518de178c64a4c338daa078c0628edd1e6a08f41228c3318413cd602d80f902ca3e6460fc6f50ede1b5c09448d18c220b5415146d583c603143088c1f1dba0a8a0f1c6d511a2078c7a48f8683c73b440b28fa11f123014604831103c52ebe02d81f1006601c2468c6d502623b445d788d118152ebe0b28f35026203541218bae9e6b3b4436a81311806234607c88d08e2f031432286491e691b56181813101aa3b440b2805b03c6300c0448f6d0d9e1b543db879d0d6a1aa43618717016a3d4461a803303fe01c27a8c0d50172016c7a88071005a00bc5d68fa3845202727a8ced11806022418180d5017203141308c4f115e09e45d68c4b842e00bc04747178c223d4463281850545078e76881651f421c5c60281e31f1630025d7c1f91ddd078e09880d51da2059406380c500b6190c32281f1035a3bbc79682450ede306c37a81e28e2f05947d087170262035402d8f6d0d9e1edc3548c4b175e3e8c01781f100e13e8609880d503ea08f47774c4b80b604c40b28f6d0daa1e7437986cf0f6e1aa406a80c7018a190c32281f91dde01c412280050066312c0f1c1e30a86177a625cf8b18951c5e098816500b61c5c7b686cf0f6e1aa40fc8fa09f47031461b4fa1826203540b280c500b63bbc038823d00663e4461b4717826203547688165018a1c5c777823d1f22301238bced1018a07d40f8871718093b4606286470c8a19247684f9f80b600d41cf80729ea3191c3228f509f3b0c141354f9b8cde17127ccc0c50c8a192479a81de9ddf016c796876f0dea077c00780051ddd3cb602d86b10dae3cb276bc3ff1dad30ce2f18c329f2f016c09881269f2b3e445d14f938c8e19141fb83fb17ea3a145f94ed19da2085261bc6450c923c1461b4f8b83663e2a3a3c72d0e8d3e463228649044a084279ecf3d01693e3e02682291f1b06cc0ea4f5b8d7e02d246fc6470c923d6c46f81209f171914324822104253d567aa81929f1303e47c3c13111a13e162f185589f07016c067808f00e63dce35686b89edb03e40904f578c861924779c1811dbf09341804ed1804a0582186c26306193b1616c83069d73195432886450c923a2611c8bc78492085252ac2010619237e077816091a71f3438cc7bf0e31234602d80d502d2064c09086059e521baa041cf6d0caa193c4688c0511a6237c5ff808316de07d46048c03052e302c1948bd902621812041c8d301063d5c5e348df91a6020c5e388df16de018c0228ec491bf234460282011ed9234e7b68083178e234460288d304022dba469c13b181123460418bc711a2018c02280e5027a01f2468cb6f11a23ae44688083178e3db430882a303fe300402881b104e60752468c8d11ed2092c76f48d191a2016c32186491e0609345ff830111a603540b28bd9026201cc35487b70d9e049a468c083178e3db4321864900de237c1268301030a305c604813f11a20aaa46fc083178e18446058605027e0a72302c6430c8a192430248d3805e00cc5d287179802037c11782788107020c604814511a6302404182a50c72190c3228649124e25444d6893d04fa0b6438b48d397fe020c60482a51eda18e43228649124e254449e83051e9e302c0f78297180522be06f822f1de505067818c048107234c60081410c861914324808316de018c023807d017602e44a889ad127a0c0416c8c0a914b1ebc3994083810619147c188a48107050460482ab115e020c5b748af91a605047c186390c86191432488df115222bc16c8f4e91a705047b686430c8a19244698c090556020c5b781f118060a5c6058bd9025e181646f88a905b222ba041c1070ca61814322860f00c63df422f84830092020a469c1411eda190c322864914962a3452a8c0905b2302c14b81f3180505067b6864518120a9c46988a5151605047b948d39f0a2dbc7b68e89028230040e688d303fa3012469c0630c8a039403e8ed1133d05067c28b6f1812041c46981409d133e145b78c090c72191432488a91f02300c7448c011e9e0b540a04e8980c63db432281cd03de23546028ed11d113e0632286491d1706e41288214828319543278f8102823a2c1944f8598120a9c7b686451f06)) (q (ReplayFast.packedGroup 6 0x21c06982190072023a090c0f1025a0482415c18304cd1e963228649178d1b0e0578b8689af017402f8be2816b02d4361879d0eda135a3a0c0491ccd1bd612a85de8d4f018c02380808927124c24786a68de3195432886450c923c1c10846d58d8602d235ec0af16de0f4c7378c0e8d3f03b4138c4030195099e07681e3880a032a0a0cf3d012502be34f82710daa1a7c3a08141014e02bc138826703c6016c32186450c92300c60281f503ba094c10a8217060206ac775414183c63b8413881410daa1a7c35e87410c8a191c742827104ce18346018c11180a07d462c8ec10abe0ff42a6882b1e311af60f18ee104e21af436ac29704ce302235ec6bd02831a7c0a046c599123d5a0a0c0d701aa09c4133814117fd1af634f874104ce301460a8c030d7a0fcc1fb8bbb182d1af60fa8267182a022c78c82708703016c05a805b1de909c613382710d3e302a138cf810daa0e04138840b0d890e061c08c2f0c8a191c36a8e850766099c0f186490d7a3b4c6088c6101ae058c0fa80fb0de91af61c086d50c8a191c74281e30c92183c35e8163004e0f3c20584688d7b30bc62c83b304ce016c60d8c0518061e941fe80d703ea10046488339181e0e6c35e86970016078236acf8110c61b541c0869f04ce306c6028c151806022c1fc86f102ea2f62378c1f501ae016c3784a01860a064a431c40707022efa37acbf317ae04bc77746c583c6191c321817502d609c45ed850109dd0e061c0824910c50e067c083810d8a078c770826703c62f3460843818d8a191c322864907020f3c0148bc68703078c2f186d51dc20e0234fc1e31dc10e061c0869f04ce016c60d8c03182a153419a8f8b071630043a281ad03e21dbc37a81e08d8b3e0413384050192078c32386450c92280436284031821280606481e3191e09c42f186d503c63b841f980c904ce19143248c1b180630540458f8b0dde08546008ba50356033c62448658e7a1aa2431c26703c6191c322864918161b16798816284e305d40bc8bf884cf078c3628267019a035406b827110c63084500825b080e3bec63c486384e2099c06a8c2484e31b1413380d7192a0354323864304e2312c6378c8118fa3e043378add189d09c613380cf176a3e0413380cf175a03545d48c951786078c362827110c621945e6c067195d2b760fc8a0290c7191c30683810a9a157c4318cae84e31b1464a860d0806157c621854d073a191c20c8adc84cf078c736826707e630dc63142679cda318c0f18c3718c639b464a8f2104e23b04044805b080a2f3405a817304cd2f360f1864318c619240648301060630d42018e6d192a3c841388c65179a3182632c05b03ea3a02631cf811ed12f360648401179a0cd46314c359cda1b140f18c3518ca28065008c75080630de1298c6a94033c846278c810c8e18341c0854d0abe28040f88253186d319661a8e6d03c6101c12d8c6a986b39b4044805b18de05c464a8c81048e02d4361879d0eda30d463a8c6f190205c43628465185231f261ace6d192a1b147c08c3518c92efe0f18bbe9da7191c3228f2e98cb0e04306855f0c8e190c6378c4f190231f4337854d167d09c636a8c6504e13a0606486450c92085410881ab042e3a02736cf810e811afe05a874b0d7d1d060f186110c8619243a08f68984b078c321824d0c920c041888f03184939760768ca899571cfc3a5c7b90e9532a612480ca994b03a465548658c8e190c6528ca90cde2194657c249195d1af602d80b50d7a1edc3548075000a30ca657c6450c920844656c275019532ae18e819e98871b143238643194a3184654866f1f16310c0f88a02975b1bbc5d64bb58dde2ed23a0c24d1e351b0605a86bd0d821edc3d486a90e8201cc0038382993b03b462e4c918c8e19141e74c799dfe032a632c241048a313a62ec0650496032a625c6470c8639b46104ba98c8e190c73686ef17512f0e3778bc28d8b1b1461ac4051777078c323864317752f3635f87b90d321af43db86a90112016c3228649042a006c01281ab036630d401981fb002a01c403a80f302560e6c5e68ed318b9312602d854d03e230ca617c23f0486313a5dfc25518d52eee27f84ee8d8b32545dd8caf0c8a191c3628e85194a0ff40448f8118ca09142a68c2f04ce32440b88bbe985f2eec36280d718f2092463e4bbf9f02319461786450c8e3a146528bbf11a207d463e4c2f8c8a191c7428ca50736398c64e4bbf83c6092464746c597761b1406b80cf18fa2efc377c2491f211b1664a8bbb195e32ac1fc8c4b1922099e04481e300b6190c32286491f02094c0ee8c65042a0c0410b8245035606cc1818c4903e2077c37a86ef0ede1edc3628703016a099c0b38c7d1e0630ba625cf811776319464a8caf07f202240b8805b048e02d46258c7d03ea091c378c0b50d821ea437886450c92397410b82130356077a625c6bd0f6e1ad45dd80890c8a19241248f910422312c5df4c8f8c8e191420080ed1dc60f3a5ddc6450c8e2eec7428f7898f3078c3228649019a08540108f2a988b00bc0494bbb992a3b5c0448173177608ec02d8491049231e406b8f8118c632b41298c8f0cde151c05a86c50ede1e7c2e24bbb8922311406b80cf18f23e445dd4c45992a12446568ed702e6022402d86450c923e0410a8c63035606cc1228c45016a07c478b4be181ae) (ReplayFast.packedGroup 6 0x174068808f02423bfe78f86b49df708fc18282dc9deb189c0ec4eeb806a035c100839f00e93b8e29085908e4f08fc18287269dc3034c1e9803b02813b6601a839b070a3b5e43280729da7010c04f4ec1803e057274ac4e51d2310f42544c37811e30dc0ca4e878c3206dc015851d03b53a0e182816b0d893a060ba8f529ce710f426084db095139c607d8e6f82f6056a732c15b02be040c25442339cca3b6402582330462068c08f86290a0539b61d880849ccf153c30c4e6581d23b640258233013e047c26586290635067e074819e995f0d0c1a08618891f123c77881de86430cf41bb431b86420c6c3354c9588060e522eac5d50cf52fa60d68be9175d323e18c866a99131a1c26f867e99033dcc0484c7d8a0a069a2eec5dd0cf52ff60728bfc98f3146c29c4bfd808a2ff263ac5e70bca19aa637c0c9085d31ae28281a498cb132c3354c6185d2032a624c24d189130be0c28c2e989f0cc41c14c4b8b96032a624c18504cd311602a8376988706540488c378d6e1ba261ac33d06f530ce25f864c985f096c73946cd8d9a1ae2614c27d055d30965bb86a5055d308601481d8982f06dc0ec4237880610ba11ac237046a19aa18ac3150555303e18a866a978f2f1c3544c0b866e0dda604c02906f118163028f52980b08f42a38e8303c1300637b8747070d2ffe38b8f0097fb04ec7864bf980420752135c70904d52fd619b839497e705bc5d24be98d523c3c0ef4be38a920cc41c24be1881e032a5edc037011d2f6673c853497af3ca40914bcd81f2059c5dd4bc79e3e048a5e1c0e107d602825dfc33706f52eee35c8f291ea52ed607581a0867b0cf419d8618975b01c47768b7e97531a1c26f867a974b1aa478f8f52974701147864b998f821ddc27a4b9581d610ba5c8c3db171b1d4c3e04b878de639f40944b8382622dfa3e5c0f902511f1e1ff8f9a8283021c0a047c580be30ca34dc05f0d3519d631d86748f87022c5f047bf847a3cd234bc0610d2d1ef60b48f148f7308fc7ce47b787fe30a23d8c3f71e651ea631d8f3e8f47021c7c147a18c923a42090c16902411a7e033869e824705a4091479f82d23e823cec08718891e5e3208f4e80eb016c03a407180b601c203bc05b00ed01ce02d807280f3016c03c45858c7a16122c0c63d0b01160e31e85828aff18f42bf457d8c7a15f224ac63f092914d630f8534829b02240a641df80be077a049c0870125025e0438096829f02240a741538112054a1c3c061070d0e160308384811f021c04743b981160ee21c1c06107050e2e030838a871301841c44151811205420f3c05f03cd078602f81e083cb017c0f2412980ba04a2092c05d0249049e02e8126876f022c1db4091810e0242147c623051d0a36311828c8523188c148444f8c42113a229c62108a511463108450889b1884226428b8c460a2a1ddc08b077519c631d8670855f190415744998c7e126224bc63f092d10a631f8428856b190415a42b38c820aca158c6410561112e310844a8ce718ec33946778c7619da3c0c7b10f011de63df87bc8df71efc37d46cd8f521b3238bc7b70e2d1a563db86948e931edc3cb47398f6e1d2239bc7390e6d1c8639c87208e2b1ce438a46dd8e721b723bbc7790eed1da63bc87688ebb1de43ae47538ef21d4a3c9c7a30f251d463d187508f071e8c3c1478d8f961e32396c72d0f411e2e396878a8edf1dbc3cf47898ede1e223b6c79d0ed91bb63ce86ec8d331ee434c473b8f721cea326c7c70c991f063e2864c8f7b1ef432647a78f86193234ec7c10c99180e3d38602802b1a7400a46998d32005234ac69500291b1606a805b0d892dfe07c805d1e251af60b386bc96f7036c0218f0c96ef188c7b3467d8c8619f25b7c6251d292db60288e868a77189c29d41ed80ca07b2340c6430d010b2e32482ca8cf7190c33d467f8c8619fa255c647095512b632384ac895f191c25744a98c8e12a21cac067072901fe031807e810b018c04245398c4e14e22a0c6270a8114f6313853c8a7f189c29f445f8c52117a2c8c6450b21020603180808c6f189431b44b18c8e12c203ec3b300f92da60248e6496cb02bc5cc4b5f815e2e5256ec0af172125ae0578b8c91bf02bc5c147a5815e2dfa394c0af16f51c960578b768dff02bc5b646ef815e2da2371c0af16dd1b4e343866a8d9f16bc33546c59eaa01c235ec08901e6053231cc7110f461bfa280c0d71e81135e02180db00c63c72247c17100be3db2195c17f0a020682191cf290e490c46277843d095d077679680958ede1ca2041c32b0cba0c8a03ecc630c221b14308829f18c63c0c126808b05aa191c31c86430c8a192418883011e8a02fc05c818512d602540418f8b0dde07743d2821700362d7c03e8add055226344d689ab12e612442478bfd07ae3cfa04ac96b18c61924126864306220c040c280b9017e3c0c7a284d701160b547c586ef03ba1e9410b801b16be2b7403e812b0276237c36786d30f6e1ea435a86e3012a2ffc7858be8812b085c0458b65174a1af404a4b65811603e40a78bfd076a0256068809496bf02bc5b78b771ce22dec5b280f900720344047814f0d6a1b7e3db86de92d702bc6318b6d0c9209343218311060206145ec8bf516be097416a86470c721bbc3d28ba300362b744a4896b07ae0f547254add8ca6194473783f090c7))) (q (q (ReplayFast.packedGroup 6 0x4c40998d7e908736440978dbe861742ac095830b08f234147248d2108de019c0328843109204cc0978dc11b9a36f2424c30b215611e4682846f1c9204ac6908eab108621246c388009093019c6ca8d8d1b31210e0958eab1a42019c03280630046005c8308cc91996334c2a490ad10920e64668837b2122210c0c78868a15b030401082d1059a08325c3cb8703cd3aae00f80170235392606180bf09de18947de86350c8e030c05b842f1b523aaa682c46f1a0938ce0988e069b53030c05b85ab085d348605f80b7034134167de8479215639246828d209b330e744124d058256007c00b811b1a0a38cc09781311b3134160318ceb1b523412724c12b017e02dc15381a69c67019c6f28dcd873a07e44124da9825a335a690c12b00ca018c00f80171a423734097811b1b5138c67248e310a8a38ca724c5490a8e3922855c47d0fad42a606080bf00ca0a8414f868f05020c02424c8490fbe063c41f4d87826204cc1ce8d868fc7019c03285cf0ab90c2e5b7847d08f20a9c3f5830b0ffa1f8c3eb4841a1221f923f1c18f10191f760fb8d0a861702fc05b81a700ce019403187e3061620fc3ee806f1a0233dc2a485711086424442047e3a1521f8a185c4f90ef61cdc18550a980ce0194031884900de340467b85490ae2219e434909110cd0c2e341806500c642a467b81f7061633e2854c68304024294185c30b0bc64102853ccf703ee33e2852c1f9040237e2851c2eb21430b34194509fa0c21f5a84ec77709f1363603280631b1a07e4664509b999a07e46d15099a0523daa84bc2f705020a8a84ac06700c6377469981311c09424e09887d69c2b07d40f88e14a123019c032908f8a32156a846c58d0b1e155a77dc16b1df5422e7768126a11308f43e246978d2e0782843c215041e42161409083859e0b2a840c1ad048a078283fc04301b601fa83ec40f0729175634285d4a0f7176c2908556a0f30ce41e3507781e6053a83ac24101a63cea3a7c3b90b821dbc3a74c1f82f2091c60f47cb82de1f2a839c43f068e1862838c4a50a1d41be0ba8128a0db13141de8e94a0d7036c0404f6f9ede1702834c61920cf10342c48347079141963d387930af91d9e3c98766a0c7248c443810b12f941863f9810b100d417e32482cd0cd541762e7867aa0b7167c1ed5059886a186281ac0451da93ed61aa8fb5089e17f43008535206a0a327dac75b0ebe1e0c38a8fb4a0af11ec82950558be617d48165053887a12a4828cfb708d1413e0be8fd89f77146c7dd8590a09b0f0c1f8504b8a3214e27d7c53b0a7201547d75049896a134c24a435d86ba0dac01540a5809e0292823ce411a720e6c7214e778c4639da822cd171c460e6c712468f8d1e18da821cea30515410616a8ea8a07f3f6c27b503d8c0640ee3ae844aa0730a3481bc7150f6a3ab281ac7830e213dbe3b78f6e9cef39dc5bb50338f5a1c345bb503188661132817c06f199140b6226902b851a40a638a875ea04f00bc03850258f2615fa811c5190c3140867a8857ea03f10f427384b0892f134c24b501d887a12ba80dc2d104e60cb280cc433202f3e1c34e50159f5a112a809c251037207b2808cba51f3d403e125900a93d727d44f5835313c140360df81c10c31402e0d881eca01303a418e8278a00f15341c4500587920f3c2628f66a007022c1fb8716a003090c0bc8f3a9fff034c06c8cb69ffb0604163815a9ff718bc3394ff981d23fde0be80ca9feb398c25584590a0e122a7f9c17f01953fc612482211fdf06cc1064fed86121cce39887330e1a1ebc7264feb808e01fa3e4c7c90f553fa628a85349daf3b5c1c14fe7881e19ea785cf0b07113f9623283430cf6153c1ca4fe389220eda7f0c05102353f7e0b780f902993f7612682789fb71ddc3e04fd984a6032a7ebce631ab13f5607880f91a8d3f4e34c86aa9fa31aac35b808e9f9f017477b4fcd80aa00aa7e5c6870cf53f26071814300fd3f1e29186189f8b0ff42a283849f6f10247db4d879b0e11946c14f2782d23c9c0934fc3858e3a6a7e0c4bb09ea1dcc3ab839908a5037e235847306ed028606f80a09f7f3a8c39947cf8eee1f3a7dec68b0c6d047e07d815a8233047c00c81189f7709547464fb98b4219aa7dbc33f07293ed61478fb38bfe14d21bfc5a90cd50dd61ba801d06fd3ec6345866a9f5f0ce41bb4fad8eba1f027d5c4d3096a13da7d4c5951e7d3e9e21b845e85670b641594fa58b6a19c27d0c36d08bd16063dd878d0b013e763d387930b050cee309853b0a72015419d83768df31e3437c4f9b86da14fa7ccc71b1d463daa7cac51b0b213e4e26283c309513e4628e85389f171dcc27a4f898a3e00aa790c75d0f663ab23b2c08901163c8421987651f0f1d642264f838c563ab27bdc25306013de60c784fa9edb147c28e802a9ed310dc2544f67887a12aa656c26d19593d5e167866a9e4312dc7904f55857619aa7a8c7930f4d17be32685ef1d593d3e3dd827d1e9a0ad27a4c4e70cfd3d1613e82b49e8306cc1074f3f81163cba79ecf7b1d593ce63b28f358f5e3ab2799c4051e6310b40654f2f8a2a160a790c43309313c7602f87451e6e3ba479d800b03c13c6e04583f90e2d3c6600c81d49e2f13142574f15809e027a635c0eb18d53c4e1c28f0b90ca01d2783c17f01d6078a781c05d0f6239fc0944f01806e) (ReplayFast.packedGroup 6 0x1fac122839f03f239148658070863f030c05b8397085e3304033811700ca0c7c6b683eb073e38ba18fc06700ca372c07880c3016e10bc1e8803117ad07c60f88397018602dc687842f07a2330408b803100ce019418f8dcb1ada03c45ebceab17ae1ae218fc1f1072e030c05b8d0f085e0f44660811703f204cc06a803100ce01c435486ab1e3e1adc7558d5f01e2048a0f8c3971a1e36a4660811702660354018831f0d5e1bb40f881928fd70e7c72341f18606339c3f586690cc61974033806315ba323c0f84ce7818202dc85941f1a1ae019c6bf81f11c2d0c7e33486630cba019c0318add018202dc03890bf191e339c18f90b299cf435c0338ce687df141c1f74d0f9982045c09984770fad339e6bf8baf1c2d2fe600b8bf89983019c0318117016e005c6998ce701e236c4680812d02d23d4c79486eb1a1e34ec0688dad198134ee278806300ce339c0b4812d0329343e031806719ce045c6998db11a0205a4078812d1ea61b5c38486d1072e018c0338d01018602dc2178d0f006e00fc66083eb1a75343e1e886b700c6019c7558cc1016e005c04e821700ca019c0318d1d1f4608946878d2b03de08f406c82689f4702dc00b8fa2a12700dc755c0d1012136c60a28da7817e02dc66bc50d0341334e05f801f0576056a647c017004208d40ea47e58c26117a08bc06700c61f9408b8c8f19ae36c4669806500c60fec1cc8cd11a36339409f8da702ee33fc8498d290bc63aac6a0846f2155424e2a481f7047a036478e838b001a004c8444e3d891636e6265843508bd36c6647811700ce018c4358d3299af323c0318db119ae333a6d8cc8f00ce018c6d88cd3a19e334a1f7c50b0cd60fbc81b4db580ce01942ad4db1822e323c6d84db380c60e646724db180c60e6466b8cd09b5b108404f4da7827e3482647c39f191d331e10c8092991f019c08b839d1c7a433c6d94117822e1cfe1cb8023002e030c05b80df085d045e6d8801f002e045c39f486780c605b40bb8cda8e7f1f94433839d0e7d1ec60078f24863f0c7c647473f80c60f441fd80bf00ca016400f8ccb07c2335419a85490f621cfc3a583b7091a12440ae8cc69b2b019c6c1c61308d1219e6d883971b4e219c03380630a1a008c00b8cd31b063654098842106ee12043eb4da7872e019c6d887e5018602dc21783e110ce360c6da817707ee369c22a8067099e11a26d3c06300ce030c05b842f10ce334c1f58d571b06369c1548d21212636526d3c06300ce334c0438d8300ca369c02c848b025643646d685e31b7207e48644db180ce42f48608db0a1bb1c5414850c1872e42f43f2839d00c6008c00b837707c234d41e8833500c6019468b83fb017e016400f85490f621cfc3a583b7091a12440ae8cf0a17b018c033845d2182333a6d8d0bd1b61436e30b8468a1b3035c0fa823d0e2e3f3c354800300e12fa60f88be8a1af09740fa8d7ea1ab0b3c0ad5037816e005c04f503183de42227e0c023002e18a4313837a9b6f01f45af4841896e40c23f2c7e519ae2102698d0371ed5219e22e886699af11ac85e4867827e3aaa08bc45d027e045a3f2c7e510cd21ae1cc8d3090831f9442080671b6e13fc433c30b10d6159c4334841873a210423a830a9083018c0328ccb19ae1f94420847710d61524433c56d10cd210627f90d48fcb018c27887e506163f0466b90d500c60194665806719a60e5c011801708e20e642a4884119a143561cb80c3016e10bc1e880630916132c85b843508be0f8466a806300ca332c0338cd31956152443688709f8313c43f2806700c63f048678d32a15716d403380650a8a15744388573105135061cc8d409f8342ac09f839700c61f940328d170046005c1cc85491a621174420c37b21223f0442e47e78fd2159c3f3856d1081434e28c853a90db159c2b6886ca19f04fc85550cb9e361aa284ac2431ddd1f9686590950fca433a868c1691ddd1f96033839706160e7c1ce90d1215e04fc6f1813121221f92867d0cb212a0e5c1ce839f219e43461858067215e04fc6908e0aa19f0e7c1cb830b00ce42bc09f8de302621fa42b387e6a0bf1a4c82f50cb873a432a866c70d052132ae19a83f5018602fc2a187e309de1234655838aa1970e5c185806700ca008c00b8da71b060e7c0fc8db3219620a4848837b08e234846ca81310fcb1fa42b687e4a197159c41650c980ce01946d385b50a8e157441450ad817e02dc85650c7828a3482862c02f1db54256033909521830e746d85095a12a04e46905095872e0c2c860812b212a0e6c245845d1bb7376c0988e02a18343043eb50c3873e0e7471e50c188e242f285fc06700ca07e471250bd803e005c08e50bb977602421bfc62706fd42e60338dc1025e365285bc4351f43132c7d050b58c5619c2859c23104f142c601180170b5616a41bc50af827e117424550ad828a069a655ccab076d3afe16c8ebe9c93030c0118e48a157007c00b8114a1530cd41db4ef982de3be2760c0bf1d813c4e0e68b769db302fc05b812b034e2122366c0910d9a043a724c5ab0b420f2270fcb6f2151384625d84f69b9b004c0028f129b7f16a429c4dbd82360684424c06310913666354873d07051a3e153868e9b0f0cc476c4d7f80ce01940318d1d1c2207ec70f48499086212466780631a0b04b467148499086018c67d48439086)) (q (ReplayFast.packedGroup 6 0x32cc674803707ea0cd475586b50dbe1ce41db83b9091a15e47608cd901e6059c0a682ad042902760f8839d09fe143403180590dfe07c408b8b6b19d6219c3ea8507013a32d41f78cb2813b0fec03180b7002e2b7404f809d19ca0f441f28cd9066233a40798491076e1d340a743ef80c6016437f8b6b03e21f54283850d09fe33ac4338cdb09e2045c1cb80bf003e00dc068839919ca0fbc10b82cf011e30dc830815b0d6a04ac22a847f19b21b7c7fa9077092233a21f7c06300b2019466f81f10a920fec5fc8cdd03e606b41f787c519c209142f18cec8fab0e5c8588db280b32fc402c408d8996117a02cc11703e21cfc02c87d50fce04b40468107072e030c05b8803091610d422f84cb085d200e237830b099e36546da8802907712dc219844a8fab0e5c02c873f03e2045c06180b700ca018c3ea87e7025e20ec237885d10d233dc2a4887110da0db4235842e90d311ac690485d872e008c00b885d21220de242ec397025e20ec22a806700c60f4423584691a420f846558d029077008c00b837b2122200e0328063100615246d88cf690072174085883a8fcf01643eb47d580b2045c09687e700b211bc84f81168e9f19c47298eac87df06b4818408d88d6427a02cc1f1022e1cfc5f8805907de0e5c0118017011a11c41bd408d8faa0e5c0a2812b00ce01940318ce707a20db404685e3084215744018c8f16ea2dc46818d0707ea0cd42a4824510ba21a43a784bb0af620567ed84fa90070194033855d00c6343c691408d811a018c6478cf91ffe200c0b7817519de33f400f8ffc900700dc07890ba8fab051409580f100ca018c56e8cc3196e32e404583f50faa334c65d47d580c6019456e8cb900ce178c2a4855d10290fbe1cb83ef00b1142e252815c87df0f84673405997e21cfc0a2812b022e03c40f88397018602dc0318d3500b2142c0b483ef085e0f441f28399197e2eec84947d38c1211a21f7c12b028a0fbc28580f109e213fc24087d3007e200c0b4806307a20f943ea80ab07f6310c66247d580c61f546478cba8fab05a4078806500c603646218cb9192233123e9c16900ca018c68d8d291a7e08f406c83fb1f9d142e031839919fd141e283850a80b307c45f883ef1a6a1cfc0a2812b022e03c4032806300b21f543e983f5066a33cc68d8cff1a5208f40b480d91ded33ce078806500c6016401f8cf319ee33e467e823d02ea3a0477b86d11ffe1a640d68f8f19e933ce01f80f100ca018c02c816919e6349c68a8e8104861b4477b869901a206b465d8f8f1a1533ce078806500c633cc68c823f198133ce0788cd28fa7018c3e947d583e22fc41f78d350e7e0514095811701e20304032806300b200843ea8d031a3e34f46968169066200fc06c8d3b0dc21adc34c81ad1a22357c7e1820d19e60ab47ef4d5f842e08a40478cc299a705a46694cc182d233026a0c1d50a7d200e403835110051f560f8873f17e20fbc69a81450fa932460bb8cd28fab0fd403280630732346c67f8d290a9205a406c81f7047a1a6a1f7c0c300c6008c04583ef19222d7a1f7cd410116018c1f783e50fa70e6469e43ef996a0e5c06180b700c610bc3e9848107de1f541a88b8a9a83021c0318399197d142e285866a996b022404380bf00c6007c6a08cb50582056a6a0c089011602dc0318017013a027c1f28cf29a771b447a94605832a05a407886049a6b2fc40f8806700ca018c2f1855d1a82343e2a2881499cf030c05b8023002e10bc240837699c7021c0458d6e99a708f4660c0d91f9d21263bb87348e7f1cfc08b812b020e369c424486b87a20dda39fc1f100c61cfc5f8886a8e7f045c0318bf119c603c40328d17170a1b0c0f88add197a00dc39f83d107c20fa469a83f5066a330468786d11d02339c697817702de34dc6788cd318ea32ac692854903ee20a2687c08700ca018c68b80c100b200843a586b70d320ee40d685791a1a083c10b82210126034c6924ce797e2018c08b8bcd19c5323e01b80f1191d330639f83d1022e018c5f88add197a00dc67180f10a1a33ec647c16917763aaa5f8c39d03e12f360788f528fd705b40ca41f180ce33043f590c31982045c03387eb1bba04bc0328e2503e200c41cb80c3016e07e4286842f07a20fac6ba80cf190201c256ec0b7002e0fac04f47eb9b6207c2366c219011d0d360bb8f52863f05d484a41f19982045c0f8834d206e019c18f434d80ce370407880651bfa041c85c8031072e016401180171ac6021c06786cd0d72023c048821707a22fe46fa8baf035a1aac34c86cb069a043c705844706ed1b360338d63019e01946fe8107217200c435681f900e10c7e1cf83eb1c15027605f80b7003e005c86a809c83e307c40b4806702da3794660811709fe019c0328dcb026603540188397018602dc21783d1073e07e46f1807107d61aac6af86b71d5507c66608117026603540188397018602fc05b801f1a1e10bc6d483d103e20c7c3f586cd15ba13141f4815d073e019c6bb8de31bda2f347554add87a204cc06a803100ce018c56e80590cd631d42f0839f03f201c435486ab0d6e3aac6b88d7b1aee08f41f08f1b1af11b361cb80670c4e3f045f88c97177203c4366835510211fae06180b7072e36a4217806707d60f941f687eb17af0e7c64b47eb82660354018806700c62b7402c866b0bc2) (ReplayFast.packedGroup 6 0x145c2ab8a7e9e3719241408fc69e0735dc2c04ef7867e10241e44ee799a635de2cb885b14d5298e6bb8a6295172a0c42d8a8a9daf16dc7fd4ec19ae2057272cc63d0a2a16548324d078c923d5a505c6430c3117ae2b98567141506fe6838ec11cb23b5c06184cb086a11c441181bf038217ac3278c1a9aff35fc7564ed18c762052760c2051a0e030c76b843b1d81208e015811510453b0668384cb040a3b5c0618e8508e23b447604ed7803a17b2760c1151d813b467428d709d83117c19c8d7100553aae2f9870e9d3311c408a4d358e3618ac79a4d278c3a187c541436589960d9469a80fb08bd341e21b84cb0956341c07d83e108bd341e26586470c5210dc2558e991a0e0efc8068d269d3b1a0c33f4e99877a0efc740c159013210dc00b8d351a21214e0108852907f008441f484f8042213a69ac4cb06ca117c24281148133056410282cf086e132c674802b01320dbc22f80ed1a6939660128027042a03241e74e4783020c02722c7631f1538be07380808187008c061468d8c4a1a343354df58b2a3cba3b3c2ab1871030e06183ce8d4b1a9461445eb8bd617a412484011be91c063ae87848bdb10541e745eb881a09546fa44998e0217ac2f685830ece1262380c7bb19a61d843804e17879e37f61a383390a71343e1248d0e9beb085401483ce9bdb18ac79c8d7a99cb3ab43d6870d0eae33926f2c6010899378e669869d0bfa3e1a2f8c63d0c46339c3bc8cd313421eb42f88eac9b9b11f408c4dcb9f5a11426e0ce5f1af536ce17a829c9b631e446d6cea3052136a6085888e9b4f145c6694811882a20426bfd0cd0f5935ee21990489af3110430c4d7799ce297a6b8c44108d135be085887a9adb184c0824d67888204126b1c2fb1a79204640883cf068a3b9a0a0c2470281357e3128fb09a7f00740ec4d3d8d0a19fa69dcf2108a534d602882389a5b3d143528b76902313144088f668f931f2475645858a2e16dc2c24aa985b22aa2694c1b30a7d349e10a80c1005534861b88d1f83a614fa68dc61d0c4229d2676c17b019533ae28c83e10a7132fe02e8f269073042c442481187ca32fc41c881099a718f47ce483987c2131420e8cfd0a712046408865d02960ecc34985e70d0a08e40e18cd30766188468d883919ce33ac49c8797134520e63108ceb127a26b43cbc2d90f2d20461f0865d077a0efc40888391b2a14e241bc021106d20e6102815919d200ac07681d3047120461de83b3102220e467648118c420ef41d98425102233a268dc621124e339c4914d1180422002408c81119ce206267cc45314e740a414848458042211242fca7114e6216e30f8ce6907320e442f885b0c46339a65fccbf07c20f94262841d0c8e33e4313866b044e33f429f4cf99a0e129c3238cf90cc6344267cc6470cd6181c74590531f0a33e2675c94d125a33ac4a84d19831e21da688d00d04460854687c2550bd1342e1d2855c9a0f006c00c8215018a056a681c0fb023933f628c905299f308e4679c1b303b132fe25383bd197e33b62128ce899d7165466e4ce98406055c0654cd399d2188c4c0863d19a625f2674ca7114e6292c30f8cd299cf18f4669c59519a533962268601051933763208f4e99a714547ce4cc7935a331631d8cc38c563cf265fc06708d1292e320863d1495160631e8580997718ec31e8a8c986f034461b46cd81b21b3265bc08720e932d602f9000992305dc781448f8486123a602c1f7180921a62ca8868807300e46634c6b8cce3eea62cc4c52099306e3149058982b0ff480347b9849a3fe23dbc0d90f7105e60bc87b68f4700bc3d141178306045a285c1830a153046349901a980716547f44765896e1d92437c17f18d5048602e81208f3b033c3ce485781121914323808b182a3a146088f811806316460d860d10ad218632386491da2057a428c689192120d62d18f9490671a1482e4043808641aa418c58b1d390f7e3418ea8843f094472c40a38b42028c10f8087011616b42d487f507be075c6b343df8b5216b41ef48238672117a37cc01b003a083c06483c8843f1fd42d683b7043e1be41e88831019209541e4833f104520c61db86f907a2083c01483c9081a1024411c63d0b26022c2ae88171062145c2c140a38fea038405147018bfa1262051c6f907a216b405143df904607340e48832843f1be42c9808b010e20d42d4886f039e087c380875307be0d5c1a9886108da2142659c0891e892166208882784aa032a411c827039e208a42bc54d0abe205a41ac5ad106920c63118f508df316a437c85ab10ad1be62d585ad0b26021c41885a1039e216410f86f91e7d32ae140829a99230bc47544c8f804a00640ec46c18d8200040068ed6988718542ad4bf98a36168c29d4bf1826242525ddc0d70d2d2dd6776807296e3038405146979b9a1a5a56ec411030a19e427749df89ce3d9a438c6870cfd21b6028811c90d30d5c7f448679c9a24aa42ec2210f41200e1ab835513bd07c601781f08fcf3bc409340db81b63b4a3eac43709551d360c1811e8e7f186419e83ef8a4a00aa1dbc1b91d3107c60678fd100e1045e20584a509dd027604e811711fa073448541178392072c491409d91c223cc0e788e280b3007408a402183e20e6439f809d218e018c02c81f1022e0e5c06180c1016e00841ce8cdb19ca10bc56e83d107c2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f54262885f0c4e0efc32483b30f42357c67588e10c9612ec4068997087a3d9c23e82bf1072186428f8519005636b44ca48e18c76192479384c51abe0b0c42f841d0c4e417c31083bf076610f47b382bf08fa186408c81a30a3e14646ca802b06e215040e1804711c224244cb88390b323cd2470c63b0c4223847ab8f75134a15ac47b4f758c7616643d388150f26063c6fa88889eaf258c43e859910cd2386480887511c2042c0c7902e99d71884489899b135a166425d863d08fa223c433c18f10291e8665d82c31e4e2f54262885f083a0efc1d988670f42192c25d880d1332265c3158ead0f5a1c343c78df5132a1464869853903860dc4145802b0bfe07a47ba857c8f4313143d0863b0c42131442f83bf0c920ecc4d5881d122216643d387931bea269c28c853906e200ac1438fd08f431e843248f67057e3f423d0c62b19ca042c31d8da719d616643d0888a99d7339408588750f431e8482b48678c42244c4cd89af135a12ec31e85990c9a1a747ab87150f5e434c0e1886699773c9c5ea8cbb125610841618f2711fa249c2cc86210766248425d87a70f2637d467589249fd30a0414f430d8e6e0c326d6c3711bea15043c881c31b593f6e28c90d30a7206dc1b8802a8f430a0431386490a32434c3d084a70c313f46313848b087a408c82b4bd59e4e10845ea4f8b861a23e279cc62120292f5679382c317aa267c4938997135a243c25d863b039e16747c58355083a258a5eacbd51e4e0b0c79c8fb31f76073c7ed8783097626640e785950c6e0aa441c8fb51fa11e0e0e785950c7a188432687a70e2a1e0c6018355083a259431b829105523f7e085887c9fb7165431e86210d16266425d87a70f06300c1aa8fc7883a25927ddcfc70ae223827d9c41d123215c44714f398c42264c4d0890b09761a2c2cc8c3b8c6e248c154809d03ae418c61d4bd59e4e0b0c7dd8f3908423f6a224cbd51d5a1eb43bf870d05220a2c2248fb29fb7267c4cb89ad121e12ec31d859d17a93f4620e895c9f8f10744804f399f763c9c16184211e72165431e8bd50976266c484862b039e3ab43d6877f0e1a300c22482909e7318f431089931346242c25d8f389f773c9c7d8cfa312453eb625d89209f4715b420e891898770a4438a864d18762f2c154811899570edc65546dd8ebe1b7409a4f9d8b2a1a74751875905220a34300853308a13d3e2b889c29e7318ac2cc8f3c9e4f3c847934b91897e2e42793c2c31e7e0b0c79c8f4f12fa25a425e897b1e4e11d44c14f4f9e7e3cbc25f8f4f08ea25d27a7c4bf12de12fc797856d084e255a79cc2c31e72261448e89051e9e3cfc4be4f4f876626042cc863b0c461e9c3c98df512fe3bdc72c85b516453ce61618f391e9e25cc4d6890f1f3a3cfc4cf4f9d8b3e073c7cac3570c763e2e3108f878f821a743ae87810a6a17f42254f4f85863cfc7a74f0392ea26bc4d385971e053d5e31089a90c5a3cf27a8c9771bea25c27a7c2c31e723d1431e8621165a1e9c3c983b319ce268c4d08df50c4a10044ce83c9068a3c6a7a2c63d165a2f5279ccf391e7f33a424e4f39924e0ecc4918ce78c42339a79ad0dd0c993c0e3d387931be92e463108b9096472c8c2ab4a278b2a289a674c029003a33a26fac5170b6e15f25c8c3570c7a2e426b1c5e91a83092c585c0ed04f128ee166828105ca0b2a514ca3b0b3a166c5144a3b9476167c5854a278b32165c5134d0f9a1e083a674c34706723502161cd63077a0b0c25984251bea201c6744df5858612ec6b184b3084a0ef4210880d19d333a47b34d63858637d469e8d6305f23c0c798cf2f12d212f44bd4f2f897e12ec4b64df585860ecc32482cf0966357c6fa898312d212f44bd8a6d0c4e25f4793c56d084e25626fac649059e12cc6af84bf097625b44b9897712ea29b4315862712de37d46f1cf350f211e1e3c287870e2a1d746f1828e9e431a145354f038baa0f240118f3099cb41546724ee7803a027a73dc43d08d1378e30084509aef165c2ca8b04998f165c2ca8b0c97ab188432687c10ef23cf438a875d0f5a17cc3158e4d089614cc4d14b2d8b2e16544b74b2b868e14aa591c34709392bf61ae85390a820d1c0e9802a85870b0c545c811150f10046fe83c89503146429d853903a60ce473d83c894db1a442608d0690bf11140ac84aa8b030bac69e449d88020f22161c811059e0ecc2c082c3093a216c42f89aa94c71c4c38a875d0c9a17e4228485f9066216c2f8c5611349127641985f110be2a2c3108a6310b6158454342c38d0a1924312867f1abe19ec161849d20d129ae17b867e94c729ac5408d7714fd16064088ef70766298c3118a6d0b02216c57e8b2d0b3618ec3e0875315f22cac23c8ad506a60f6a57cc63b151b18ac6d345818c462be45928d770b2e2c8c66985810a2216d42ab4a6d94c620441d98a8d10b6188c663847906ea11f408c8f7d12e60d5c2cd8bd514d9331e42d862312e6166c66389aa951b298c40883b30c4617c423e906312de267c31e8a8c8be317c44cf4da78c463cf26bbc5971b4d2a362cb8de294db3eb422945f192de165c2f84a6390220ecc65d885f0c4229b423c8a6308fa217c49386211aee339c3e08a6b20c61d741a8845294db0ecc4088a8b10be188465d8ef71dce2a045468a6d0c56166c79e4ee79e063b9c67385b50a22) (ReplayFast.packedGroup 6 0x2c847434b359676366a242c901166a121420e89650ae223e2536cea30f0229b2242cb350b2a0afc1a384370986217c48089290c4618f459d89751332254c48881cf0d3a1e04601835312ca121440a8ca1831e223259ac9a112030d1c6508b35057e130c42f8dc1083a37f448087ad0ac23ab42b6862b12c220cc4b349018efe073c2b689009bfb10744af8dfd1d5a159c315899d1066268a6fec437098612ac1b2864b0f5a02743c7870d0986217c21b86290c920ecc148828b020e17fc13d845f0afa0dbc2da8a89134637d439f899c8eff130c21b877e9bdb07245024dc1886e130c59d8d7b08da367e6cf84bd0ada25726cfc56d12ad1dfe3bf870d14db300c5368290966b0afc21b84c310be3ec459a4ce98ada248a59acb3b166932861a38ce91b82187431e869d1d461ebc6508d9e9b8316542cc890a9943158457c8e4d039e328441989129b3f2be46d38e4d134618b44198ca099d30d1c4d289231f460ecc6cf8ce91249367e31e861d0f761e346fa8f21125533a615f84370c52100478d83c8967710041e4802900460074240882294db0d2c083845e868f0d1c15f84c3086e12ac1de83bf0b5a3a021b2c01700420d9440043478b5a0afc3148a6d068e2cec6748d9b92ea12f44cc4d9588e2235a674c629198e10dc32483b3050233a25a8cb511bea2d32674c62319d12cee1a38b3b057d35ee4c984bd12dd34a625e894499d318642888cd2967716b426186291a0e1a145368b3b19d234a44c9856f11e134a625e896f0ade23aa674c62b0c4618f45968f3c96772cec661c99b097a25da59dc3b31cb10d1e1a38928966b248425e891a868f0afc1a389229643130c21b865980aa014422f43478ada11b448c42bf8cb20afc4c042c38b5233a215fc2c3057e10041e78345068e2b3a58dc2631c952b3e312864905021862422cd29041d0f2e2698a3285870b0c32c82bf0d0a0f2c58d840d0bae2b3c4224a2d945a25e258dc40116690b0e15f82c3151716a42008e16902337f41e642c3857e2f5432c8a8b057e0b0c4084a8d8c7a3cf2161c59519d6188c31e8e8507660b0c58d8b2f164212d43e08769209210c423442c3876625e420e82c30a2a165431184b519a528b625a897a90230afc32c8a8b19d616ac31e8b1916522c9c58e84b5151a16644088a2c9517196448e4a339bea3b945454785a0761e1232cc2bf0cb22cec5194b3581862cd43404b3b8d0a030c33f85d5166b0be417d8edc9467196415f83cb8baa0f2a32cc2bf0cb216ac6754659857e2f5432c82bf166a330c5198b3a99870afc32c83b3198626b431d8b350c42265c4c6890f133e35ec2ce8e5e889b042c2264cc3857e19644c684b7198534a628f8d28966b12dc25d8b348f07166c1ab8f388efb0d5422546598efa0afc6ca8b3b17aa1a2c31883b319d619647d98fbb1b5a1e0a32cc63d0c42264c4d18989121612ec32c4d958efa1a2c31282bf1a0e33ac25988108efb0afc5ea877c99cf01541bd4cc3857e28ce4088cea8efb0afc3be8a3316752bf63168da6946728cc3be4a8b8b6e29f6317867094670afc5198d9f151528ce15f80c3097620445194a7988663ce2519c3cd0052009c1a38afd1f5d1df66ca82bf0766339c53c8a33096e18f43108a7d0efa16543dd87611af6266253ec4b71bda330c53e8a34946728cc25d8b371b362cc2519c98f1466330e2ca8af8946728cc53ec59915f129e653b8a79134a18f43108cc31b8229f2661cded124129e653b89a50c7a18846618a7899cf0ecc6738e5990b6268a350c1cf0d4136b625b84bb130d365615f8ceb057e36544088d9f896e261a6cdc56f13f9365625d881094ef12dc25d8a7699d710041e54ce7896e12ec59c4c3b821633925eac40108420f2a59dcce908020f3a591cd9b1b4215346cf477d8c7a18845a38a3d167619662cc8dc0889318847ce42c58c2a155a15fc2bf0cb229ac162898108920afc1628985076616a44be85ad120a073c2c985150b5625a45ea84bd12f6109c4ac83530a6a1df43c68df50afa2c8c4bf4bd58b5225f431183b31cb22f542db897e97ab16a44be862307662c8c72c4449923a0b1615f84490cca196432f85ab05891be632c867e858b192433f85d50cf60f24833834509560b1430c4449857e16ac2d485ad0b2611244d6899f124e243c4b981cf097e3e52224c3b3089212fc67386f8972340ac22946f9857e16a42d685ab089212fc37c86210cb2164c7a28c3b134111265c886f9057e16a42d5896f039e18f4310859308920a447da871512ae19342138f2e964716d45914449821621fc224847d12e911264b781cf12ee18f43158448972333ac5ea82bf0b260ecc5c84bd597aa0afa675c2bf0b5a16a44854bd58b5616b448146f9857e0ecc37c8bd50b56246a37cc5a91245129e3248a3b094e1be48068f1b005532ee25f87a697ab12fc6734b238b563bdc5914845883a109442280ca959f0bec33f42bf9e420afa544c6850cf526962ca8599143523fe541856315110afe79382bf11fe10744ac83e1209625fc2b588ec91ff0afc793841d12b225f42b888ec91c3150429d83711f111e8616a8ebc85872c742b68ace857f3c9c21082c31e4e2f54262885f0c4e417c31083bf0c920ecc15f894b12a2255447f87fd097618f42cc87a70f2637d421e8fdb129d0afe65d82c31e4e)) (q (ReplayFast.packedGroup 6 0x322617b8c8888470d5c2114ac989be20ca211c35515910be617c85d71d51104e211841301953c863498328865b1a4c750832c9e0718641f7c52307dd3b961af845e9d0f167474347c98c561f22743c61f039e1a743c0c7811d460a4414581070bfe3a1c22f4a3f8b3a165451f4ecb8976187c2f78533056d3af634285cf10663ad662485e89d5f1a147544e8f8216379634e885f0eb23792743c34b0a693a062d58d5e8aff14542bf4e7986aa20ea72fc7a70a2a409272cceb717c33efc1464a2980ce2f82513ca27145121a631e86211cf221a25c8c10b1721394e29c805503a919ce7568e530ce53926063842e9c8b16d426780c2998b18746624e17896a391424a430d831e0c343264e07887e18626fec18f207d37de1a88de39d6a20ea6e0c601077936c616a8e9c9aff042c815884098070d4479c4bd580aa3b2c1bb426584ca097c36a4b5d8c7618f45ae4b57887a18625a8c40b07912d3e26784f4969b042c420453d8a3214f25a1c38d0aad2d06267867e967716a48694b378b5214ea595c433076a2c461a8844b07b61d443ad4a8b9d2e3ab2544c433085129e600d802906ed27de313902285d718f417545ef8bde1c5414585fb0bea3cf224bc433092d27864fb85670ad227824fbcad30ae627da520c263060d1f7e01087de850f0a1c144802a90bf188c757484f8c7e18f45a045ef8f6a17ba2f6c5ed07e11be631590388d431a842cb859914551a8651f859f162517c62d48d5e877b072414542eb8c7618fc5a142b78c7e29e20dfc3390799030e341867a813302645ea809919d60bac49382bf0132132c2d586290c92030c342866b0d0a19242ea82b681870afc06185ab037d030e31186f905d60afc04c80c3077a2d745a18b4f16ae17c4520863f096a1a821dec9ab132e0ef425a898c8df32a2c04cc2bf0986026421b885f08422cea04ccb11013117c6520859d16ad02661758927057e0bac04c84c30c521be4342884f0be125ce2d68d068be326ac41985f1133d213e2d48d071e7d1be617582bf0132130c42f86f91356265c4d6899f12e618ec315859b15111be637c8369109e0ce41b9802b0a3e10dc3248629050e1862544c4bd1b4d243e2d485408df310dc261845f1d3216a45908540877b2be44cf859d121d026617582bf086e130c255841d109e0ef40ab8425019602642eb8a8881330afc261843709560bac20e884f01320f8422f81071656240c4d68927133e243c37c89aa81330ef41df85ab01312cae15f84c307c20bac1df885f166e10dc26183e108be11c408a801b16560d1e3248346966f10dc261845f08e2130c20e884f0b56217c08a8b2111c12cd6704866f1c0d2c4623782be960312f425a8b008187030c2658401079e00a4013801d068a121c41142eb857e11bc1754b07839e07344db4b038d16174c2ae8a8d849617a2486c90d097212d4583490d966e12f458142eb85d624346754a818a4a1862486c2bf05d6243421c85ec94db073c0e689ba9473266425a898e938715bc4e149139d1e0b2a486c4cb0802398c1e7845f004e007474c4901924212d448f478f8c5216ac265905e8f1b187479e46f98c56073c6bf44a7896a23ba242c949096a252a15bc3cf0cfe0adc83943478502306a175c2eb057e130c1a3862920be16ac2d483b3134211ac6cd885a85d70d1c24282bf0c52130c82f859305d618ac30e8a8c85d7130c314905f05d616a44d1856f11f5121615f84c30c52417c2d585a91c9216b442f8485084e129c2f5c5eb0ac215b44b045eb8bd6257a242c2bf098618a482f85ab0b5239242d6885f1af6129c24284bd0ac22652242c56112e10d9619c849c85d70bac37c4347857e10dc261885f068e0d943c68b35125216a431e86290766188c3c78d07090a1a14781478f8b523cfa3c6c36512520afc21b84c3095610741de83bf06ca0d1c3c6885316211e363c7862306da240c31e83b31222269c2cc85170f761e346fa857d1b8226ba3c7c437098612ac1de83bf0f1e2074588478f92a610dc261836d08be041c1d989011e42240c4d389110c9626bc3c78a330e6213cc7c5490189860db421b845f0842192c0838903076628e44808db1169a145c2be8dc116a124060e48a0886cb0d1c15f8437098612ac1d9890118060efc1de8de306ca130c2d4836d086e117c08389030c9612ac3148a810f1e1eb4756862b14d91e3e481870d0f1e0a444898df5121a072447a49139226072447d4365886e0d945884de386da240c20e89190ace24926e0c5b51511300e15f84370986217c59d85a91e7e16a426186290766341c2428685198618ac6f18cc30c963d446fa84bd13292c462d4809892030afc21b8901083a0d1c1b6890320a12a0632486851eaa19fa481c5a9209524061a382bf0986217c48085a912063cfc31e85a9098618a468384850d0a2be46d38a6d8c5a26a2481c5a91e7e0afc261885f120216a431483b31a0e12143428925125618b46f18df4920316a431483b30b2e16644818d07090a1a144b8877f12ee3ab43d6878f0b091dfe315862d162112162d490d303a22a021a3c2bf086e130c42f8347120224a4242864b13422cd41d984c3086e108448881cf0a2a1dfc2be8a6d0f211dfe2da8a89135e266448881cf103a254c261885f086e18a4324877f0e6211c40d1888d031e0c243378df70502) (ReplayFast.packedGroup 6 0x45ee28c85cf106611942ab5179897633928bbc3b510b545d613e8d7ea2670aac14e4da383f208046d1478b805e15dc899878b0d6545ce70081311bb12f8613e8be09c1b07e410081ff1c19350e2a48d429a5734ac2a48d14a2e316a42f44d099a9614cc6aa47dd8fba34228b7c45d06f545b62f1855ca2d710f425848e18b5e23823f2c5ad1abd034e265836d0fca034a78bc937097624ca221c02708863c5c67084a8a2d3260c25d8998a2cf12ec4be50eb926a12dc49946d38c861b4a7b9c935096a24da68fc5b106e6347a78ac51f03a2034a6f6c4e70cf536d616c90eb202930867b9879c943305f43038db51842032c1c98a190fa53086303825704b6156250ccc2f0aad0496078812487cf0f9c78a49bf937e29ec0e58a18960f0154610837a946b2c1c6f68a34a2cb073447c51638bfe0a2a8b0c24f04cd457e0d6823d03c14576354807090cb219403b515b81c245661f58f148bab13ac2ea51578c4e18a45df51559306042c49451538c4a25928a8c5d321a9453e2e985e8a0fb11a4236907ca28716842e48683228617a22c0c17f0b01309613e8c24a29b1d3425450418b6a4102604c01b18112dbe5b78297229711942ae51498b623b32866d0cd00553ad634285a91d6913b6276867ea0cb060c83251478bb2156266dc43d068918d626284a8862b18d418a416f82de059c66d51458c52191c261866aa287030c62483dea283134c85a513f806e0344047859f212544f63118928a27716bc2a051398b8e3b8a89bc25521a944d612181e4a267033c03a513184aa0852897ca0d138a073c4dd512d8392072c541512180664482895c03300e543760fa90dca25306ec0f65127804a0452892c02f011d448e806820c9ccb06041638e649d37403474d512183f601c288fc2430e2d447601780729afb006488e4ce18306056a666cd7d19c2333288ec02706f1446e0968d509cdb039c73651198b6214e288bc96712ba134c4ad5115808a046a071c0e3034d444e78e83850027003400987c4a22325544cd818f111d443e1e18f169ebf44347aa829e83b701540ed436b871a14644818b3b06d63d7c2ad510d8a460e442ad510b8eae1dcc27d510988160f1a883c5210ab1172e20085cb0b2144160cc910385de020a790c2d104e63c82880c055207536c63bc903f0e62133c6d883089cbf187c72f4bbb847a2eea589cb550b362c4a87fc17b01d63caa87ec3330082005287dc177179943e612880caa1ef0fd419a8382842303cc0b3814e8383084410681c10b2143d60bb8128a1e7424c77f8120a1e30ec407384ff1f7535f609981311af943be2e485e8a1d743ac39847d589861f525a0c2d5168138ce06b807496eb0354090803116e9377e13e86f883231ecc3bb819109f134de6ef8e331a6d43b62c683c8a1d71c64874c27d0561439e21e84e708d1439630a829ea1c7345c2a68d329fa73f4c03a50e18b5a1a4c13985e8a1bf156c7cdc615054536b62aa8fb48d9b00dc36642f98d0a0be22bec5950af915fe2ca857e945b36b45164d218b663482069c5af1f3500e6069803898b3169462c4bdb81a22f6a667c4c1199d42c62d890b0a0d718ec8354d278c46349a3e3c2470f8d1c9e0b58726a1bb1bcc3578071000a078277cc0891df1436621085c707911f3e27a87cf0e1d3ad641985cf1d6a19f286bcebd0cf943560758f6297c32f8480a50cf80923b52866cf551af1432e30b829c8ba30e4c2e88556a19314741b18538a18f150429d851d06ed0ade25b82b699c304cc0968ce0a187185414e50c18dc21aaa85fc43308a142f600b802306ed42ee0c180caa173100421750b39daa1b0a858c51f03a214ea855ce8b0ab242562e385d3042934166378214999f136c7b34843908633ec6828ccea12309f4830507588ee0aaa835c6410c7a2ab2834c39509de11a2803c3630872117a720c5f50e1d38fe16c9006971b0b545204b1189762c441ed85f9171938ee71d8e3f0cde3902832c18505954176323905ca0c30b64158505d9eaa2d5a161c2c3079141260649048a0b309241064e498172392282acfdb1eaf3d5c2f450519eae3f6a7c6c51b0a763e34826c0550a713bf60628efca09302f413c4e538c2a06d47294c6f817631ba0b1c18102c53c660128f18a0770ce40155037867239822e1c5c30e5a1caa818c0090e2d40be1398238a057094c10a4345868a0f1a351c6a30515346e3118d1aa04b0a7c14e902384ae07b280dc25b0bbd405616c8308a00f29047df8b76a00320d40d98fd09fff2d442574ffd8b8e20d27edcfdb0bd138567aa861890cf12f443341ef83de343470a8e0e9ff307245bb4ff5817602e41804fd18b9a08327c6c51b1f1a14ea7aac2831fa1030603280c11ea92f0e0278bc29eaf02ec05e85de83df07bc7ab4fdb880e10ba7e8c28500553eee202842e9f6b09640f646738c5619ca3a7c62b0e9d3ece02f90d89f6317cc2254fa385561b0a7cec18f097a13ea595c597165507be0fd81ef1a2d3e561ae8f8b88820a1430c4f8995ba0a8a66ec62319b93dd616c82ae9eaf387470a8d248d83018436040ff81fa03fc30c4f459e8a38740fc8d24869310fc1a446a596ee0b643524e1789a6385a7aac0bf06020a827a8c4e108d13d160fb82011a2d31861738c609e7f0aac14f4f3d883610b47ec457d8a2a15f2793c2f70cf9))) (q (q (ReplayFast.packedGroup 6 0xaac0e2812f17d5025e0498627191e03bc305860904e604ac3ce8165020a05ec1368bc917ba30740188f5301aa39f4357803b012d09b613680250f3a182c30481050302024c15181ed0a86060c09580ef0066178c01d87490d5207fc03b474982ca3c7c3a48f5317f62fb43e38bf68f3b09b43ce4847807644aa3cec01f0c121a7c1338468838b18941558bce82830734504409384ea024c00c83b1010104de09b85470a92329a09bcc670a8a317a049c27304ea00640a0812b0c4e323c077802504da2de45b585e300762e6c0498b7302d23d4c36b8ee9026e07140f68b7d0a8e07cc84041c58c0e2d0a09bc0ef04e609d400c814116d604ac136803b01262dcc0b48f531cfa178c02e8627191e2de401386070c4a18a41bd8b8b008214cc52f8aed15a2278c42581c50ad2005487e8aeb069e2e4c2ab8ac30d3e0f944ec8b628127178c5cd8627191e2de400c8141004e007c32b86250c523c1c5cb867b01260dec5c5853315de2bb44f1866f0ad22e2450c8aea8127007c30584190f720a7409b809282833c340cd40978c4a01cc03a812b03fe1d9a049c60b0c12024c0bd81048127109c0d2403b8076024c1cb86070c16178c2ab8097192e0e745c5917d0f39025e30380930bc6155c1cb8fc12026182c30482a3189211a2049c03b072e09b434f814104da1a7c2f1809700ce00ec1cb860704ea09cc2d6821701262e2c0cd91570742015486b88470ab1024e136869f02ca025c01d839704ea09cc10b809280770e7c1cc86070c1600ec5c785e30622155c3ced013053d00ee1368273012e1a7c112803b033718941558b8482830594293804304ea09cc10b8b8b0127066c0a08093024d050631386070cae18943148bef08ca178c1d0837522ae149c33d855908420154029848b02822f120cdc6250256066c1558bea83371894314812b02620aac611850d0915024e04b8397042e066c112809283371b4435b80cf2249024e03386270c0e189431482750b5a085c5db83a106ea455c2f190d70ab2108402a8847091500ee0958165012e024c093803b073e2d8a049c39f16d500ee01d834b012e0e5c31386250c5209d410b86d10d6e2764049835106a62c9c2b989ea8127024c3ce80d116e6066c11b49d98dae1dbc36886b7018e019c330826d0b5a085c1e883f101261e742f18fb7067e02a405580d11736150c2e08b730af23c1c0bd9004908f404c0b2812b028211dc11b83d113b2455c0298b67173a211c5e249d9976e2e2c5f788478f3a3bfc093414182ca182c23b8465046e0f440a08a19028a0a720a0c1070256052414b814117562d8c5e08ba1174e2ef45d981ff07fe091c337882f0f79050601b814121e62dac5ee81ff03e105066188b73185a309c02d80cf07fe050204bc21704da0e5c13a869f02ca0204042812b005a0114021917d08ee08dc1e88bcf108e1ae404b8bb0908f3ca45e68bea8a4f013c8ab45098b8e441a27ec4fd03f207cc68644fd9c1e07fc68b43018a122e5215dc88912fe042c49240c38b421914345862508de0aec33584fd0c6e11f423084650d1e21bc4ec85e91c1a277429380c306220c0224dc1830936057a180c68b0b4217a42e385cd0232211c10b8300908f332c27c884703f208046e28f011ad1211e42381f719be3c0465c4847999a34ac44444f9a14a429a061c6250d16030c32285a1057613f423e89d90bd2171c2da868f099e211c10384f8908f168434589d90bd2383429384610d1e1734180c301108d29f66d4892a908f0a8c72981d68603030c0c28301159e146c0eb45278d16189432285a1057619ac27e89dd018627642f4846f08fa1184202884717f208e453e80b9084a039c27783750936149a53ec6450b42189415d84fd1f7619142d08625057613f4345866b098a27642f48e0d08c22b744ee823922fd277607083ed1f75276632285a101860aec345862509fa19ac2308405108e178c0768fbb098a0f8c27791390b22312406283191f3527460f981f91a2519c633888728ee31dc46f781f919e91dc60ff81f319ed0af625d88ec85771a3c345847d1a2a171c2da82bb09fe19a426780c30b42189415e8d0709f321cc27c867191e2063c47344f991e213e43b88e510ce2277453e89d88ce323ec3bd87370ee2394433890150c5e274215ec4611a2a173432286250b16448c15e86189a2b1a2c31b8405108e168468a85e89c1b19142e685c708c20c66312912885771a2c31b85a10c8a189415d83190bd217342e38e0c863303b418c824b044609e2706c46122510aee34586370622101442382bb1a2b03b418c82231dfa32a2188c1471cd90aee34586370b4217a42e38d1509fe19a42378405108e030c322868f055211847e8842f1c920aec18885891f5e383215dc6690b421a2c31282bb22fe0a8c683909b8202056a7e8c5cd080a109485d87dd221e3e241408e8c9c1b332c83185711b4715944b04ccba136368c0fb8cca9a2b1a2c31b846f027e04623eecd151c1a1f7268ac1fd03fe07cc68a45298b4209242e685e88a4f04647e880570c2a149c2948105005545fe7cd8fd085770aec7fa4fd18c8a189430c8acf05063f428bec0e5028e02128a1c0e50092020242acfaf06e9076e1bd802903b5211e23a80c30616133c4068067004221542698469087a211a061c5c92286030c26784ff0615) (ReplayFast.packedGroup 6 0xf8406f8e488f3300046a68165030a05fc6a287991aa51dbe05980011a9a15240f246f79e1e02cc0008d4d0dee150c0f246f79e3e02ac0008d4d02ca1dbc6a986f71ab605fc6a2879997e235223b7c17d030235246a28fd502451bde1fb8d590d030e947db45c581b2035c6a481a519610e160b28181070a35121c3c0d722410b8603b839f073a35541d08d56830f05ec6a28b7f1a8d001e2f18d5c80031db40038d5d1a8a32c40358001030d001e6a282e1018a06e400385c5196204c46a4817b02fe3f546ad838721e917166a281a51a920c4488d43878db21d1c0dc81ed1b5a150c6ab83fb073a0e220c3cd4902fa354c0bf8d5b02f6351c17080c5037207b400385431aba2dfc36b876f0f8d000665882e101aa04c40008d5d000e06c46a5803300e21aa478f818702ca0e1a1c2cfd51ea50006658813101aa059413583850002000c0198fcf1a9609040c38bc51a9d0e1609882e101aa05941c2807100122e921c2c06b00b60b840b280d5175a3b6c6a382470302354a170cd45018a1db4658838500d604c40378d5d1a920b840bd817f0362402c7ea8d5b1b5a150c6ab90f507f601b21c3cf5303023f521c2ccb1018a07fc1008d4b1aa2353c14b8d45030e35241109008800f03140f68dad1aae150c0b280b9000e0e14658839d070e356c1fd8d4515d60e221c3c18502fe35140c38d48870b3c343a080470a7a342444a4007818a35140f6854302ca049c36c8e7d0e8e1abc47e8cb1073a01dc003838685c307fc6a5406d8db21d1c1c4406b80da35340358d4484d70ff41ff8d57037b11946ad406d8a8e07e46a28245026235240bf817d1ab6354c0f286f70e5a1f1a035c1311a9205f46a9817f1ab619bc1ff8d510b6a0174135806d0d0206f417087991e6e0e2403589e9074a355a135c17d1aa6091c0bf8d5b0cde0ffc0bd8d4701120594363872d04d61712170c17d1aa6091c0bf8d5b0cde0ffc2e281bd818a2e7c5ce85430a8a07b414a8d57037a1e72006c00d071609ae2a19012830f32c406a8d5302ca02fc5cf8b9d030e357413582e103fe352c6a881b1201e2fcc14a85430aa2355c30c839d178e356c0c18d471faa2e0c80886d91cfa35543a386af067a01cc2228007070a0fd47eb42e1996203540b282e11a9600cc5c9807085c3061c6ae8cb101aa354c5f98d57073a2f1c03c8d5b0d52060c78f8b831a8d09ae65880d51aa605946a7823f060a08041358f2c830f32c406a8d5302ca2fb40c38d470306356c33782e103ba353a170ccb101aa061c6a381831ab60ffc5f68d5302ca02fc02d8b9f173a0b840ff8d4b1aa206c45e3900f052a355c2a9861902060cf46aa8f9f202240c435442e19aa6356c33783ff0b6a03540b28f2d0ede1f1c2a18681201e20bc3de8d4a83bb0354182820103ba0b825f9c0c50aaa402a5e3c0d502ca0e741fd86c1048e08fc6ae83818bc6353a0c3cbed1962061c6ab83fd0701061e0c4814b030e2e7c5ce876701f22fb4658838107f235645e3833f02ca02fc6588b9f173a40446aa8055074240ec7aa85531af10e0607c808902ca0e025f6c0c7017202fc65880a9048e09046a98d4f209e06046a48d451a8e04c45e28bc79a9600cc0ff8bac978b0bd47f847c580b609142a387c50e2e00148ae4bc180ce3f625d9c0ed1a9d2eae5c38ba793b2354a5c3c23f048e353c6ae80ed080e31723b6c3111aa1079e3b685c4801f05d402e800b1e763c947ac800f03cd002e004800b170d2e860f38ef10f952e4e7768f96971303ac6a44aeb8e8639f40934ab780c60394065416b82d608fc38b4aa99a8e0ab40ad4aa3847a39746a7433d867a3f3253ed17d1aa128660be819e93bb0c746a849d9852e354247ec1471aa10d961f083648f371294742476d8eda1e6a466ca411f7e0ef209bc63d026d21d65428b2919ca2d62425c43520f9211e5548ab88f732adc16c8aa08f3b118c30c476788ce06ea276c47b055509b653e88cc844b3d5414e41c590ea241408588fc83371a1427641378c7e1904551403b84e604dc01d81c503362dcc0a28137170a0716139879d0076308c0d2c1431cd9024e1988fc4807700ec04983a50349024e2f180930c0e155c8094093826e09cc0498b7d0f3a314a049c0930c5209cc10b822504da1d9c3ce8beb1e02071409e91148f3b18940a382aa838b07140a38bce8ecf1d9c0a38bb084db09b409b827303362dac5c7812b02d2049c36c87470bc600ec60a8b9a84db089409b862504e6085c13682ab0f3a2dac5b18f01027e2d9a3cec60704ea178c20183a70ab2020400e839484db182c14f4137807606942f1826d0c0e0e942ab901303fe04dc47a47498c4a1d22136c22104d91d9e31282ab17611d261558c82857f0f245a883cd018e0afc0ad84aa84db08945d5803b04e609b409582170f4509b63128766834b189c8a9811d92be15bc474409780a60472049c2730c4a024c155813f012d024e0498019003e09d41368cad034a033c5d88415013d06965f5809304e609d43138c8f187209b400f8cad034a308c09880ef178e211a0d2c41b034909b604b862904da04ac08c426d818e024c00f80970c4e323c61c80fb180e09b43dc8c2301aa2fac0778bf3108d09b6305829c812f09b43128273012e0aac3138c8f18720714313862920c621dc0e6887284db024c1398625012e)) (q (ReplayFast.packedGroup 6 0xb60328001005a078c6ad402d80ca00343b68cb10002032c2038d5d0a8a090419187c2801b353c3b68cb1001a150c1c2802d1a9a06f4807858b1a9600cc2018d570a8a0e746ae8075081a1aa40a98d58805b003400085470a9235746ab824f145100363b68cb1001a01946a681f910520034033806522d900363b68cb1000e00045cf8b9d001a07e40ff8d4d1a96354462e81b107e60a54016833d1aaa100c6ab8d8702561f146528d48801b00346ae8001048a01ac6a64245848a000462e83f30726355c2008405175635646ad876d1962022c1ce8323005a2342122c001048a35340de824b201e352c2c58589079d162e3b6802d196116263b68cb1073a00cc1f98f0a848b00346ae800100d732a4122876d1962000406483f300d60e241e7c69f1aad0e261ce869680d71db4658806b0e8a3ba40f2400d800200321c2c76d196207e40ff8d4d201e352a1c0c2411e75061e0c3815a864705dc6a241bd800232720c3c2ad1df502ae28d853e805b061c6a285c51a9e0004034802d0d3e355c1ce80ab014e2bac035838900ca15246a6418781aa35242e28d4f000204ac4ee8f4a805b32c406a8d490b8a353c0008d451aa20c74016812b1e9500b62e28d4f049635341268d5303f2093c6ae8547014e00b2035c001019a17146a7806b1aba1a7c0658d570802037c19a8d5882a71cf487b40df873a3f12009c16d20050036076806a80173524658800d00160e02006c00122c20032005c065001500366a48cb11a9e0034000879f1a9a037c7998d491962003405883f300022e7c5ce84ef0026123421e8fd51a8e3e5c0dd86d10dc2054c15682150b162d5c14a8d5080272e7c5ce8012825327646a64013822e35641fa8d570aaa1d9c0f6400d84b2002e3cf8d4c800f2e7c5ce80270252355c0de8d470202040c00383f307fa0fec1fa8d5d1ab6356425283cf0b121862003c1bd1a8e35140c380ef003e00040038d5b070a002c6ae83230822032c075882b01ce35246a78cb102623302005c0071ab60e140de8d47003e002c4158d4e801704a46ab800d1a9a15340038d5b070a002c6a28187003e07dc00981691e0e35221c2c00d1a9a04a46ab8d45030e0e1412a8d5d0a9a003c1298d52870b17141248d4e801b09440038d5b0016351400f80011e0e10146a480cb02d2039c6588131000e356c0de8d470252355c6a2818701de3f3c360808b073635646aa84a51cc5002e00f8001019a078a003c1291aae03bc6a290f50db21d1c0038d4d02ee061c005800d1e49002e0de8d4702062e7c5ce85c51a9e092c89485430f31001e0038d4f0252355c1c28d5d0a9a09246a28177030e03bc3cc800b1e490e160038d4f1a8a05dc0c380ef049e0e147928323837a351c013802501161ec46ac40079a8a05dc0948d5700ba061c07780190b8a1f9c65881a51a9223f46ae83231f9e1b1c0958747000e3b52191c02501163564191858d226123f62e28d4502ee04a46ab8187105f15340fb8012864706f46a38d4501de0ab41638d5321ea0c8c77d47e78b8a35140bb81291aae061c0fa854900251ec6206858d042a05641e740139e3a004c1c547998252355c6a280ef003e000406680cb080a10046ad8c911ab106f60a5876e8253100c00c81bd025238bc65841298f32353c01381bd08820e546a280ef000211946ad8177025239f43d8812b026235240758cd68f6317142a18d45030e2e7c5ce90dd1a9a0a1c2aa81011aba351c1ff8ef8837b06f473e86af074e32c43cc8d4f07463bac6aa41bd9a8a1ec40bb81bc8f63351407781288f330924000869e8edf0a146b3448f800207dc0fc8d4f156e32c21c2c01f000203347b142e1842a420c10742878aa618620c3c187174e0a141438b9f173a091c6ae858b1af10a1e0c382871aba091c5d342878476009410a823b003e061c0138019004a2e7c5ce8287088207b40f0c5510c31077684183b6830f007c6a682451aba00042038aa281bf19b46a481691a9e00040988d51052e354c5c381dc80f307d4719406b849e3d8a016c7e72269001e1cb83af17c63552000c0011a9e001c65883b114f900060038cb1034a35240008d4d02ca07dc11e80d9005a0e5c1d383ad1aae35542a48331222630043b7402d8002353411e81f7000e32c40b280b91d92021404086a71aaa3424095801d1a9606b448789e30732355c7348d450a861f9c0f04007800235340fc802d01aa35240bd817d1a8a351c6a98007030e123c36b8e7d000a3ba435782e10a8644d2003c02d01ae353c0358006805b037c0008d4d03f205940168d570a920e7488982431aa623f41c28eed00f100b60008d4d03f21e646ad80df02ca20bc6ac808b005a23f46a98cb51eb2351412187b103bd23f60be8d490f8b04c46a2402d905e356404580011a9a07e43cc8d5b01be059405f8b9f173a1f146ae88fd1f3e2ebc0388d551a9600b400283370742118c2a1854f0c3242241438ff11a9d23f60008d4d00be059435488fd200520be1d2882e91fb08f41c0482f867e00046a681f90f32031c0628b9f173a3edc37b8e85200a10f40ab87c7a01a085237bc5210b1a156206fc0011a9a07e406380ab04d635743cc8d5b07f60fdc6ab8d59067e037c1cb839f1f6e35541f090d91c91037e05587991ab60fec6ab86f70d520fdc6ac833f00ea00b401a83a51aaa) (ReplayFast.packedGroup 6 0xb643d68c7d8e3230a263cc59b12450c66625843d05a211f40d181190b36418c1e8847906ea197431b83191b2619c463c822d22fa36740ff8cd098f336ac736820119a10c6632e863707a2198c32a866707b21c9c00080db0462332c2f4825906320a540f04c679d7e268a111c2230bd1312e16782d10cd219742cd83d108da312c4d185d9887a139c6f68bc508d2414c2ec8ef698bf2a144938c5d8b9237b2625c46f08e211ac2cd89a11326312c2678f67029631745248a53180e228a62ec59b1f061eb438c8c5d212224e262ec59b1299312e3258e971f0530c630586110c2e1f1a0dac61500ce0de481d81b50a7513ae2758fe6984f18543088617201a42aa3a2c745095d305608081609727059c5c9402d81d600b2603c18f11491df60b48f96888712ec3be43bf877e110a601c599043930060bf8c7c8b9716842e547e38fc619f25fdc3f521512e961d28ba48d831a4c3604bf389963b925f8c521228d2fb6067911c97c7019487c4bc7854a44125d3c5ad174d2f162618f688b170ec42c54bc18b4631e25ddc5a122712c463108b10976706cc6824baf8c4240f224cc63f09312eb62d68e888bdf188c2f748698b3621a2531c62114c51f8e3f18ebc975712ec6fb4ba98c8e2d5a5d3c2d1205d2cae25b8b2a892f12dc24b4a8185062a021a0c3370682117a5d2c40313d12e7e7db8463050e15625cec0511d752e4e0688194971309542c68f40970f0e942878ccf046d024e1cc809293f327e42b78b24914b40544528f829707139c8294b3f83da403c28f853a967b173c4284b398b5a33cc8174b33831e3842598c62120311b4e26486d295d712fc6014ab78b66341a016c40700592aa61b6890281630b4434980b083b701540ed4aa3a2e634ba53ece091bc204c469c4a29810e016c06790c494070a040808e6e93fb1484292821493d708e4167913093d314345ca49e380a645ba4eec45d0231276622d811884af0a7414f8257225127466fd8dc70262345a47ec621202d2346172884d85020a72055c5a3015520be16a82ae905710f47c944f385b233147c187c90f6a13cc415482985b220a43e4482b8e6e4052414c4cf09e63d9c0a58db4900740cc7c147e78976369a3e2c4bb0c463a3a019c0330ab10ebe1d783748f8705a40ca47bf83fe0e7c299878a8f631854142828306ba36fa3cfc10b128d1e663138d2120b91db62d780ab1f1e31623a2c15b02c2060c25447278e4e1d144f6476794ae0d5c52c474593d61c9c1a889e28e4f200c4f546f79f623ab2379c5c910a11b1e1fb8fe28d830b442d691448d37453480e40dd81ba1a5e025809e8d031a0423689668d0311bc4d7857311f517362e48eae8b8b11e42378fae8b1704f481a4589808e3b52282c6f71d09123e0c2867c879f16ac3488e548713165472f43858c46392a1c0c9d11a4607fc709432785ca0c9680982a28647168489c850f21190a6e3228fb884e30a046d942518b9a312a046c36f0119078e0f189fd03c609443168b33101a15bc75a8b3083c709440f18ba884a3078c315827104a22cf2138c62b0c5a2cfc28c8a030aae0e3413841e38c56078c59c862b1406109c138c57315c109ae14a81e9052e318c6bc833c84a315bc5014245876e0a8a0f1c62d0b9e262a02cc02700b106f60858920830f25e40a9c10b123d04a62058ff281d30b3419340b184e60c92056c2cd02b501e60bd81a0801f019400740758b6214fa035c2d50ce500ce30a829a805b096c7fb400b82560464421400981f60572003c0d90701000e027903a8003001c6a78001047e354c11e8128800300040048d4d1a8a000c3b68cb101d603b46a4879f1a9d00260588d45000603343b68cb10012352c07580ed1a92353c098908b2241002600180bb0012355c0d881ed0aaa09ac6ae40099a8a000c3b683fd07f603ac6ae800b1ab500060048d4d13b20002004cd4500061db4658800902622e22004c0091a8a000c019802d02d22e22016c02d1a9e35143b68fb3196100ce6a28003019a1db465880ad1ddd00b60048d45000603343b68cb101d243446a44009800602f405d848e800f03b400140019aa6000c5d9802d0112351c0048d4502ea000c3b68cb1000e00040758d4902623d4c36b8095030d00b66a28175000603343b68cb100b63cec7948d45000603343b68cb100b6001c00080eb01da35246a78b8315521c9a007c1b10679003623c82aa8007000c6ab80670002100c413800f1ab2022c6ae80031aae100c019800d005a353411e876d196207d42e280010a8e2f0434d8d5302ea3512007c0031aae1a042a1802d001a01ac6a980331a9a08f42e2800f1a8901ae0018d57080600045e040338006355c033800104d635740198d5b07ee35641d28f2b0ba63eda019c00308ca355a001c0330162000a019c76d196200342e2802d1a9a08f40fa85490711000e006802d1a9a08f43b68cb103ea17146a28d510066150c0358d5d073a0e241fd8d5b001614140018d53185e0c4c856400383ea44d43798f0f1cfa1aa4837800300f101ae006802d1a9a08f42e2806a806700340168d4d047a17140198d5d00d70ff441740339a8a00340168d4d047a1db465881f5000215241ce881717761f0c3df8d591ab6002c89b858d0046213420e8b50805b094403280011e563564019802d1aad00ce032800104e1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d122e2c3a30b8a1e6647d857312cd17163e4874f05b224f42db893a874725544a88aa1129d008e33386550cc619a416882cf063205e44518067004608d426d84cf0c96214c3cc85191332254c49f89a7135e18bc16c87ce846b25d44a282351261008e21e82cf0cd2198c0148023004e007428e874520760e8c5d44235899e08d428c877f1d5a1eac7288ebf12ed08d621e8f8b1f5e1d12060c17900ce136c0aa848b0cd20b3c27488a3063210f416886630caa030411a861521360a0c142901d07460ce404b903b0f3201240a4818912ea251449888a512ed0e8e30a86670a7108d64fb825682ab19a4167843d0cce0554013851d077e17143a2415582f211f408c806709b6133c1858669059e13a427288a3087a198c32a865d0cce05547aa905d1eda27dc28d851f020a12941d18235045a14dc1f888c78cba199c82a43a38cba199c2a090c7195a0fac63541558cd20b3c033843d0032074c3a28b370a362d441b8913a80cf10f433486550cce12a42348067067e055446384790746414a463c155118e088e21e8669095211a419f80670caa199c11183a393ee434c0e98f54844710f433484a908d2102419f82d10cce0e5482b83a30556430a0aac8c7087a19a425482cf1ece11a419f806702aa089414e82a10036426c0628223071a07b2111c155087a19a423488c70542414c2aa8222918b249c46287ad0e1a1c64145893d185e073450944ed9a6a4242111c65d0cce088a0aac8c7087a19a4234815509da11e48298509052a1e5a276c2d109da10f433484a907860b3c7b3846905a2414c3cb909b055611dc7244155918e10f433482cf1ece11a40aa90570f2e426c0628c308f2f198c32a82870545055621e82cf0cd23d9c23484a91dee195416881791146102419f80670296198c32e86670232232c82988c91502418c3cb8231045a32b48be815500560f8402b47979dee0cfc03385e90a9e15541f083e50622417402b8ccb038627044618a0f0f2e275a465c2d1001923262ca8927059e0b442ca893d1efa3dac3858f4d21d226b416c8950918f0b3c3348f6711460b4432e86671de6391c12d85e89187273c2ca89d2914710f433486630cba139c6f689df095210348338469083a3f92450cabb0b2a2af2449cce50bb324cc0858878836b10f458784e71bda32944ef417988de17648368669059e11b421e86630cba05e427389df1fca11a20bcc2d1059e231c06086550cc619a42ec83bf112610f44648179011a00ac7aa8225053e04140f58e4682f323244638669059e17642368471036a10f4168869b078605e446541e7850e0a7a0bcc8c3206a041c2a1848d08ca228c7b38d37023e060415088a10aaa29f4337817907fe091c0f348cb8bb20f0c16882cf118e10f423484e91ef63a2c15048c985a20b3c46380c10caa198c33485d908da0efc83688930cba10f4333905304ae13a47aa909b01362c848878cad18d5231e23882d10555229e32e86670bd2109412848a39146165445e856d11b9228e45188d711b2377c45348c59f0615b457a48a1825611ac0d18aa3206a2282461c1a31ce2333a450cdaf1c0204b46ec4893887a0a0c0dd829e8bb311b432e846f036a0c6421e82cf05a219a42ec846b08e2224c22f810712ea230c450856d159522867c187ad0e1a24c47b58a5114d2301c45048c391862ad454d8b0f180e2c12449c2d1036a19a416788c508d611c40d1831908de117419c837900920aac42188c3119215bc44948c5887a1a6c3a28d7d08bd06d623881b4907b146c7c541b585a20c644c0836d0cba19a4167846f08da17641b183730cc611ac22e81b5099e23144bb89750f92251416c883d20b92316267836d06e6146c28c8ed51506231c46588c9118a2a862db874e95070b440d182ab108506d6334846d19fa19a47b38bc513020db41b1837308da10f433186550cce11a430c810103692606334846f087a117c23882d1087a198c32a86670a8214e45b6851907b30aac12b4319887a0b3c334866707a20c641ec90c908e2260422f8bc10d363bdc5a8846893030c641ec83730cce432432e8669059e11bc1e8846d0bb20b443318655055610f4060905d1eaa146412b487590fa20664a1818f12b90f6618c859707a20b3c40c847908fa2a0c08c89271efa0f6443a87131ed624f243ac5970c961d74229898087b319a433186550cba199c1a583d910ea150240cc81915420c642cb83d1087a0b3c334866718f2240c64b8ca70a82070c54185390a3a127440184a909ce26b2653c8e50ad224ea652d0670951325e63c859713560c6411380aa98f3206418c83d1087a0b3c3348e9314f242f43a2910106722fe415f4c2f85b230a240cc3192162165c1e8843d0cd2197433383ab1b7e2f04481890f0c2a1474116842b0bd2206424e8fb5095230bc1514c6b93d617a262fd029051d2a8618c8597124e2a8428d83ab1b7d312e16c87c8874711a41d1853893bf10f427389df0cfe282c0c0909a95430c642cb892707a20b3c541c51b0cce14ec7d78c6a90eb08d400043198b36165c325865d18960c64239847508ee418c43a8a7118be2a0c52f83510c5634ea43ac59b18960c6423b90630c9611d42cb82cf0cba26846728b25154231746ef88748633166c2cb82cf05a2197418c8939133e317463c894d1342166c4d18c919f06) (ReplayFast.packedGroup 6 0x21dc27688788183055433482cf004611ac23b8473199e136c168843d08d2414c15580c082a3455444640c18232079c84d8a0301720214421888c8047055416882cf1146008c21e8669018212ac2678151032226bc68d88a30cce24ac4cd894112aa261432084bb0fce1de473b8afd0be61f340e189a91e72434c18c419182a219a421e80c10956133c0aa82d1059e228c011819108e211b4888861d133624ac4a08955111e259c320886712ee06d408390b709e906d67b5909d0e25064645189ae82a303040aa82d102a2254c0c8866902aa0b3c01186630caa24fc21e84ab099e44f480e8471036a20746cd83bf0786266416c83b3125222344d5827d1cb228cc08389a7011a2a044118f55020906d631d8999194240fa0c8c669087a12ac16882cf004605542678d1b0c7645a43dd8f4d127e254c16c86750bea0aba0a8c63b0cd210f406084ab099e0b44011861d02a206440da8067173106d60a882d1059e24b40c881510cd210f4060901d05a20b3c4518023036a041c22f846d067233146948d11011a19a421e84ab099e40743318cc51a520f0c7aa905d074608d608283ee836b05441688ddf122d06460a882d112950546334843d018212ac26782cf02a206446258a4683230544167802309e624520a8c669087a030425584cf203a055416882cf091a06d411a84bd097620a449987f70ff624c41e1893d1f061d3c3e48191048e16ec16d86d508e21b940d1887902a2063c1558de6846b19a421e80c10956133c62582cf126d06d60118af881830b3c011814b036a133c27284e90e9a056c00f826d0c3a0ea431d80c10ef21f3485a85b5046903060aa82d1059e228c33480c1124224dc4a58ebf11a64242060c4bd0cee2514033847108da42dc06086f78ada253233bc4bb0cee245448e8c0708e221da33bc4bd10523c5c498847108da42dc060856d12710ea613682cf036a1d3445183a91986266c25d898508da42dc2e2c96709eb15b44d143a9859e228c4a082cf05a2228c4aa82cf114624ac320826d0c3a0b3c0da84e92136133c16888a3004610f41d48471222240fc4cd43a98c822bf473b861d0d3a1d643bc87cd0f5a19544c289a90dee27dc18cc53318cd09b61678155114626bc16781b5099e052c0aa82d1004609b2185c2d5053909b61368471127e254c4948db519422662136c63b1a3645a43bc87bb0f9a3d3449f895305b2390483041b5859e052c0aa82d11146008c0da846d08f609b48b489af0616228c4d7863b149a1f3c53a426d887a0b3c23481b508f60ea423682d10346052c0aa88a300460c6488882ab0232002c1368d90863318ec7c18cc50f5a3c5c03384f309da1dfc537430b8c76188c3dd8f4d12a6424449f41b5859e198c21e84690caa19a482981b50a421e7484d8f931c9106d633482cf20a610f423482d11146198c32a865d0cce06d4334866320a60b3c61341e78cc619540f342358cba199c11a4155859e11d445182cf02aa008c168830b122a0b44167802302aa0c2c2378941126e24cc31d87c508fa21e2185c64108de0c2c48e877f0e6211f43a2430b88de11f43118641061625a44a3897b10ce2202185c27d0c46190479787bb10be3d340858da9185e21ea0aac023087a0b3c16886690cba199c23c846f08fa11d40aa906b061613d42e287cf104e019c25d899b10720c647b5870b0e1a39447a6873121223b140a5825d0956133c7b88676904f09f43108e770c9a217c0e18737021636a4869887b20c640540e686708f9f1dfc398874590ee24ac4908745122d1dfe3108fad0ef1171648e86230b8a193439b8985128e25ec440874585b23ada2e2c06704fa26144bd88810632063c35181c321a623b40e6897c89eb24cc78b89150c4217646f2430b8cba11e40aa866908ea41b43339053099e13a41858cad0dea17a218cc06705b23c5a15fce511ff508c666482011b1d08ae84d8ea502b50556237843d059e198c32a8f93221e13a484d815b0c32006428d8c3504563162033c9470976252a011c02308f208c403384cf059e228c18c82d102a908c620e8022836b1e5c7338ef30bd105e658e8595163d05564a2897702aa25d2060c9671286259443a88a5125d008e0da80c10046019c2748179087a0afc23e8231135616544d042bf836a019c27484e509b6133c0bc865d0cce122c1858cad0bd2109441341b58182008c0338465059e13a427284db114605e418c843d0cc619544ba81b51502133c1858669059e19743338b03195a030c2f480cb01c227ac0ec8c8f003a0afc3a241b5899e0c2c65680c3118d0306060817900ce136c01182cf09d2133c4518319087a0b3c16881b50b8a08c633482cf077e0f0c3a2801f00320dec62c8231114d06d632589450efe3ab43d9877712ee312c27a8a988183019c33482cf099e228c18c843d05a2198c32a80c10a423e2c3a283c3128a25dc0aacc4b126103060118669059e019c27484e5099e228c18c82d10cc619743338155018218540da87c90e9e0b542da82a300ca08d665685e8836b22844d18595124e231413e8aac82ab25140aa8c4b036a165458a41559272165454f40c180ce119427484e50ab601940f58edc8047019c2328669059e133c4518179063210f416886630caa199c0aa80c1046a008c3e785c513ee146414a855a8f9f10f41e1851b1f16)) (q (ReplayFast.packedGroup 6 0xefc3b984f6877f1c643b18a890852180415a846f148906460da8928830f008c0c881b5131e061c23e8882830f008c0c888ef036a263c23c895b05a2252405a89870256063c03781a3030e15c44c44187825611e433390d308de04642c48187199106460da80b50046199c0c88921133211e423e895d110a23c42b8899321a6412c23781c3069628b44bd81bd19f1064633382d1059e02d40da83bf089e12d431f819108f224fc40e84db134212148b28e76890b166c20e89748323199c16882cf016a06d41df844f090a13ec23e88790fc609f444782d903221dcc33a44fb8cce0b3c0da82d1016a0efc2278485096a24fc446896508e2260c21984fb0ee619d44d78b4f106519d625a8ece89f71c343ab8b770886070c59d89a0890b063c242830905aa19f427d87730eae2d3433a846f127e40544d74675926640544c244fb896a13ea242c4b50e621cd43ab8777169a3eac27b84cf106626bc2378984889f24a448a87f308fa21dc0c790d712561d144248faa877f24b448b895304fa245c23e887b1afe079e2378946836b0b4424281b503cd0ea619b84eb072906d622781b5090a02d401183a9145a15cc67288ec8753121405a83bf086a113c0da83a91ed61c543da870d090a0084011865d0cce3e0c2b3856d0cea1b944d484710bb22222372c6670dca1f8c4d146e58cc6195433390c921a614640e98e148ceb12d44c887e31315121622783a9036a02d401182d10cba19d424286e508da3dac386873112b612d437b8eb708e221f237bcf6b0e261ddc16a82d912ce19fc26784f708e221d2372c1b5089e008c05a8a2d19ca0ea413e864110be201c4ac86e512fa136c4bf856911d91b962cd841d12d1121605a802305a2121422781b50dca11b44a146e599ca251a33ac675016a20344ae84db132a15a44784675816a264c33a859b016a257420e896c8ceb113c1d4827d0c8206d405a802310be28b4236895c8c6700e43828f22889f0b3c48a82d1122e02d44908023123e238c227892b0fe6199c2b9856912321b9433a45bb82c2040c0138632836b06d42dd89190ae6238a2ddc5bb0dee11ec84f46f7816a06d449081b500461bdc48f82d1036a245c1d481b5089e24aa37bc1b511c6199c33a85690dcb136c49246779d523ed415146758fc619d42b08569138119d64e18a7e8b77195433482d1059e008c05a8107075206d42dd846d0cce33a45278a5d14b6297c227856114ca1f8c5304633982a057c063818308d206043cb83948b7711b441b843508be13ce80383730c6506d60838023059e0b443348655036a16ec279843508be11b48038373107e18ce21a8f55183627dc7b6822302be031c0c185f3872a11a2279c2d1036a251c1688023036a252421980b50b7612141d4827d0c82199c27981c30a82434c29d834b129e14443168bae89e70b440da83a904fa2ddc401870b0e2a25547a687b51d5a18b4279894e8b7706d4168894d05a206d42b788e6836b06d423685bb11da17cc2b4897e8be7201c26d856f12f917663b98731031e0fbc75b45bb836a111c085847b213e21cc2b482bb0ade221c26dc6630caa199c858904b0a323e520dac3a904fa136c3cc82d9036a3e0a279c82f0cf9136e33384db0fc613b64b0856911d1136e2b385730cce1f8c47a444f89a6312a1f7cb4109ed0efe2b988f0875302d41678937059e008c05a8f7305a224b41d4847108da24bc32e8879031e24d41df84f70ace1dd43bd893b0f5e1cdc7c18eb712820b542e78ea8877f133c26989411066159c49d43a9859e245416783a9004624d421987f9016a24dc7b983ef125e113c1a582b708961d7c3ae87150f663ab47c18e4d0c5a14c41df444f8c7e0b3c333841d1262113c49c859b1d95113e8258bc1127624f42cb8afc87df0b3c2b988e4877f250449d8eb512710ea6167893287471724267867a86333c7c09042dba2b627aa136c1eb0ba615620c5c18b0a71089607384270d4d088e30a8d6c83cf15cc47341e38dee250a0c5cf6d03a615020aacf5502a902d623b80b482ab3c441124153819e409a060c24b054502d601182cf08ea11cc23580b50182054c0aa898f02a2260c0c6893e82ab324487588931265054e48f8929123a24643158ead0f5a1d5c41d83510842246a060c46b08e611d401180c1123e24ac494891d1232137c0aa86330c5a20cc49240c188ea11cc2358023059e19740a989851266260c26f867f04fa0b540c580c11d5a06d63d681918e320aba060c62d0181062e698862d106625fa0a9c4f10316263c441893503c6054c698418b896e062c449893e831706340c58150831b4264420418b896e33946d4810b09be21f40aac567018320cc15d40b588d611d401182d11292251c4a9891710f612dc61d4023859e0b440aa88a3004611ac05a80c112aa254c496891710f609f43cf86f8818311dc01140b5804611dc167846b199e052c27888a3091a03040c58191016a176408584ed1309062e060802308ee0b3c667814b09e2228c2468191036a02d649589150fea1fc47c182d9189622943da867307fe062c0c68737016a090476241b5859e228c0118ccf029603040aa866908d611cc26d8663036a25044b3827d1ed61c2c7a682b10ada0b5411189a2836b3e0c37c84ed0f5a180413d8933125e1d5c2278355175233f449c4191911e) (ReplayFast.packedGroup 6 0x56c222822a8eb7139c3ad45dd877e257c27388330bba1b923adc83320a51d562cd8595158d1d3625f89568e8b12ec4ae45ef831e22e21dfc9590bde256c48c847d077d1cd625b84330216317c22645ef92b2257c4ad85ef0b2a15f44b14705842a44c41298ea88bdf12dc2198919023625942f785331e710706129864303820a2474d467b8b9e20cc5b7867c8bbb15bc2b089e48afb00342e48685017e19ec62485cc894300347548c490cf5108e1da84b906ae10cc41d875b0eaa1e4c3b0857d1c8a1252144c3450942177208dc11b0c76259a0cfc2890209046e0cf811b062f1a1462e41a795ae108c576419f8c7a258a0c5c4dd1f95046e31f895a817f16840c540b78b4e19aa032c3171431007e0f48558801b00340328e1f0019005e2d583ee801b344400f8017054a003200fc46d084e046a00bc427017e02dc00f8017033e04ac2368dbc833f11ec3eb411b901a207484f8807097633943f94065854e0032031c2f1054500862618fa6801b1cd4382811b017e00840cf800d00c601946c682ab08de427a032c7050236007c7f0846f0555018e03280630ee100363fe800d031e1d1440640218042069c2138800834f003439a87050ffa02fc05b806500c620340d3818f09f1003608d8705001a1f7a3a2c4750e891cd601088250e6a11e441647458e0a0aac08d4735823618c438282aa8df316cc11c4473814e01ca08dc11b08e61c1437c87e088e711cc08d87db0e0b11ec68844739a2211cc23d8447213d11ce70f8d11023611ec23987e922f2203208dc12b1a22007c00b86f9023611cc76c46f988da344237bc4371c9d1b9637286f716a615c457846f78ad6159457646e593ce28342b18a108dbb298c14685fb0c02372a33ac5e918de2c2a242c51f036214ea0cdc2ff033509e60a18393028e039c23b842f0b5602040218555008e018c0f580cb04e209e488184850472087a13cc27103d60e4c23b842f0b56006c2aa85e70cea121413c8eb900762eb433583e3177519d600d8ba720b119a68b389928cab28d44df46039d4e17a2242c667004612122f9c40919b5049e1bd83770b5e434a023c047076238ba036c06d024d1286250840b068916ee21d845e8a27381c86642358c2608d2036c3fd00d913ee02681d889ef18ec3208aae89e704fc4ee44db842243040f3416f82de33bc0b48cd8890b19746b1440d881a43b2082c159088a0412221cac515f60d5458443ef8c5231921d1c09917890d761ae88f90ac223d21aec5650ade269a113c4bf12b1088e4c184bf12e9079e01880d5026601c20c8c39b189e00d4432418b8d0a43ba0c3c5b1031642c41ae41038c2a156205ac0b5161a167c51e40b58b3a166c5154075947e28f42cc8b5480470b3c33486550cba008c05a81b5030e040c0c881e71472266449f864104fa01d44c18223044e0e8c0c7847111190e8e0838f6b0e1a1cc43898777133228e432e8be106120fbc4d74227931e24fc238888d031e089c4d085951356110c39a87771f5613dc1d189ae8887063c75b901505aa17344d7422788da10d422f881d09e5088e4cc86230f821ddc11189a110be041c23890b7111a3e744ba4223934e11b42b1896480eb079c0da8187134e01d44d0856511f101d603a81e7059e06d449f8641016a008c51c81030446070c73b42238206188c0f381b5016a0b3c49f8641004628e403a869d0eb2110a03ac22703ce06d411189a100ea1d74221c1b503ce008c4c7866710760d2c2a0422380ea1d7401181e7036a263c21980b51332166c2218fc712e901d601181e7036a263c2198103059e24fc13e8641030e269c311807509b6268203ac7130e3e040c0f382cf036a24fc13e828b038601d44ba859717f226aa03ac485020e079c0da881d00460b3c3348667083a16ec27d80ab00ea147411185ed01363db227dc1e7036a02d44cc81030046263c219881d059e24fc51c81870cba0d2c1b8836108963d543ab87730cea26bc27d8ea90546175c85881ec89f70b54614448583ce06d4167893f020612143898f6a89b7207428985950b36180c4d589750c5e26bc2ea85cd05fa0bfc76e4485836a008c0f3898f0eba2102227c62f0853134c38743bf90fa45d449741e788fa0efc167818708de040c227842903ce15ac4bf41e782060644167846f03ce0efc2278023023210a40108397090a21e413e84db0ebe1c5414581c3039a16ec4438b3717f21474111888b11c22cac43f44db859e040c0c8846f03ce0efc2278119085212142198021072e20ec221834b110e008c16786670a72062c2dd8222890b063c0378b4d02161b72227c8e510e645d447644298852113c6bf827d08f224ba227c47912b110a623c887c877f008c0c3898b11de15ac23c895a83cf008c05a82cf0206261c237893712f6063423e88388323008c168894905a206d40c881e712a506460da82d112a60b441678103125a11f46b7818c820702d4490819108f22464237891d0046247c21987f305a2040c48b814b1202199c23e811910ee063c88584430896248c1a585390446062a081c191030e02d401182cf05a20efc48b847d10ee11e426781031242063c0d1846f0232362415d89190ad6238a1dfc191016a0b441df892108fa21dc0c78916877f064405a8023059e0efa081c16102be040c01380c70be50efe4808921123e))) (q (q (ReplayFast.packedGroup 6 0x174c3ed909505ca3c82162c46d1812002c314845906120c8c162800a86131a4c87085ad1a0e425217dc6290d26130c3ea8bc5015a0a6c1b242eb8f1a0bec2b9856d11e50b165138b3d0b8a0414662401f9cb6007a150c2ef05da047211ad0e11e42174c03c82e080d718a432384370c31002e005846d00d5078e6db8f0882f318a421d87f0826f430c5a1411d883205e2005c06b08f601ac20c811d03d201ac1c6800b05024254162400b80d604740f5800b0c6210ac065818522650476005806b071a157462185d309c205e203dc2f305ea032a005c07b03d201ac08e800b212a078c035407b80d60e346218136801710641408649071a20cc31882ab026e07ac0f481e30b6a154442682d505ea19cc23480cb0c12144c03d81a30016223a0f1c38d1b06155a0bcc42b019504de3188f3e823b109c03541059b3e35ea081c2270ada27b425f89f480d701ac21a81030b6a173c2e2874f099e3d8403581030b6a173c2e2863108e20aac150410380d6078c318861d08d611c408185c50d0a19f43f1811d1bda0bdc2c985a10b5615cc2b68137140a225458082f882073e0c3da873700d611ac08182c508ca18c415581e3034605e459a8308820718c41558103099e0c2c3e4410380d62124336843508d218a42a9879d068e318c3618ff5010901ae08184cf00d616d42e7874f0b8901ae08184cf00d618c408285c50d0a1f8c08e8ded0b5615cc2b68a0513ea27b45d589fe820b040c0828465058904160f18103099e1f2416a8c4b0c5619b431d839305d608d40f5806b053a119409f85570c1a181c29084670962112c3fe81051cd5112e0ee84b10032112c272815c88cf24e42b7880c8897133c25880cb084a3cc43c68a8b1aee265a1c9c61308ce155a175c06b0c62122a11ad14b020505e60f186710ade15cc2f78ae2820720cc2e2863b00d6040c0bc85b50b8e09ec14081e30c563e0c33987ad05b21ee4386882f051608d43f389cd0ade2a9211ac8c30a620e4a0bcc1030b8e16d4419806b046a15542348431087a13d47c187ab1ca21eb43ab874f05d618745168779089627e40bc859522822c62225c44b0a5e445c2b988f289eb208c412881d09ea2b8457a8aef0b2a3b2a1c9c573152d08d608185b510661d22081c83300d6078c318848b020620e42ab8463072609e411a8733050e09ec14085c51f061eb438687191eea3c5c49c882f198a14c4145473398c6141614b86c2846b197c32b85e9193a00ec77e41039066171403588330c62122c284855d0ab2040c1518849027e078c42984631f061ed439b87a110761ccc41682350a0a3992399c84900d620cc318848b0a1215742ac810305460e4c09f81e310a60b540a38463025620ec416850510b20334070842506ea015c0e181d7042e1ccc414883f123d1cce7c187ad0e1a1f2433983ff05161ccc7f6827f048230146718cbf222e37241cf8cde90b3040c15180cb05ea27f2429c10304a60a8a406cf17118633122edc9a5124d01ae27f84770c620aac2ed85b510a6155423490cb00d62032429c5b5101a0a8633982d50541203656485c48e930a8c16a86730b89176e210837508ee2b2431882ab10a61c9c3a484ff06ea214c3938c851092203414c85db1073184c2a98468901b0dd442987271c76271c406881d107227c2429c56f0ae622e45618ad11072297a424c103053d1d563aa895e907f18ac25a84d3151520ee332865b0bd120e625f8c3a8f731ee42b68a94906f200422f44e189c213a47c4482f948615b4524482d895212ac04c8e46905329742b68a7a904f29642b68a70904b29942b68a8490472d242b68ae8903b2b642b68b28901b23642b688be8e9b061406540e985ca03a22adc1e90ab51cce39983068e8b1dfc289443f887e1ff22eec74512b10bee17d895a844f1d341138abe8bb71e742ab45bb8bb641ec2048ee28ac3403410944b18502060c0ee82a2888b167418641c18d0a17242d081c10b99056e0ad846f02390efe075832c823b04744b242fb8972255a15cc2b913790be63bc85d88573073c4d9415b92b20ae42b085dd0baa056c4af83bf0b2a258c17c85cd05f6108e21280ca877f11f425842b98bba15840ad895f05720efc27388331b4623a215cc6250b9a0ae42dd43bf82361d541df84230f8a11f422288b08847295c52d8423124d16ee3428c5d099a0a6a1dfc3bf1581003600685ba900f003442c4803801a33b211ac00d0469144e0068512900300345ce4187801a061a0aac00d02a900b6006802c8f6300343d84129801a04a2135c00d04d51ff60068f028ff300347af4251801a09423fbc00d1e55000e0068002867b003419e47f3801a44023f8c00d1c291fa60068f6c8fc300348a847df801a44da3edc00d21a91f5e00690fe8f9f003481d47b3801a41723d7c00d18c1104e00684128f33003479e477f801a3d52196c00d06591dee00688e08e7f003439f4777801a413a3bac00d19511dc60068cac8ec70034783475f801a3122133c00d04cd1d6e0068ea0819700340654417801a105a015c00d005510ee006843a8ac325940ad895f0ac23c9c4b045dd9912056a258c11b123225743e2887c888b22f421188b4877f2b9c2118ada84570d5c458415b877e177431286850c8608ac262843d09ce317474e883302b612c477b846884571d6c1df415b8302) (ReplayFast.packedGroup 6 0xe3402386430012189c31885a90d0a09b421a847121920e8c1b9877f1836147c1c943a380120e342d4826d08e210d402386850c86189c318890f1b7e06dc30a839380b2018e321806307b109b602385d503360a84065842d071a011c342826d075200242d48631072629e419d8e9308d20cf459b861505f90cf602382a10afa190c0048627067a0a046184393808e0d76150819b046909b6023838d03360a8411a89e1072611dc1ae826d18750e4e004838d0b52011c2ea819b054236fc28e8235072a147c30a86130c6211a417ec48b0d0a01642ea819b204a0a8c15286790cea1dc42f442a185fa175c757417985420d8c0bc42a18a3214f429c9149054106d631385af0da606d4169438d808e45ec004436b89ce3a42187c4bf11d50b6e29b85128543189c29c86510cca20da135c30f181d05e628c837302f1011e0238427008e11ac1354299a16215045fc82da84db09e411341e383c6318a135c009008e09ac2d4842108360cec27f8469072a0e847c8426b8a3209b42e885a9084210b419d838d01960e447a841ed8c4e191441e4185830a13ba02cc1ed1f6a2a32023c047072618c400480590f6216a413582ab053109ae023800900b21ec480982a10545040e2d483ab0a81011e1c9800900b216a48258b3b008e1ec4318810305561b0c13541038012146413680590b5210643d8842b02060bbc1b590e105a242c42e3808305c10e4e23d8058871b16a46df8c450a75016602c827909d90dfe3bf8c1a861316a430a8308856b185415a43658b12433c2a0435d86ba15a42b988ba86bb22442b3889683331a4c0cc43098a3e0a8c7da900f0bd10bb601587e905d70d846df42b59ca614ea016cc1121c200b40584299a04a121414f42798ae6159c47a4235884a105406540598c62002402c89031676015428c85a90c4e174411a82790916432421a83470fe2318c7fa842e84f311c400482350a32240c59d80550b52189c42a837706763ff478d8bb284d714643138f8b001e3cfa11ac62712062cec28c805506c21dfc11a83e11d920fac13582719e1214146db426b8a32189c7c5879d001e423a11ac29d04d60a8a0ccc2d107d20dfa02cc9031676015428c85a90c4e17440cc80590916432421a87f118c60bbc3ad810301c23c2202cc47116760a9448180550ff214642e885a90c4e0ddc19d839108d2392402c84ef05322ea20ccc5190ba2240c59d805506da0d84245877f054a0a740aa82ef0845047e17f84e30cfd041625f8970817b0a041924033898219aa004c009006623cc2b4899c81071a4c20385e30856200c19440338c620d7200fc43508d1002e014820c8013002c004803308ee007a019c2a505ca09c405884e11955007e0058b3d00120a9430e844b20d6007c01985b5080e178c2e98bc7017a1f6c06585c51822020c212862b05aa289c7988ec68067002c225869300120a94870803305da0bbc08f855d020a164c51385e9082a3272082c00b00120a9401982ed05de047c2ab8613167a0a842e282d50d2611a42678267020a04de2d585e8823f1a4c34f84030bd2032c33383be8067002c870801f167a112c8358009054a00cc0f5811f026e171402c842501960664861829d0aae09ec13c8149020e08d4315878d20723eb441342358c5640e42ed4137854a04da08fc00b21c2007c2258b3d083210542e28a271e623312082c1050f5101662178b9501da020a00fc4710013007c004801788d60462004c01f0232002c00b8a3b05ca1e3c0048e4902f63c8411a40098016007c00b86490c5228ec14084e10dee002430c86c1074620c41db914a802f007c08c811f083a002c20a85ab084a040c177801f05d6132c22581070d263d7402c8c63002e0ad422e85ec856b10d400582ef167a171431584e906de1f543cb814b04f63e0c81c87ad105e1c6415a42eb85de1a4c1688c63002d047e00f8119023e11b47244205886e130c34d411f803e046421a800b017a0c24005844b003e016424e811f167a02f42e2862b144e41ac175845b095d02f620c842b071a16b4081401f8c62007c05e841d0842122a081c6930eb6453c06540bd801602f451d8103085a106c23382050a120d92081c0bd003e002c59e8103046a1714724863b0c560e4c270c6930b4216ec2e3875b0bd108d651d82e50502106421582a3040b2f8c1db81570645040e1728281040e0c24102842b046902f600f800b167a112c05e8427085a106c2e28467144e109c0814467a1c2174c06582ef08cd040e66282270ae6040a233c19d1e410e4e5138f310f190c26724869306110e36150844b07260e32225c5c70a12438410f4393823a1f840f585590a4a084a1c6c4190d2604743ad85d30c0502f600f800b0c62122c1d282a1017a04741b783231d16437a1b7c43d09d211a205ec1eb0ba6342a056c0b9017a13ba00fc63108da007c05684211c7902b6235846d00161a4c72480ad06130c2413982d10b5a006c59c82fb81c23f6a056c01f00420c8c513800b167a11b42e2862b0c760baa00fc00b015a1e3c1b783e107d62eec16282130a4a007a162c2d1167102b6005846d167a17146be82c508d6101426786931c9213bc5ca875b086e130c23287c905f60b5425780ad06510b1623582c486cb0a04185c2e504890bee8468364858b11b46be800b1c920bec1624309a1c2)) (q (ReplayFast.packedGroup 6 0x14fc3288618864b129488442658d760f541eb83f7011603445ed8193038e099472b42dd880a1d3213bc61f0ff1045e321879c81d3006c89340c780121a4c063820b14760b3417285a1064e16341928277100603a414086f3022e163c103887b03ae1a3c322830310ea0d1416e8c1b023205446d043458d2630f4335849f07c60d142878468864b1a4c3eb832885bb0ab42bc832505b9045e16690650da6045a192c24707fe307c33785c285bb091c15686450af2311c335849f1b8605d416e872b0e5a0c941fe8e1b07c6143a192c247050217042a18324818f0c9c51d80c70812102c1e28ec0864f0a045dd832690f7081c1f44875a25e21d48968a6d143921d6506912d1479113625d810b0bb20a363868757051a1804226463984c6072460186391ff1144e322851290d3074c0e8802a8e9f16a45438401178241e45e08bf900aa189c19c874e8fe718640db81010fe521965788af70b6e2bca42cc06101160fd479d42b9831e36c20e5c1cb057121264248399073e340242ac6211975214e3118f3490a3008c63a8238909b05f40bf8e9c9093382c1ce8cfe893b41cc24e45eb803217aa042cb7b01ca021231ac63502ba244a423cd75197a0e6c6b9484180b60184699483f9bb604c41cd8ddc907b38941fd8e2887bf408c7da83de906f16c40558e88906b1dfc015851310c21dba417d0b10056074c272482d8efe095a414c5b10a3e074429f443b8c26347c21d48279f563acc42048259f4a20d2411c055005519b631384f70cda2d74140881d8a362ea2406c6210c4629623fec5390a760154289436186c20dc43bf47f98c42188c53847e9942a15945ad41cb839a072c50b47e18fc22422221c61f08851f9e49381cd124e073c4dc429f850a0a7a3c2c23903661d6a2fbc35514cd110e7c385f70bf21e1429a422f8a5a110c1ab822e8fc312ec48242ff85fe08d205bc645016d0fc606280c70bbd0f06265835f078208a41f846178c2e144a014c0291a7d1ee630f859d039e395a253c4a711e11ed61ab84508f670bdc2e6422f86a62b4a115c22f045515062618540853316c414c47b1854a00b23d6c2a505ca02c23d5cb2d133d1ea62e390e081d30a94074429b8d260a6a3d0c645015607b43cb479f8c1a14fa144c61905121642064c0c91d611e5e1b9836306fd1e0e15288d08baf29e42eb477b887e00ac30b839108d1140e0bd85028eb70b94815474f8a361eca3a4c28105ca0a8a3a2c34b121d039607282388e67172441a8317206d1bde2d882388dcb30840a941838306032a019c69100651b4e21680ca81430134050469f998e2c4a34dc0ed085d1a1e2b383288cff10f450541a78ba2069a33bc61f17b119d64238b5889330ed424c46418c8218f455541c1862e0702339c5c70a422d0a338c953031e2662336c63b0c7e2d1231ac0c5041d18c625f87828c5710b47f5422b916608ac45c454799f618ac70145458a8e151471645d18c6218d459345a58b4a17442c8463586a20d54586463186a60d5457f40338c8e00ca315c39b1c0918761e28e948c0f18fc59846038c2e3dda2fec8b5117e134c45b45ef82d21bfa21fcd79087e00aa2f6c6450a42306a2f5c02706f5175e2d4851f0a7d15262eb85470a92390a2ebce250a8a38aa2b9c5731a3a151469145a38b42168c2c845d184aa08322e2d13121c109be137820e8b77014c1bd45038a062ed22d1c3e3217115ce2a38d428ad338dc71a839b1a49159e05d80c503410006018802f0001065e06a81968abb408c14f437f8fd20dfa182c305024237122a0c4370a820ce425740d38bfa1142006c0d306da3c540e9800c8ab3026421e86348aa3010c68b4541886e3ffc3ea453d9ade1e7c4554505817630c227acfdf123113ae2758fe489630bd425844ed8bd61b92272c2eb0ef5138e0758c00823f1a1c08f42eb8a3a0baa21cc43917e504e609c89d889c318f481044df80b63b6a233c61d2279112e02d8fd288470d44588424b84962cfa1c4c63d071105ae06c816a87df190473b43e98b463e321ecc4bf10d10e8e4a68887031e264a1c6cd1912410cf63488972845f0d541a988c0814308bc050430f92fe12ec4ca4105820a25fa184c369121d055e0ab82fd095a185c83242fd82ae12ba15ec099095909e6475859711ed09b64be84bf12dd06d618788ec808f011c15e89f282f3456c11c406b8b660fba031c435098612a4257806b09d2426a023c4bb11e1002600480470c8606d421a86270c6216a4864826d036e018c31383730a6e1d12031c0091b7e185431380470c8618c40da826d086a06dc0bc806284db190c0bc84350c4e2cdc30a851f00c711c40314179886a189c28c8a811f1605e20dac3a307b2011c18482f705e20e342be800913c209b432186270c620bf41a5853700aa249c525833d0c322ea41908513086206d48588a771e72166413c8a16867b011c32180090a6e189c7c5828306790bf615085d5033616a429c86130c2a147428f8395046a11a426f82fc87b3011c1c680090c6216a43428b370a3e1854309890f075211a426f835d05f90c26023838d0c86002431383d9061214dc7c5833d050606c41514309808e1a1400485a9061214e21ecc047071a1a140048b370c2a147c33b40638c860f640318fb510a10efe12c82a284db09b41d1c0470727066c150811c84db) (ReplayFast.packedGroup 6 0x4846e3400b880200bc0058d17076243c42178e2902720682005c00b1c4a035405886a90d5e1cf43768039005e07bc71180931c56178c1eb82331c3a1fdc0c8803483df100401c802f06720eac192842f1c5213c43f540b181aa005c6d280311c4a00e41ce80728017389400b8da5007237a407981670016345c01880d501621bac37486ad0dc201cc0a781ef208902c6712800b1a2e035400b8da5006237a40b38401007200bc0ca84f1085e0e5c0588072801737a4200802f076243c42178e2900163b4c6b5423f802e36941e883e5212635aa119c039049e096c70e81911c4107be2468e6283230364500413989e204e42868dfa8273005c6d2803902da03440ca86eb1e522f346e3400b802e369401b808707f60184278803901e605cc2868dfb01a22e4c61b8bff0dd2085c11d86e1029e1af424682ad00163982097d0fb1b8d03ee2489076806b06047104017806a11dc00b409797da033c6404035827200bc01a83e50d2d00d601a858b1a2d00d66b5809701f637a401a839700722fb4058c6a91e3e04ba04bc0690162025c43684fc812f025c7118035016221b41cb8d6b1c1e14cc004878a8273389c04b8e23006a0e5c01c858b074a345c71283f5024604e40c841a181b635aa0becd17007201dc5f6813882cb456c6b541538822032a09ccd6b1e8a22bc27e4035806a02c46e64127805e0f441e98e4918de1fdc7134035812e388c058803909161dac09e8dfb1a2e371c06a8035024e01cc3548f1f0ef9049e058848b027a345c0938097853e02c404b412f96fe371a058c039005e02c422e812f08da08dc2178fbb1c522f142c5904508e217542fe412f816200bc200846d085d03be10c86e481630f44223802f18a6315c22e847101de115c0d08567034605f43c780b1224503be711858b1a2e03bc6fd4123866a0fd46cc8bec81df0e7c06a8035007201cc35486ab1e3e1cec1ac80110246371a01cc1531ad607bc68b80cf00b6021c0778dfb025600bc28681a1065605940be8e2100720e5c1d283ab1c4a20f4711833107063cdc79d8247047e38ac2f18e1c807307bc68b80ef1bf600bc095850d0342371c0978da502fa068c2b381531ad6314c62b8e4907a216ac05881390636417c70e823300723fbc707423381de37ec017812b0a1a068462981a318ae07bc68b8dc7025e369409c8e490b560c6c70e811908ba388c35c86ad1dd507be0958e6c82a703bc6fd812b005e335c26b8d1700b6456c71180ef1bf604ac62b816502f605fc0be8de91c5238846e38089025e369411980dd1c3a0f441f280d7047e389c19983f70d7e1b1a07fc6db026903be095802f01de345c6e3812d17463692077c18900d22742017c0ed01c2039c70e8d6b1a2e107c017820102a500be20f802f1c56039c68b80eb1bf603846b580ed1c3a03346298c5701de0e5c1eb81ef1b4a0f8c07f8127873e388a07fc45d07420cdc029854f024e118c07f43e39a2e0e7471240ef81d637ec1eb80ef07c6389c1fc849e87c703340768e1d01c235ac0758dfb01ce345c0178e2b083e0f5c0f78da501de0e9435586b718a6315c19f8fb708c6399c07e880107c50fe60758dfb07ae03340738d17083e1abc37686a900b6004c0c980ed1c3a107c0738d1701c235ac130825f03e107be35786ed0d561adc354805b18a231543668bdb212644fc0ca81931c1e085c25e825f17122e640098e2681df38943548f1f083e00bc71581ef07ea20f47138dc716fe3d4c6f480ef0a1507be354873d0706313c87b832f1c46389c1f0840c805f039c68b80e11ad600bc07580cd03de12ec82283f913a201ca1fcc4bb1c4a0ff42098e2901da387412080e71a2e016c0708d6b010e03ac6fd80cd0d520fe438b81671bd112ee209849f88ca38a2209c0ed1c3a09040738d1700b603846b5802f010e03ac6fd80cd07fe05b47ad87170d6e1b9c20f84df082636945ed82630325104e0758dfb02da03846b5808701ce345c1ff80cd01da387412081ef1c46016c65b86ad0826411420f849f18a6315c0288dc708c633040db80ef00560cfc7138ee1042e3b3220fc0e701d62742209cd1713a22fb21fcc6a901da387412080e71a2e016c0708d6b010e03ac6fd80cd097602e405d83fd07f2389471390710f361294209841f015a2fc47db40ff81fe200225dc3d70e2d127e0438d1700b63d6c35b8e1d07c7218c70741ef81d637ec0f783d782d2371a0f7c1ef1c4a0ff40768e1d0482039c68b80e11ad600bc04380eb019a0f5c4e884de87af039c68b80ed040238720f7c0ed1c3a09040738d1701c235ac017808701d637ec0668c5318ae0cdc23284631c52371c4e883ff02da137c66081ef01de06dc411430f839238fa169c2a10195011e51686471e6212cc0238e8107ad019e2d786250c8e412c28c836116ad011e033830f008e3cc420e856b0bb9019e16980670d1e0f5e004916885a70b4c01187e085a7011c1f186690ade0b4c8b484bb0ae211e44ae42d3842e0c0c1eb82d287c7085c18182d30502198c516851917510f5e1408663145a2ea428c86690ade260c23c85710bb90f5627a895886cf04bc37240818c1a34842d8853906ce0fac1ea8081228602ec37843d587c209c61388c62878b17bc3924145828a068a1a2c6210db90a3e631866a81a70a3c3c387130a6a1d7406943278c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x33e2cd83448177014c48740b18afe410415740a985d620ba053c04f17590036265800c802f1374419811f002e105c2608b8281430aac2ae40998a7a245a04bc689214501262648ab6807f10dc19d40338842189c2d48049006600fc739802308360b0a024c475001200fc21080970b52108401f8a87001211dc024809908d604640a88cd4813316a4210803f150e002423b850d013211ac08c81511b2d026601f842108ee00242d48a87111a04cc098846b0232361204bc9ab131e0ed44ba4095a09a14ea024c427084216a43138095044a14ec487860d0c2a01242408320812b109c3158741121d024e64a83a1068614fa042c3fd0a9a3dba03dc59f0d3900fe43d803e80f30ba4850403f8a3616a429d86910a5216a432286271d1a141a01ec03f007a0a0403c841500f6091203cc0bb017208d201fc4c5007e19741e18157041608d2039c875187100fe01e8073078616ac04c8d0f041200fa039c5ab098a191c039866b05824072039c609098a12a417e8415084a1dd44038136807b00f4101803f89d208d201ec2070ab100e6150868505fe3aa201ad0e31a7100c62c48084805f02040cc401789ba062c12d8870802b008c37b400b8072345c0058e23073e005471480171b4a00e468b8031025e39f4357817c802b119401a400b8072345c01a80151bf6002c71380171b4a00bc2018dc722b235ac0678465174a38a41e883f702ee04bc0a686d11bd21b8407d4039802a06946fd4035807e00d46e3800b1c4e389403990f700721b443a58bfb091a00f471484911bd200546fd817b072e057400c8fc8807b00546fd802f02fe201c01e4061882219e480d403d9c4a002c713833507ea371c01a8073071600e4368874b0772145c5fd86d7012a43dc1cb803f002e36940788061011600bc6288c551c5616e42a5857b0b6e1a9c707803d0d3206bc03c84931bd101e6030800b1c4e022c00b8da501e20cd401e8699035600546fd817f07ea1d2c1dc857917f6123403c8e2102ea21bc18182df055a057a03cc2c7205500e66e380171b4a00e40924073802e369401c87431cfa049201fcdc71c4a002c71380171b4a00e468b803107c601cc87b4035802e36946e3800b1c4e38941fa803907a200d471183d31ad6036c68b9045007e313c039c7430e8e39f43598473179900d671280151bf6456c6b5803516d2345a01ac00b1c4e00e41ce8122802b00d40b6800b1c4e005c6d2803900f2388c01f801501260e5c1d883a51a2e389406a80730d5a2162049c0791c4600d40058e27002e36940498d6b07a605a48494093802a002c713803507ee05b4045812f1b8e39f402e86d501aa154200acdc70016389c03c8e23002e369401a81210126345c00a8d6b0086005c6d280f10016389c1fb8039072e0e9c0a78e24812739f435780a900f2388c01c8f9e80f300d40b68189002e369401c8079072e371c07881210da23ca473e86cb0dd61abc04980a90f86064c2788ec91a2e052401881e7021e09842238e1d0916179c31b4093806a371c00b8da501e201e41cb800b1c4e0fdc0b6808b00723f3c66080d51c3a450c68b4079802e369401c8dc700f22dd468b409186321aa203cc00b1c4e02c40b240778f6e05ac3814035806a38a42328e2500ee0e6471140779c52101403b84ff005e10bc01a800b1c4e119471283eb1ad602c41ce8d16806b38a42328e250016389c00b80351b4901de2328e250016389c00b8da5072e00d687b80911b8d002e0058079093d002e03b8dfb006a002a03cc0771bf605b403c8d6b002e369420080d1007200bc1d2812f1b8e1b4430286b709e208fc217407987ca01e2048ce7f024101e603b8dfb0272388c00b8da5007200bc00583a50a1e3edc11b8021120611dc115906280ef005c6d281391c4600fc01c802f00f235ac20083e5174a27a471283970762018468b8091018a08ec04b8e2b1a16152404983fd102e361c0538076812f0f9420082511dce0f2203bcd1700723cdc3a38f3b0d66035c03b8e1d014213f2048c40100f235ac1f289e9072e2e9471281391c46005c6d28039005e04a43eb8e29107a37a46e380f3029d01e60d28d17019e005c6d281391c4600fc01c802f0a1a024482280970f460f44093821708f601e406f4091802e369409c8e23007e2e9423283d11c5205a4048414f869a1b643a38c4e8273053c09c8d6a82d31ae4794812f802e369401c812e829f00bc1f3413987560ce400b8da50072053c09c84651c52371c0bb8bcd0da239f435b86af17da345c0248b690e8237ec238886b2125053e20083e1001627a46fd413982720e5c2048fb7005e314c62b83e11dee17cc29087f3085e2cec2358374829b021c00b8da5007200bc07881771f9e2f3411d86d110061adc8498dfa827304e41cb83e11f6e0ce420490050a42143c3ea8f6706ea19947d74139872e00bc73183e1094a333c7dd40df802e36946f48d170062016c0798089007200bc7118b871c4a41141988bed0d521cf436f869501be06ac09c8e2b029e05342f0848d055a33ac294820c827300bc0b981711c52388420587768163371c00ac169002e3694078805d01a200dc0458039005e314462a81210c0a1b447948e7d09e21adc36586eb2126043c08683d107a6111c7118049075a0ddc7dd832f1c52099400a4035847e1ae479480171b4a) (ReplayFast.packedGroup 6 0x12c013804f08be194c540808d0e921712027c0270096014c00184350c52013c0f4805d011b0784870405d8c921712027c04b004e018c00e8435221a013c04683eb0589013e1bc804f174d009e2d6806308de0074693846b0006009c6dc80210346002434f884f019a044c1558e030a6637ca013c4590046012c029806308de10d4314805d047241fc02780bb0c9e009c39f40bb9f4619aa03fc29718c50176025862900ba008c63a405d8c1a3e047c2404b80c6010623784ec803b16b400e402b995e06ec143852a803b018c23780530006008c21a86290056006c00e804b1d123ae41a3852b00820a1c87282a30eb60aaa020c02b0036000c011804b1d1208e4101801f0962099a015c04100ba01fc21a80530c52306c0018063037614ac0f0802b21c2009a03fc0530546010460d90e5004618a422d83150cd5017602980411836008c314852308b619ac02e90e500a602ea02ec04100a6306c29190128083008c03f845d08d6000c394896b0dfe010402e80dd065e3d9442b86e30f9603e43688699035a3e043d240dd8c8e190c21a80dd01ca318c202818481cb1b0c323843508d2212c7428c631e860a5c6db88de81bb1bfc36186470a8603742348e8518c60a5c76187a51b6e1b8c0d688df047a2e8206ec6470c1a1194631829715ba157a05dd013062a0a8a031c053086a018c4fb8c1b08e202ec28f846f00060aac8098749029902ee0298063086a27dc314825680fb045402880ba80c7183468f846d08e242cc03e846b08e211b43068d1f08de014c00180e518c60a5c04086431daa2d7c03186ff03c61e946db808b1d86037446f86e3078a3d1c11e80f91e4a3d0c1f9901a81cb020432385b10006204203ec46b08e211b43068d1f0102191c237805300063b5403e81bf120501f6361864918c6018c85788292055018e3618c63052e1e945af807d11be08f437f808b0c8e1bbc07882ab06260f147a38f251e860fdc7c48b6480a711b40728063050a0a0c140800300a5039623582810c22000c21a862918de1f1a029c05308e204546dc406380c60a0c14280e500560d7c14080030a0a027a089cab9168e2c344338d9481cb008c03182830502000c5d681d9014f0a14308879680c70a0c1408003004601540534053804610d42d9809b011a0144744400388e204f41428003022a11bc00180510012014c025811308d601145d382ab034603346f98e031ac21efc67d4003827a0a1414182810c2a169c322862901ca04a4261806300422c840018850825304a42d3813d0c2a10d4072808d0a1e1644207801d08da0c8c1ca4129827a039430a8435011a007423585a7025211b40aa85cb078d055630a8591080e39242e48bbb20d104a609e828101ca0a1414186150b4e008c261806306de008430e8b2100061dc411c40e5827a0a0c14280230b4e04a40aa86150f9e16442d385e302f101fe83f80e500fd055609e8283050a169c094802b08da10e43d0846b086a117c238865b08de00244b28ed502aa2e9c13982fa82ab068c15580cd09da0e442a3412988da04f430a8283050a00ac094815502c611941a4874f050607620b1c13d05060a14322879703b105560aa8471027a0a0c142802b0252070c23582810c2a09ec2d38645004610d431484690ef611bc19b833f06820e3c2c8865b044217240b180091782269c4b2830111fe158c19483a3157219d4351416385020a4c7bd83010659055609e8283050a00ac094846b1c9104f6237846d0c8a306c2f6851b09d902161c68916804f11b42378019004e11c476a846b0346323c31480a10556021400480cd1c06151c6f9853312bd009e14280270032009431480710ede20d4238846f055602840aa829d058e27f2075c1511b2103560388027003200943138537106902861428025014244ca066c671111901c603889dc810b1104142829f0d860a1a038c4f3050a009c220801908f6278c09e86270d8627dc416406d8c4e0d8416d401582ca2482002c35d0726001434285a90e66055c07680e1002a01b42f48831166d01b632180551d9a3c643cb8376802b190c313801503a214dc3fe82810e0900161c9835d0316001201ac6850bd100160ab80eb01c203b407380cd22f616a415086850c4e404c0c885790b9a1ecc0f6831701aa17240b182930382002c10b806d11d2151c8238569048209a438386ad1eb2077c0f28005006a20fc038406d832602146928deb1bfe38dc6e78e3902ce1534098806c810b21040fa823d19e205bc6998d39011202120c9c841108e411c2b48087048207d40b780851a6506464228829212e1c120c5d17b0baa1a141c983a9072a14746df417f979e2f44335415382fe054a0c4c1b109f505f63d782ca82f70dd41bd804f0df1017e02f911e81a712fc0e6859b06ae034a0bac10b14e505ce3b98f7881c72134071417182e207cc0fe8df882e337c40fb8dee82d7193433b871522c505a6085834482cb2ddc49b400782da0ffc00341578baa066c169414f9b822baa0a6d02b054504e6311864d0e4230a209bc8ed0216238a097c4bf0f6904a62d983c0824f03f443641258a4a156a091c4b7217d047e32485190c4e16c48588095050210fa07dc65b20a220ea079c1bd12f5037e5dd85c70a42191431285090d16155c20e8637052a2e7a06ac6270d0a190c28d85c90511)) (q (ReplayFast.packedGroup 6 0x184c2348103192900be34284a10bd100b64ba859713550076898801b013e007a00bc02d002e438415290b100a609cc34982d1006616c43138299003a074c322851b05362f0401784cd219210ec3f8405380ee094c02982ef0239014e01686930c4e0b44323807704a6014c36080170526207405c40778d260b44323862700a600cc05d8c6f01761a4c16886470c4e014c79080331c9201da05dc69305a2191c31380531e4210ac3a790e104aa020c0a9916a817340ac78285d681670c4427c40af8966011c3468222814714845dd85c70c8a18947de85090aae0a541d28b9e8123188c17c408f90be180447e408d801215ac4d3408b961617a2044c0b91dfa3f6a03bc7db21c10036006807680ff003438b407b801a1ef2035c921184a24da02fc357039a166c06985ff0c0214d4380812e80831d9c1a985f68027004c33d804080bb123c41940418ac6262a009c009002500de2c080968027256c23c898e8023042c146400782660044020800702da07c401b86c50606085c514823b04be01fc02f401180ba079c35586b7227e05b406886af0dda065484984bd03e200dc36280110d961aa4391805b016613541fb84d10846136c0888cdd00f60b8c035401180ba05b406881e70d5e1bb40ca86ab0d6e424c25e913f0d621e2436580370022043408880f70c6215d4009878d0aed004e3168576802305b406881e70d5e1bb40ca804100ba001c35586b7212612f489f86cb0e761aa40f880370d8a0c0c02d86230f4e1d4403d807f0026188c3dc8e57038e0042009c4bd042e416c009823b00bf2c2c6eb401180be0044084835a80bf003402f810e80f7003431187a70ea201ec75180d1006e086412f80890516004c084827f07b6017e1a786948083003402e816d01a2079c35786ed032a1aac35b9093097a44fc36586a903e200dc362805b00be086412f80130112010442a84230e2a1d441ed834f01160434225827f0515022e08488e908f621da044c10f022203d4311904300f5017e01b816d0d8a079c35586cb0d6e424c89f80d10d5e1bb40ca84bd00ba01ac2f1805e80ff02440f3405f80be00340b680d103ce1abc37681950d521b7c01b86c50d7a084416b84d109bd017e00681e70d561adc84983d102da0344354805b00fe090c02f831f00260fec6ea8dd3010f0cfc206407f82da079c3548f1f03e2085c01b86c5015e021c1fd812100fe374a043c16d01a2079c35786ed032a13c435586b721261aa439c8f1f03e2085c01b86c5015e43ec03f8dd31b760b54182821707a20edc10f85790b1a161c1608be51baa0f4c19a8dd1077612342f0828f08b2133203fcdbb060a20c410f82c917ca1e7202ec00702da03440f386a9035200dc362830303e2085c31d863f010e3a0c02e85e3011201fc1db858d18ee0fdc26c4089863e2f9a02ec21700ba31fa043c63f09b6001c0f3816d01a21aa478f81f1042e00dc362805b010e086412f801302422f7c04481b318323f0c649408983662e246468fc31825021e0b680d103ce07c401b86c5060e1cc437d80070d561adc89f86a903523c7c18180870c7e18ec10e8be901661362043d0fb00fe2f9c10b8d4080ff31342f18c68800f00340b680d103ce1abc37681950d561adc84984bd227e1b2c35481a9006e1b14356805b07fe001c514824700d618ec31f84d880d70c1c39b838500820442031c6b50d92023c849913f0c9a1c5403180f701ea2bac1de811080c7043c0a7810c80a71314367404f880a060a026c34b0245012e15581190346033407540418c4230ca006c0090019005e3138a3b05ca16a416686491e421eb4281400d801a207c04387ef008220243fa804b0fda072410d86fd1d460a4408580168097012c3ff800d0fde098c3f6404188de207a006c81f08de1fd440f800d10162024027801788fa1f62006c7f5001a018c40f88210ff6005c34182cf101e0134029914500d60104051404d80961ffc0318821002e203c40f868310121134045400d8fea013400688090216022a006c06300fe20843fa804d020e32cc38d8ea30e32005c407881f0d06121c3ec85d9008200344098f130fd9018e02587ff0112081c031408981121fec04687190e620b6475b808b8fb211f440f4089903e11d4407406380c6022404587fb103602342d6871d0f263ea42c28813102e434c0e18d2d0fe9023602580890ff60acc3ff406380c6206c167808d103e014c3f284c1101d023604685971009023621e881f011602342c18511159d0236020808b010e1e543a983dd100901fe02587fe80c70b3c40f8053098a3a0202ec2491615014e4308856809f042c3b2404d9f3232ca025c68f103d010625e880480570b9c2b390a0804f18a4245401f836608e200ec22120561a1c10a401988da000e031804108e2007423780530006008c21a8629004e306c0db801f005600642358b210cb20134332804b0e92058413987851e42159c843404b85564392015c4350c52009c0318c170039007e21a800300c6009c02986291836012c33281e1005607ac3f190e1098e11c423782ab0986014c00f80ad05ba0a72025c0270c52007421a81b700c619640ec4027803a11c42c486c300fe009c02986470c1a157c2358f89003d009e3238471003a000c7428c630b121b0c14b822903c50076238846d00a6000c21a8629003a) (ReplayFast.packedGroup 6 0xcdc1f083a117762efc00d803b0cc6019c2f586610952182c31a8212800f0e7c0184001817a00c401480b9015a0e7c02a803b0c4e18943148c71185600041e88421091604ac09f8bef17a604843688e7d0d6e1abc84983870a022edc61f818918b5000602a8c2b007631c406b8b6100621894314861b0c1200340238469091608dc095813f17de03845e98bb7000204840038f1f00c50036060800d07fe0fdc64f80871931003602a8c2b01822fbc098841b085a00ec638803100b6198431386250c1201fc64f8201001a322c12d80cb030212ac6068b871932124426d8bd3027e22342b688ce80ff2fbc09884f102da00ec63880d700b61894120807f0dce027c1819074818301a401840ad817a02e40148bf7007631ec01886270c520e741cf82011946326c02a8527066e0dd46168bbd19ce0f4409880ac817b0e943e940b98fa60e940188029073e1f4c1d280290076198431386630cae18a432f8beb18da320c293833706ea339c5d885bb07a230e40bf81fb04320d9a056c0ef188d00a65cb86270c4a18a43e983a5005210841ba8b8b0012069a014c3a516d61894314848b170a04ac1d2817700762e0402a813f16e62d9c06c8bcd0dae1c24774803b1702195c32f85e90152150c2e385d30aaa2df4014823d22be09a45bc82171e8102a6313862509d9027e0b6819680ab1894314850d1ce900a601d81f903ee2e0200fc0550076189c33186290cbe075c0148ef506fa0fac00f409799060fac5d8406980d2025604a8bd7171d02561cc839d171501ce1ab8442807701cc04a82a5063a189c3128009111a00ec0eb8875183a2f74098812d16f22ff45e44073801200ec313862503ae01ca04ac60b012a0934060409580762c2a020c875179100c60188475012900c6018846f012900c6018897b012a248405480ad12be011c08d847d10fa028c085844915cd00c605480ad12be056c04a811b0062299456c80a308fa2bd443e85950f8900c605480ad0062011c04a8041159a134c347895f128e203404a811b014611f456a887d0b2a37f2020c0a9015a257c0188047012a046c020809f1562028c23e8adf10fa165405e4041808202547de847d054e21f40858819104d010605480ad12be00c4406804714b6025c08d80b909a602543bc8040817302542ca859b124e037c52b4097812a1a3c52740418ee62ccc23e887c8063025406882a7055200c401f895f03ae072c05c40318152025406882a910fa23a41538647008e025c312811b007e1a2c051895f004619ac018814502320f5440c84c519920dd43aa81ff1b26214c02040a9812a0344154887d11d20a9c02380a915ca29845698ab30216063c00886db0e62295409a40d19f7a025205ec18f0c3e205205dc61f0b3a2c6a05cc87d034604641ea88191b1502b601f80948153025401f895f0aca23a204bc9190cce19943288095012e02a43328651012a199c7408956815302b405481cb0a5a075c311859302361a74751828b0bfe09ec33b80bb0bca02e205dc3570152027c474809508de28941318946817316841e88095017238641e98b711ac902e63288625093902b61e8809508de089a054c667012a194433287e4813f1a3c04a40978be2257a04ac00912c90236045852d08f2056c2b888f6811700244d54089826e21ca00ac6550029019e673817a806f025c01b87de80c3407c873909b09d619fa01fc0a9011a1a2c2d480050d1e11f423c80c306ca00fc03080c50116027c1f84061807e02a43478479018602342d482b5000a189c05c803d00ce2ea428f8060807f1a3c3458479011a16a415a80050066022404a80b92092191c01f89f7015902e605480331cd502b605480c30d1600cc2d4842f0d363d5a054c68f015202342d48fbd056a02b4151824d161502b6313824b090a0a5c41c8c630ff902a623c85a9011a11f415a868b1cda00142f48095013e101c1f4901b077e177a04fc08d0b520ad4313904b167614645e183e106e20754138879d0249025604685a9012a412c59d846f17a9025604680050b521a2c2f48407006631bc1f485de811b023428d85190a3a184c23c8c95013d023623785b10a76446404a90b101aa0bb42d89119012a42c431384790676302c046809f80ee11a2046c5130186436a016c009005a014c00c8929127e014c3208033008e005c0468005135d02364a9807d85b204e203bc05300ee42c4745814c80c31a2c02c82a31dbe01842f440778046001403b85b10c2a14ec029803308f60a140548bb280ef01dc00b80330032012e004804a80ef16c430a809522321844019868b0be211e431b877f06c20a5488680fb04ea3eea029c28100a60b3c83280770066005c00286490b62047c809840509c613bc3b886f5007a10f441d8a87095e357c0ac82ab030e01f41b28f45108621ca03bc053011a01dc08f9012811b005c437407780ee051c7f4407788fa014c002807708ca11ec238908f013e04fc14082a300c202b41c08009011a2192056c627216216c414086490ffa14741798053000a00cc434819f015a0b7204fc2cf09fa3d140a481d3024e340c42e407780a61194847800508fa014c26780bd05aa23e43e488fa80a7192485880170b62189c14087fd0a3a146402988691ae201dc23d8c9480ef028423c8c9480a742c431385b1050219243fe85190a3a))) (q (q (ReplayFast.packedGroup 6 0x42c048818d126d027e43c8873113618e445640919afe113413e8a9080f32a9c8ba88d48083011c31f80790fce01044dc8873140e276c2ce80908083011c31f80b1013e287c54980411151027e13e809f145e35fc44f409f8b3a159404f88da816315945a54079808e01e40e680b1126e25ec13e80370e6a2262058c5950c7e027c73b8878813f18fc048894702ea2d3203cc595008e18fc439807904fa00dc6bf89b480f324dc04889c880871a142be80730d1e18dc1548277008e0004006863f006a24842ed8877013e01e4021409f9382286c1868a5280f3158c7a7402f80be01cc02e80470afa013c01a813b027e035c09c80eb005d017e13a815680bb11bc01a805c805f1594070400189ce00042d585a10cca0dac77b8e7a80030014027802f054200d4342864303363d2411a811d09da18dc0008293016d017603c813a809f00d43428643212e0a8400282f7050215f453581dd0962013c2518068809f057472781011d3e013a01bc1cf16ee1c4438587931e9a09f405840358cfa0bc434285cf013e45c401a85ad0bd100d633e805d006a094c08e4035806a00c47de8036806b027c01a80bf0cf604e404582ab08e2017a04fc67d0ebe20ca01ac67d006a093402e8234806b16ac2e7803480e711d4019813f084e00c4564807280430f441d983b5001a08140104079827e1594090405f827e047c1ec80dc802f081c0298017006e00c200bc41d002d0076087810901f2017c0814017840e014c099801d04ba022c00b82d5000618f469381231c9603da01bc141027d0076103808b058e005c00e8053027e00dc00681230712216c2da83b31076407201bc207003a014c09f8017011612340939177023d007600b801d0062081c01e800d024a022c31e8053003204fc69385950d3a1d6409f8e7901b9007620e82070116014c09f85150b2a349c1638253002e048c04584e119a616d441d842b05ba0af400683b5023d005e17a8798800716b41688003006e00c400b813f04e61a4c8708421083610b412a80cb033a01e400e85c700e7158c09d40038f62000c01b848a8007000c01bc073174e0b4401b808b013e0fb406d87a904e6404c3ee812080e7109c00c807281d70fbc2b280f080e7005c01b808b0f52070c20e813b027e159403940838b36047a039c11101d6037c2cd8072806f1074870857901060b4413985ad083210ac00e80370de9020e34985ad085643842e98419019609cc20e857905a200743d7807901061d8c301817c828315c4090406b806604fa004c00900d504fe00489a0815f0024057413d80122232066c009019904ee00489a68273002443a413780121fa209ac0090cd904ce004869e80eb002403a4131801213da097c009044502d600480b4825b00240a8412b80122d72094c0090d41049e004890c824b002451c41238012366a090c00911f1047e0048974823700244cc411780122442089c00914e904460048a08821f002450a410d801228c2084c009162d040e0048b2e81f7002451040f980122a3a07bc00912a503d6004893e81e300244ea40ef801226ba075c00913dd039e00489ba81cb002449440e18012271206fc00913f50376004898280e712f403940d98ac600c206bc009000a01d201cc5b5007103563248281009d00be2e4802e817b009405e40d3899e0346415800c818312a400640bd850a409204dc351006100862a0802080d701ac0a0892080c3006c1b8809b106d000600080608173000408b40b780021272056c0010ff902a600080b6813f000414d409780020cf204ac00104d5021e000856080ff00041e7400f8002003a034c0012251019e0008f8a80c7000482f405b8002141a02ac001036d013e00086188083187c222403b8002184c30b4027898a003200fc1c904c6188c72b400d801200344c7401386aa00c2006c475123e007c01d801f007e262447781cd130e009c0208883031e00344c8863b00262f8442989350b2a16744c68207120d004e0208883003e23bc01f89890026120c024c5710061010e23c8030801b003400f404188fa007a01dc46f008d009e01389488053000402440278d1e007e004898e8027042c4bc400d802600fc4c44001809e00341d88000801b0004006814700120034000803b0c4e198c31286290cbe162483f823902a20104000862902760462006c001076200c400086610c4e198c32b86290cbe003464383991906162c5b483af02fe308c5f583d121e6025a006c00d0c4a009c00086610cc6195c32f840f0b16050c073817f18462fac217812107a21b4435b909300862ec2006c6270c4a18a4213842100620dd464180090ba10006014800d000200ec32b865f0bd21014215801e8053182c01482a2809f00ec32b865f0bd100a601d865f0cae17a4006842b000210143058259003e06e4809804f0b8e0b8200fc25b0e99003600f8031012a02a43138629001a01540148b0700762e040fe8b7880ab189c31483eb06e900a6314862706ea0f440068b0716c600ec5c086630cbe2de411c8633047a09045be8b9b0b8e0eda006c00d003f1194000400d801a00c4313862906ea01a2006c03100d20f44000803b0c4e1894314800d18e613fc1f5848b177204ac00f86e5042e08640ed8c40803f00ec63981fb003e3102006c39d0061000605e86290c4e0004304837508d2) (ReplayFast.packedGroup 6 0x1654045801d001a1c3c63e87cc801b052c267800d09a6046a00ec62f0036039413e8421002a04fc2ca808b05621c843e8811b089e034c387401b802a04fc2ce801b001e03ea00dc001002e03d2002c005002b00cc00e8003002a11ec0254015803a42c4011801b009e020400a808b178201b45fc4015803a0bac01180e50002006c02780030af201dc01087cd0e1a00540e18b3b09ca44ec809877f1ae22fd406482a28043007400d80f5003a000c000801b21620bac011804f010203bc07b82d90efe00ec4fb8ed7027500760078021003a0092010c037001e045c2cc808b00660374010811a805703d41878120803b146c00e40218a36192c2c984d30866385c6f183b30696400429f401d80c2024200bc01b040e04ac00b80190016046c09f808b0b2a039406e87c5027a11ec0248120803301cc04b4017803203bc06e801d007a006c09f82070116165400b814b0c920b3c03f861f02561eec3b084970235007600b814b003604fc103808b023e16540214017802e421200dc20700a5003e140800f018e0c2a007c0e50036007401e800b000204d4010802f05221c4c3ae80dd001e0094055804d0171003e072801b003a00f40008135004200ac0728f19003600bc148870d0e621c4c3ae801d0b520a0401e86490016035429c84310696003c22882a301be04345c68946805f039408b81c9024100ae28d80258116166408b40218c46002c3e0885f10a61d7430081c301821d14228401d807a0072002c005027d007609c813f00160074429859d00ea039c2b280490ce604ea00ec0010c7618fc095801d026e02345dd401b801604b4090801b027e11ec024401b8502039408b80f702420004077801b05aa0a8c1db80e50b520a0408b80f702420004077801b05aa0a8c324851b090a02b200dc63b0c4600f44668b1b148202ec2fa85990b3e01ac397813f0116047c08d8e510852034404684cf1049002e017803f08e2002c0178019003600c4010836906da0d8c86780a5004a017c0598270804b1a4c01785a906c610d4053837f13ee009405e845900b202541514021805e16a421a8019005e006c022846b0062002c29f851f0a3204ec028865b00f200ac020802080a300bc21a80190036011402880310016018c04340518ca21e7a022cf1903aa045402a865308bd00c60178019086a19143d0805503a9006e0178031005e0dcc481813b003211ac00d800b0d2600ac21a865900f201045e08021899601e400081290d02022c08f811b00420f2a018c373121d002e017805d08d611c4005804500a200c4017805d001601441844031819a068c1b985a912060aac7018cfb012600c4702400b88e239b4017805d08e211ac85b846d003203340d1837316e231bc02b89030556402c585800b1bfe33ec0fa812080bb00bc02e90b708d611c400c803d019a000408b811f023603bc2cf84671da101760178019086a3a6407e807100ba146478c832680bb3a6423880a0805f11bc01740418ca6196c020802b0936027c05884690202019c15180c50aa601a2015c783018e0174015820e80830b9417780b0805f01042658019016a04fc0728117023e073c03c863f096600bc05f404188de0102065c2bf0e1501060658019086a010408b40cb88da039400c82811a4e045c000803d027e10d42ce81cf09da1e042f680ca808300f4072800102620102017c46d005d032e095869c80d7167403540c1822604340e480de817f187c0b54091811a009c2d280910182009467040b98a36018406a400d804e02340064031873600c2037c06f006102de2b58030816712341e640b1891a057a04fc48d02c10036256800c812312bc006408d8786003203cc4c3001901ce260800c80c310f4006405f8c8e003202ec0c704dd013e0e980608077183c01d404389721262016c02d02650106743813e807b0104235803c808304bc210803d80820494091804706da1db404584371f42041c01b864b007a2aa407a820502760ecc6fa87911d463dac0724041827e011c090846d009100de00080ee806b11f4736402f86a600c200acb7701e900162ce811680031a140278001001a15f4002803f0c6e0aa400a8927006a023401740358d0a01cc01a804f000200342be8005007e1a3c31b82a9002a00642378927008200be03c8b24802b1a14002863705521a3c01f802f054200d40398015006e402c0a283a3016623ca01bc685000a18dc154868f00e6068c00a80370d0a001431b82a90d1e00fc01782a1006a01cc32183a311e605c403483df052a184c07480b90462418c24184550073212401840378d0a001431b82a90d1e00fc017807301c600dc1d1817111e500de15080350c8601a434280050c6e0a5c2308d3c802b14542ca861f009e00143428637005e15f400082a100e600542d685e90b6a0c447458f0509c21f7425340158a2a165430f804f0d0a001431b82a90d1e00fc000800d0c7e00d4039805d002a00dc4908877096a0ae402184e10072294200ac63f002a12d44db8565146d005630f864d0e2a005402f82b913621594511405f90e6159444e405d809e00d41ae8001001a01cc49b84b50086272c2b28a9c808700048bb800c800b066c002813f006a04ec150811d01b100be002857d00020034027803500e61a1402e805f005e1a3c31b82a9008601044be8079013e)) (q (ReplayFast.packedGroup 5 0x540248279036a05a2002c00b00060dd400a897d04da00f4831811912de221c04d801b001e0d146c9827d0b3e00fc49c80191215000e01e800b000a00744c98047000600544be9063110e00fc0048007004100160058001001a25fc009801d007a002c023800112fe005415d80050689003600e800b001a007e02488ec801b011402488f70016004c02380150c7a165405f801f056e073c02f8027006600f401181c4800700440168049005d0006000802b002e00b2000c03d001600040238037002e005401a802b12fa00fc01280088003002c00b8001002a003401590631346000c00c893905b2032c7b540198062002c2d6897d0c920b3c00c8207005202bc3d58606806f005c0158886806b00ac00b88f2801b00ac00b890b001600f4006402b8022036200ac01511c50086229875702e5005601b8014803f023c2fc85fb2059006e04d8b90800716dc01088f70a86404c008803b0b6a150c00f80310b4217a40768003004200f42de85bf1c6219bc2a280650082006c2a1801f0ae600c42d085e90c8a005c025842100b61c9c1ba8089023208b46c0803900f62c8a00dc01b1b06168a010c011016d007e2d084031f6e0e541a18590801f00ac00e804c801b00740068119008e008400b801f042e010c04e800e803f085c0eb809d1b15003e010821703ae2f2c6c5803f0b3a214a006c00d011201440228f7f0c7a166401a8877001e011c00f40378022012201ac051008a3dfc2cc863d011200d4027800f806e003a028c2bb0112005c2b29062809f011c18680f2805700c401540358c42188c48e400d801a0262001c035000501360068144809711fc00140458146000a021c00d010901060068fdc807f00341d1403d88fa000a01dc0c3000500de244800280673a0400140318d16000a017c00d11cd00b6006894c805718dc00140058a620012012c00308f201ba010c00d0345007623a80028037008c0544017807e000a00ac003007e248a008c4790005003e0018049007e418a006c68f00050026085801101fd00162978cf88007002c07281210012000c00281c9022d001600680090006003c023800507de03d2006c121006604fc2138048801303dc00480e5022e0004077800f0055002600080170262039401e800501ea01f40774005801200142cf8116800b001408f4009800a00b4000801701ea000c07b8005001a2fe4004400d8002070c07786a501c90026041813e800b0004077801b01ca09f421082ad002a04fc2ca808b0c960014006813b17760ecc0468009055e134c38f87210ed21f447558494800b006c002800305b203da006c62f01ca108400d8015027e) (ReplayFast.packedGroup 1 0x88017007a002c0028003002a0004003897f020a08bc4b882bb019d001e00280030016007c0228007009221ca003c00b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29795 : (runProg 6 (evenMask 217) (s29795,get4 s29795 0) p29795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h52 h64 h75 h78 h84 h85 h90 h91 h104 h107 h108 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s29795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4074 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u52 Z989 52),(R Z5167 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6240,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2947 57),(R Z7444 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4741 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5404 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u108 Z2281 108),Z6532,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z430 65),(R (R Z4925 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1603,Z5726,Z1603,Z1603⟩,⟨(R u108 Z2487 108),Z6786,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3533⟩,⟨⟨(R u71 Z745 71),(R (R Z5017 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R Z2743 u21 21),(R Z7045 u75 75),(R Z2743 u21 21),(R Z2743 u21 21)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4119 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1103 85),Z5233,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6308,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4788 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z5545,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2332,Z6632,Z2332,Z2332⟩,Z3331⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4945 u14 14) u78 78) u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1652,Z5772,Z1652,Z1652⟩,⟨(R u121 Z2544 121),Z6815,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3596⟩,⟨⟨(R Z806 u78 78),(R (R Z5045 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u104 Z1845 104),(R Z6034 u75 75),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7094,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4446,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),Z5309,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6374,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7747 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4849,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 Z1481 85),Z5656,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u126 Z2377 126),Z6724,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3385⟩,⟨⟨Z589,(R (R Z4978 u14 14) u78 78),Z589,Z589⟩,⟨(R u65 Z1700 65),Z5833,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u116 116),Z6862,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3645⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5082 u84 84) u90 90),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1903,Z6098,Z1903,Z1903⟩,⟨(R Z2848 u56 56),(R Z7195 u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4575,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1187,(R Z5358 u90 90),Z1187,Z1187⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6424,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1578 u27 27),Z5686,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u107 Z2434 107),(R Z6753 u75 75),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3443⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z4997 u14 14) u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1744,Z5923,Z1744,Z1744⟩,⟨(R u52 Z2668 52),(R Z6936 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3733⟩,⟨⟨Z940,(R Z5128 u84 84),Z940,Z940⟩,⟨(R u104 Z1951 104),(R Z6180 u75 75),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R (R Z7256 u28 28) u75 75),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4083 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 Z1060 85),(R Z5176 u84 84),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u71 Z2016 71),(R Z6256 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),(R Z7452 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4746 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5410 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2285 108),(R Z6568 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R u126 Z3294 126)⟩,⟨⟨Z450,(R (R Z4930 u14 14) u78 78),Z450,Z450⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5738,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2495 104),Z6793,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3550⟩,⟨⟨Z758,(R (R Z5030 u14 14) u78 78),Z758,Z758⟩,⟨(R Z1790 u43 43),Z5994,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2757,Z7053,Z2757,Z2757⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4170 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1108 85),Z5264,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u104 Z2074 104),Z6316,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4822,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1430 91),Z5575,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,Z6652,Z2342,Z2342⟩,Z3351⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R (R Z4950 u14 14) u78 78) u90 90),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1656,Z5778,Z1656,Z1656⟩,⟨(R u121 Z2551 121),Z6831,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3611⟩,⟨⟨(R Z810 u78 78),(R (R Z5050 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u108 Z1853 108),Z6044,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7104,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4486,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5334 u90 90),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2154,Z6392,Z2154,Z2154⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7831,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4857,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 Z1490 85),Z5661,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u126 Z2388 126),Z6733,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3412⟩,⟨⟨(R Z593 u75 75),(R (R Z4983 u14 14) u78 78),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1706,Z5842,Z1706,Z1706⟩,⟨(R u52 Z2623 52),Z6886,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3661⟩,⟨⟨Z875,(R Z5102 u84 84),Z875,Z875⟩,⟨(R Z1920 u69 69),Z6114,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u120 Z2853 120),(R Z7219 u75 75),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3880⟩⟩,⟨⟨⟨Z141,Z4654,Z141,Z141⟩,⟨(R Z1205 u56 56),(R Z5366 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z6447,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1582,Z5692,Z1582,Z1582⟩,⟨(R u107 Z2440 107),(R Z6758 u75 75),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3470⟩,⟨⟨(R u7 Z710 7),(R (R Z5002 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,Z5960,Z1752,Z1752⟩,⟨(R u52 Z2675 52),Z6960,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3739⟩,⟨⟨(R u91 Z958 91),(R Z5137 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z1961 104),(R Z6192 u75 75),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7322 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4098 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5185 u84 84),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u71 Z2023 71),Z6268,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z7494,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4756 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5515,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,Z6592,Z2310,Z2310⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R Z466 u14 14),(R (R Z4935 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1637,Z5746,Z1637,Z1637⟩,⟨Z2507,Z6800,Z2507,Z2507⟩,Z3568⟩,⟨⟨Z778,(R (R Z5035 u14 14) u78 78),Z778,Z778⟩,⟨(R u107 Z1805 107),Z6004,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2766,(R Z7072 u28 28),Z2766,Z2766⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1116,Z5275,Z1116,Z1116⟩,⟨Z2083,Z6346,Z2083,Z2083⟩,⟨Z3071,Z7615,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),Z4838,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1470 u30 30),Z5590,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2347,Z6713,Z2347,Z2347⟩,Z3357⟩,⟨⟨Z551,(R (R Z4968 u14 14) u78 78),Z551,Z551⟩,⟨(R u1 Z1663 1),Z5817,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2573 52),(R Z6840 u28 28),(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3615⟩,⟨⟨(R u65 Z840 65),(R Z5060 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6062 u28 28),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u126 Z2816 126),(R Z7130 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4499,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5341 u90 90),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2161,(R Z6409 u28 28),Z2161,Z2161⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z336 7),Z4879,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1541 126),Z5666,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2403,Z6740,Z2403,Z2403⟩,Z3424⟩,⟨⟨(R Z623 u14 14),(R (R Z4987 u14 14) u78 78),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1723,Z5852,Z1723,Z1723⟩,⟨Z2652,(R Z6891 u28 28),Z2652,Z2652⟩,Z3675⟩,⟨⟨Z897,(R Z5110 u84 84),Z897,Z897⟩,⟨Z1924,(R Z6132 u28 28),Z1924,Z1924⟩,⟨(R u120 Z2857 120),(R Z7240 u75 75),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3886⟩⟩,⟨⟨⟨Z162,Z4702,Z162,Z162⟩,⟨Z1222,(R Z5376 u90 90),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6502,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1586 91),Z5700,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2454,(R Z6769 u28 28),Z2454,Z2454⟩,Z3501⟩,⟨⟨(R u7 Z719 7),(R (R Z5007 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z5969,Z1757,Z1757⟩,⟨(R u52 Z2682 52),Z6985,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3758⟩,⟨⟨Z973,(R Z5147 u84 84),Z973,Z973⟩,⟨Z1975,(R Z6206 u75 75),Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z7400,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4057 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4106 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z5201 u90 90),Z1088,Z1088⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6291,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R u121 Z2964 121) u123 123),Z7516,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z289,Z4777,Z289,Z289⟩,⟨(R u91 Z1378 91),Z5535,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2320,Z6606,Z2320,Z2320⟩,Z3319⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4940 u14 14) u78 78) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1643,Z5762,Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z6809,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3591⟩,⟨⟨Z790,(R (R Z5040 u14 14) u78 78),Z790,Z790⟩,⟨(R u52 Z1821 52),Z6020,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u62 Z2781 62),Z7079,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4274 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z5296,Z1128,Z1128⟩,⟨(R u121 Z2117 121),(R Z6362 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3124,(R Z7696 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z320 71),Z4843,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u85 Z1475 85),Z5641,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u62 Z2356 62),Z6718,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3375⟩,⟨⟨(R u108 Z585 108),(R (R Z4973 u14 14) u78 78),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u65 Z1692 65),Z5822,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),(R Z6847 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3620⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5069 u84 84),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1894,Z6074,Z1894,Z1894⟩,⟨Z2838,Z7157,Z2838,Z2838⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4539,Z88,Z88⟩,⟨(R u71 Z1174 71),(R Z5353 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2173 108),Z6416,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z342 7),Z4893,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1557,Z5671,Z1557,Z1557⟩,⟨(R Z2427 u43 43),(R Z6748 u75 75),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3430⟩,⟨⟨Z644,(R (R Z4992 u14 14) u78 78),Z644,Z644⟩,⟨Z1734,Z5862,Z1734,Z1734⟩,⟨(R (R Z2661 u116 116) u123 123),Z6895,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3710⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5122 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1943,(R Z6172 u75 75),Z1943,Z1943⟩,⟨Z2862,(R (R Z7248 u28 28) u75 75),Z2862,Z2862⟩,(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨Z166,(R (R Z4737 u14 14) u78 78),Z166,Z166⟩,⟨(R Z1229 u84 84),(R Z5395 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6512,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3257⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1594,Z5711,Z1594,Z1594⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6782,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,Z3527⟩,⟨⟨(R u7 Z725 7),(R (R Z5013 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,Z5974,Z1761,Z1761⟩,⟨Z2719,Z7016,Z2719,Z2719⟩,Z3763⟩,⟨⟨(R u52 Z980 52),(R Z5153 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1993 7),(R Z6224 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),Z7412,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4066 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4078 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1051 85),(R Z5171 u84 84),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6244,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2948 57),(R Z7445 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4743 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5406 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u108 Z2282 108),(R Z6538 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z4926 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,Z5730,Z1606,Z1606⟩,⟨(R u104 Z2488 104),Z6787,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3545⟩,⟨⟨(R u71 Z746 71),(R (R Z5019 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u43 43),Z5988,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2744 u21 21),(R Z7046 u75 75),(R Z2744 u21 21),(R Z2744 u21 21)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4123 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1104 85),Z5242,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u104 Z2071 104),(R Z6310 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z4793 u90 90),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z5562,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2334,Z6642,Z2334,Z2334⟩,Z3333⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4946 u14 14) u78 78) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1653,Z5774,Z1653,Z1653⟩,⟨(R u121 Z2547 121),Z6817,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3606⟩,⟨⟨(R Z807 u78 78),(R (R Z5046 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u108 Z1846 108),(R Z6036 u75 75),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 Z2803 126),Z7096,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4450,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z5328 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z6376,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4853,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 Z1484 85),Z5657,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u126 Z2380 126),Z6725,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3386⟩,⟨⟨(R u108 Z590 108),(R (R Z4979 u14 14) u78 78),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1701 65),Z5834,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6868,Z2613,Z2613⟩,Z3647⟩,⟨⟨Z864,(R (R Z5083 u84 84) u90 90),Z864,Z864⟩,⟨Z1905,Z6100,Z1905,Z1905⟩,⟨(R Z2849 u56 56),(R Z7212 u75 75),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4630,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1193,(R Z5359 u90 90),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6428,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1579 u27 27),Z5687,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2437,(R (R Z6754 u28 28) u75 75),Z2437,Z2437⟩,Z3445⟩,⟨⟨(R Z651 u69 69),(R (R Z4998 u14 14) u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1746,Z5954,Z1746,Z1746⟩,⟨(R u52 Z2669 52),Z6939,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3735⟩,⟨⟨(R Z941 u27 27),(R Z5132 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u104 Z1952 104),(R Z6184 u75 75),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7265 u75 75),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4091 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1064 85),(R Z5178 u84 84),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u71 Z2018 71),Z6260,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),Z7461,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4747 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5413 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 Z2294 108),Z6570,(R u108 Z2294 108),(R u108 Z2294 108)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z456,(R (R Z4931 u14 14) u78 78),Z456,Z456⟩,⟨(R (R Z1631 u28 28) u64 64),Z5739,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6795,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3563⟩,⟨⟨Z764,(R (R Z5031 u14 14) u78 78),Z764,Z764⟩,⟨(R Z1791 u43 43),Z5998,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u85 Z2758 85),Z7068,(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3800⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4171 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1110 85),Z5266,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6318,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z3019 57),(R Z7596 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4828,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5582,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2344,Z6664,Z2344,Z2344⟩,Z3352⟩,⟨⟨Z546,(R (R (R Z4951 u14 14) u78 78) u90 90),Z546,Z546⟩,⟨Z1657,Z5784,Z1657,Z1657⟩,⟨Z2556,Z6832,Z2556,Z2556⟩,Z3612⟩,⟨⟨Z811,(R (R Z5052 u14 14) u78 78),Z811,Z811⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6046,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7120,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4491,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z5336 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2157 u44 44),Z6400,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4858,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1496,Z5662,Z1496,Z1496⟩,⟨(R u126 Z2391 126),Z6735,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3413⟩,⟨⟨Z599,(R (R Z4984 u14 14) u78 78),Z599,Z599⟩,⟨Z1712,Z5843,Z1712,Z1712⟩,⟨Z2630,Z6887,Z2630,Z2630⟩,Z3663⟩,⟨⟨Z877,(R Z5104 u84 84),Z877,Z877⟩,⟨(R Z1921 u69 69),Z6115,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u120 Z2854 120),(R Z7220 u75 75),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3881⟩⟩,⟨⟨⟨Z158,Z4666,Z158,Z158⟩,⟨(R Z1207 u56 56),(R Z5367 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6448,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,(R u126 Z3210 126)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1583,Z5693,Z1583,Z1583⟩,⟨(R u107 Z2444 107),(R Z6761 u75 75),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3471⟩,⟨⟨(R u7 Z713 7),(R (R Z5004 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R Z5962 u75 75),Z1754,Z1754⟩,⟨(R u52 Z2676 52),(R Z6961 u28 28),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3750⟩,⟨⟨(R u91 Z961 91),(R Z5138 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u104 Z1963 104),(R (R Z6194 u28 28) u75 75),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2935 57),(R Z7343 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4099 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5189 u84 84),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u104 Z2058 104),Z6271,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2961 121),Z7500,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,(R Z4757 u84 84),Z270,Z270⟩,⟨(R u91 Z1368 91),Z5517,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2313,Z6599,Z2313,Z2313⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z481,(R (R Z4936 u14 14) u78 78),Z481,Z481⟩,⟨Z1638,Z5748,Z1638,Z1638⟩,⟨(R u57 Z2509 57),Z6805,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3569⟩,⟨⟨(R Z779 u14 14),(R (R Z5036 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u107 Z1808 107),Z6006,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2772,Z7074,Z2772,Z2772⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4231,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,Z5286,Z1118,Z1118⟩,⟨(R u57 Z2089 57),Z6348,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7631,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4839,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1471 u21 21) u30 30),Z5593,(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨Z2348,(R Z6714 u75 75),Z2348,Z2348⟩,Z3359⟩,⟨⟨Z557,(R (R Z4969 u14 14) u78 78),Z557,Z557⟩,⟨(R u1 Z1666 1),Z5818,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2576 52),(R Z6841 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3616⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5061 u84 84),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1871,Z6066,Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z7145,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5346 u90 90),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R Z2162 u44 44),(R Z6410 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z337 7),Z4885,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5667,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2404,Z6741,Z2404,Z2404⟩,Z3425⟩,⟨⟨Z625,(R (R Z4989 u14 14) u78 78),Z625,Z625⟩,⟨Z1724,Z5855,Z1724,Z1724⟩,⟨Z2655,Z6892,Z2655,Z2655⟩,Z3677⟩,⟨⟨Z909,(R Z5111 u84 84),Z909,Z909⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨(R u120 Z2858 120),(R Z7241 u75 75),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3931⟩⟩,⟨⟨⟨Z163,(R (R (R Z4733 u14 14) u78 78) u84 84),Z163,Z163⟩,⟨(R u120 Z1223 120),(R Z5378 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6506,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1590 91),Z5703,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2458,Z6773,Z2458,Z2458⟩,Z3503⟩,⟨⟨(R u7 Z720 7),(R (R Z5008 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z5970,Z1758,Z1758⟩,⟨(R u52 Z2686 52),(R Z6993 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3759⟩,⟨⟨(R u52 Z974 52),(R Z5150 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1977,(R Z6208 u75 75),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z7401 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4107 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1097 u21 21) u30 30),(R Z5202 u90 90),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6292,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z2965,Z7549,Z2965,Z2965⟩⟩,⟨⟨Z292,Z4778,Z292,Z292⟩,⟨(R (R u91 Z1389 91) u123 123),Z5536,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2325,Z6618,Z2325,Z2325⟩,Z3322⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1646,Z5766,Z1646,Z1646⟩,⟨(R u121 Z2538 121),Z6810,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3593⟩,⟨⟨Z791,(R (R Z5041 u14 14) u78 78),Z791,Z791⟩,⟨Z1822,Z6026,Z1822,Z1822⟩,⟨(R u62 Z2789 62),Z7082,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4294 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z5299,Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z6363 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7733 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4844,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1476,Z5642,Z1476,Z1476⟩,⟨(R u62 Z2360 62),Z6720,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3376⟩,⟨⟨Z586,(R (R Z4974 u14 14) u78 78),Z586,Z586⟩,⟨(R u65 Z1694 65),Z5826,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),Z6856,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3633⟩,⟨⟨(R u65 Z851 65),(R Z5071 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z6080,Z1897,Z1897⟩,⟨Z2839,(R Z7177 u75 75),Z2839,Z2839⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4566,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5355 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2175 108),Z6418,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z361 71),Z4894,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1563,Z5680,Z1563,Z1563⟩,⟨(R u107 Z2428 107),(R Z6749 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3433⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R Z4994 u14 14) u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1736,Z5868,Z1736,Z1736⟩,⟨(R (R Z2663 u116 116) u123 123),Z6898,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3712⟩,⟨⟨(R Z915 u90 90),(R Z5123 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1945 u40 40),(R Z6176 u75 75),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2863,(R (R Z7249 u28 28) u75 75),Z2863,Z2863⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨Z180,(R (R Z4738 u14 14) u78 78),Z180,Z180⟩,⟨Z1235,(R Z5397 u90 90),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6522,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1595,Z5712,Z1595,Z1595⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),(R Z6783 u28 28),(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩,Z3528⟩,⟨⟨(R u71 Z733 71),(R (R Z5014 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,Z5976,Z1762,Z1762⟩,⟨Z2722,Z7021,Z2722,Z2722⟩,Z3764⟩,⟨⟨Z982,(R Z5155 u84 84),Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z6230 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),(R Z7413 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4067 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4079 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1054 85),(R Z5172 u84 84),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6252,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2950 121),(R Z7446 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4744 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5407 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u108 Z2283 108),(R Z6540 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R Z436 u75 75),(R (R Z4927 u14 14) u78 78),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1614,Z5732,Z1614,Z1614⟩,⟨(R u104 Z2489 104),Z6790,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3546⟩,⟨⟨(R u71 Z751 71),(R (R Z5020 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R Z5990 u28 28),Z1788,Z1788⟩,⟨(R Z2745 u21 21),(R Z7047 u75 75),(R Z2745 u21 21),(R Z2745 u21 21)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4142 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1105 85),Z5248,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6312 u28 28),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4795 u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u91 Z1426 91),Z5566,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,Z6644,Z2336,Z2336⟩,Z3337⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R (R Z4947 u14 14) u78 78) u90 90),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1654,Z5775,Z1654,Z1654⟩,⟨(R u121 Z2548 121),(R Z6829 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩,⟨⟨(R Z808 u78 78),(R (R Z5047 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6040,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u126 Z2806 126),(R Z7097 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4474,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R Z5330 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z6380,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7797,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4854,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1485,Z5658,Z1485,Z1485⟩,⟨(R u126 Z2382 126),Z6728,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3388⟩,⟨⟨(R u108 Z591 108),(R (R Z4980 u14 14) u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1703 65),Z5837,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2619 52),(R Z6884 u75 75),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3649⟩,⟨⟨Z866,(R (R Z5086 u84 84) u90 90),Z866,Z866⟩,⟨Z1911,(R Z6102 u75 75),Z1911,Z1911⟩,⟨(R Z2850 u56 56),(R Z7216 u75 75),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4646,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1196,(R Z5362 u90 90),Z1196,Z1196⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6440,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1580 91),Z5688,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u107 Z2438 107),(R Z6756 u75 75),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3446⟩,⟨⟨Z705,(R (R Z5000 u14 14) u78 78),Z705,Z705⟩,⟨Z1749,Z5956,Z1749,Z1749⟩,⟨(R u52 Z2670 52),Z6948,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3737⟩,⟨⟨(R Z942 u27 27),(R Z5133 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u104 Z1954 104),(R Z6190 u75 75),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z7275 u75 75),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4094 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5181 u84 84),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u71 Z2019 71),Z6262,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),Z7490,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,(R (R Z4749 u14 14) u78 78),Z247,Z247⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5414 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,Z6579,Z2295,Z2295⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z461 u14 14),(R (R Z4932 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5741,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6796 u28 28),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3564⟩,⟨⟨Z775,(R (R Z5032 u14 14) u78 78),Z775,Z775⟩,⟨(R u107 Z1799 107),Z6000,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u85 Z2761 85),Z7069,(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3801⟩⟩,⟨⟨⟨Z35,(R Z4182 u84 84),Z35,Z35⟩,⟨Z1113,Z5271,Z1113,Z1113⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6338,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z3020 57),Z7598,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4832,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1447,Z5583,Z1447,Z1447⟩,⟨Z2345,Z6672,Z2345,Z2345⟩,Z3353⟩,⟨⟨Z547,(R (R Z4966 u14 14) u78 78),Z547,Z547⟩,⟨Z1658,Z5785,Z1658,Z1658⟩,⟨Z2560,Z6833,Z2560,Z2560⟩,Z3613⟩,⟨⟨(R u1 Z814 1),(R (R Z5053 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1857 104),Z6052,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7121,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4494,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R Z5338 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2159 u44 44),Z6407,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z334,Z4867,Z334,Z334⟩,⟨(R u126 Z1530 126),Z5664,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2396 u78 78),Z6737,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3415⟩,⟨⟨(R Z620 u14 14),(R (R Z4985 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1713,Z5845,Z1713,Z1713⟩,⟨Z2632,Z6888,Z2632,Z2632⟩,Z3666⟩,⟨⟨Z879,(R Z5108 u84 84),Z879,Z879⟩,⟨(R Z1922 u69 69),Z6120,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u120 Z2855 120),(R Z7224 u75 75),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3882⟩⟩,⟨⟨⟨Z159,Z4674,Z159,Z159⟩,⟨(R u120 Z1212 120),(R Z5369 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6494 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3211⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u91 Z1584 91),Z5696,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u107 Z2446 107),(R Z6763 u75 75),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3472⟩,⟨⟨(R u7 Z714 7),(R (R Z5005 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,(R Z5964 u75 75),Z1755,Z1755⟩,⟨(R u52 Z2680 52),Z6964,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3754⟩,⟨⟨(R Z966 u84 84),(R Z5142 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1965 104),(R Z6198 u75 75),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2936 57),Z7370,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4102 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5192 u84 84),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6272,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2962 121),(R Z7512 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4762 u84 84),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u91 Z1369 91),Z5522,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2316,Z6600,Z2316,Z2316⟩,Z3317⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4938 u14 14) u78 78) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1639,Z5749,Z1639,Z1639⟩,⟨(R u57 Z2512 57),Z6807,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3570⟩,⟨⟨(R Z780 u14 14),(R (R Z5037 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1814,Z6008,Z1814,Z1814⟩,⟨(R u62 Z2777 62),Z7075,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4239,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,Z5292,Z1119,Z1119⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6352,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u108 Z3116 108),(R Z7689 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z317 7),Z4841,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1472 u21 21) u30 30),Z5602,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u62 Z2351 62),Z6715,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3372⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4971 u14 14) u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1672 1),Z5819,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,(R Z6842 u28 28),Z2585,Z2585⟩,Z3618⟩,⟨⟨(R u65 Z845 65),(R Z5063 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z6068,Z1879,Z1879⟩,⟨Z2825,Z7152,Z2825,Z2825⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4510,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5348 u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u108 Z2164 108),(R Z6411 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z339 7),Z4890,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,Z5668,Z1553,Z1553⟩,⟨Z2409,Z6742,Z2409,Z2409⟩,Z3427⟩,⟨⟨Z638,(R (R Z4990 u14 14) u78 78),Z638,Z638⟩,⟨Z1726,Z5858,Z1726,Z1726⟩,⟨Z2658,Z6893,Z2658,Z2658⟩,Z3707⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5113 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1933,Z6139,Z1933,Z1933⟩,⟨(R u120 Z2859 120),(R Z7242 u75 75),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3935⟩⟩,⟨⟨⟨Z164,(R (R Z4734 u14 14) u78 78),Z164,Z164⟩,⟨(R u120 Z1224 120),(R Z5380 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6508,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1591 91),Z5704,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z6779,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,Z3505⟩,⟨⟨(R u7 Z722 7),(R (R Z5010 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z5971,Z1759,Z1759⟩,⟨(R (R u52 Z2689 52) u56 56),(R Z6994 u28 28),(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩,Z3760⟩,⟨⟨Z976,(R Z5151 u84 84),Z976,Z976⟩,⟨(R u7 Z1990 7),(R Z6212 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z7404,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4114 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1098 u21 21) u30 30),(R Z5206 u90 90),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6294,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4779,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z5537,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2326,Z6620,Z2326,Z2326⟩,Z3323⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4942 u14 14) u78 78) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1649,Z5768,Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3594⟩,⟨⟨Z794,(R (R Z5042 u14 14) u78 78),Z794,Z794⟩,⟨(R u52 Z1828 52),Z6030,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 Z2790 62),Z7087,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4378,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),Z5301,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6366,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7741 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4845,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u85 Z1478 85),Z5649,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R u62 Z2362 62),(R Z6721 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3382⟩,⟨⟨(R u108 Z587 108),(R (R Z4975 u14 14) u78 78),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1695 65),Z5827,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u116 116),Z6857,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3642⟩,⟨⟨(R u65 Z853 65),(R (R Z5076 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z6090,Z1899,Z1899⟩,⟨Z2842,(R Z7189 u75 75),Z2842,Z2842⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4570,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,(R Z5356 u90 90),Z1182,Z1182⟩,⟨(R u108 Z2177 108),Z6420,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z362 71),Z4899,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1574 u27 27),Z5682,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2430,(R Z6750 u75 75),Z2430,Z2430⟩,Z3439⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z4995 u14 14) u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1741,Z5871,Z1741,Z1741⟩,⟨(R (R Z2664 u116 116) u123 123),Z6900,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3713⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5126 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1948 u40 40),(R Z6178 u75 75),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2865,(R (R Z7250 u28 28) u75 75),Z2865,Z2865⟩,Z3998⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4739 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u57 Z1242 57),(R Z5401 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6524,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1597 91),Z5713,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u104 Z2482 104),Z6784,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3530⟩,⟨⟨(R u71 Z739 71),(R (R Z5015 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,Z5978,Z1763,Z1763⟩,⟨Z2740,(R Z7042 u75 75),Z2740,Z2740⟩,Z3775⟩,⟨⟨(R u52 Z983 52),(R Z5165 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1996 7),(R Z6232 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z7416,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4070 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4082 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1058 85),(R Z5174 u84 84),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6254 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2951 121),(R Z7450 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4745 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5408 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2284 108),(R Z6542 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u126 Z3293 126)⟩,⟨⟨Z440,(R (R Z4929 u14 14) u78 78),Z440,Z440⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5736,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6792,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3547⟩,⟨⟨(R Z754 u75 75),(R (R Z5029 u14 14) u78 78),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R Z1789 u43 43),(R Z5992 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u85 Z2749 85),(R Z7050 u75 75),(R u85 Z2749 85),(R u85 Z2749 85)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4167 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1107 85),Z5262,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6314,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4820,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1427 91),Z5573,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2339,Z6650,Z2339,Z2339⟩,Z3341⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R (R Z4948 u14 14) u78 78) u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1655,Z5777,Z1655,Z1655⟩,⟨(R u121 Z2550 121),Z6830,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3610⟩,⟨⟨Z809,(R (R Z5049 u14 14) u78 78),Z809,Z809⟩,⟨(R u104 Z1851 104),Z6042,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2807 126),Z7100,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4482,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),(R Z5333 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z6390,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7802,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4855,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 Z1487 85),Z5659,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u126 Z2386 126),Z6732,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3390⟩,⟨⟨(R u108 Z592 108),(R (R Z4981 u14 14) u78 78),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1704 65),Z5841,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2620 52),Z6885,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3651⟩,⟨⟨Z869,(R (R Z5087 u84 84) u90 90),Z869,Z869⟩,⟨(R Z1919 u69 69),Z6108,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u120 Z2852 120),(R (R Z7217 u28 28) u75 75),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4650,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1203,(R Z5363 u90 90),Z1203,Z1203⟩,⟨(R u107 Z2226 107),Z6446,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1581,Z5689,Z1581,Z1581⟩,⟨(R u107 Z2439 107),(R Z6757 u75 75),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3469⟩,⟨⟨(R u7 Z707 7),(R (R Z5001 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,Z5958,Z1750,Z1750⟩,⟨(R u52 Z2674 52),Z6953,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3738⟩,⟨⟨(R Z943 u27 27),(R Z5136 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1957,(R Z6191 u75 75),Z1957,Z1957⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z7297 u28 28),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4095 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5182 u84 84),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u71 Z2022 71),Z6264,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),(R Z7491 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4750 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1312 u28 28),(R Z5417 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2304,Z6580,Z2304,Z2304⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z462 u14 14),(R (R Z4933 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1633,Z5742,Z1633,Z1633⟩,⟨(R u104 Z2500 104),Z6799,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3566⟩,⟨⟨Z777,(R (R Z5034 u14 14) u78 78),Z777,Z777⟩,⟨(R u107 Z1802 107),Z6002,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u85 Z2764 85),Z7071,(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4187 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5273,Z1114,Z1114⟩,⟨(R u104 Z2078 104),Z6340,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3029 57),Z7605,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4834,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5586,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2346,Z6708,Z2346,Z2346⟩,Z3355⟩,⟨⟨Z548,(R (R Z4967 u14 14) u78 78),Z548,Z548⟩,⟨Z1659,Z5788,Z1659,Z1659⟩,⟨(R u52 Z2572 52),(R Z6839 u28 28),(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3614⟩,⟨⟨(R u1 Z819 1),(R (R Z5056 u14 14) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u108 Z1859 108),Z6060,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2815 126),(R Z7128 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R Z5340 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u44 44),Z6408,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z335 7),Z4877,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1535 126),Z5665,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,(R Z6738 u28 28),Z2401,Z2401⟩,Z3422⟩,⟨⟨(R Z621 u14 14),(R (R Z4986 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1717,Z5849,Z1717,Z1717⟩,⟨Z2651,Z6890,Z2651,Z2651⟩,Z3668⟩,⟨⟨Z882,(R Z5109 u84 84),Z882,Z882⟩,⟨(R Z1923 u69 69),(R Z6130 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u120 Z2856 120),(R (R Z7238 u28 28) u75 75),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3885⟩⟩,⟨⟨⟨Z161,Z4679,Z161,Z161⟩,⟨(R u120 Z1217 120),(R Z5375 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6500,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3231⟩,⟨⟨Z387,(R (R (R Z4913 u14 14) u78 78) u84 84),Z387,Z387⟩,⟨(R u91 Z1585 91),Z5697,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2451,Z6764,Z2451,Z2451⟩,Z3498⟩,⟨⟨(R u7 Z716 7),(R (R Z5006 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z5968,Z1756,Z1756⟩,⟨(R u52 Z2681 52),Z6965,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3756⟩,⟨⟨Z971,(R Z5146 u84 84),Z971,Z971⟩,⟨(R u104 Z1966 104),(R Z6202 u75 75),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2938 57),Z7398,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4055 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4103 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R Z5196 u90 90),Z1076,Z1076⟩,⟨(R u104 Z2061 104),Z6284,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2963 121),Z7515,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4763 u84 84),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u91 Z1372 91),Z5526,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2318,Z6602,Z2318,Z2318⟩,Z3318⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1640,Z5752,Z1640,Z1640⟩,⟨(R u57 Z2518 57),(R Z6808 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3589⟩,⟨⟨Z783,(R (R Z5038 u14 14) u78 78),Z783,Z783⟩,⟨Z1818,Z6018,Z1818,Z1818⟩,⟨(R u62 Z2780 62),Z7076,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4266 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,Z5293,Z1121,Z1121⟩,⟨(R u121 Z2115 121),Z6360,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7690 u28 28),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z319 71),Z4842,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1474,Z5611,Z1474,Z1474⟩,⟨(R u62 Z2354 62),Z6716,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3373⟩,⟨⟨Z584,(R (R Z4972 u14 14) u78 78),Z584,Z584⟩,⟨(R u65 Z1689 65),Z5821,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,(R Z6845 u28 28),Z2596,Z2596⟩,Z3619⟩,⟨⟨(R u65 Z847 65),(R Z5066 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z6070,Z1893,Z1893⟩,⟨Z2836,Z7155,Z2836,Z2836⟩,Z3866⟩⟩,⟨⟨⟨Z87,Z4531,Z87,Z87⟩,⟨(R u71 Z1172 71),(R Z5352 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2166 108),(R Z6412 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z340 7),Z4892,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1555,Z5670,Z1555,Z1555⟩,⟨(R Z2423 u43 43),Z6745,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3428⟩,⟨⟨Z641,(R (R Z4991 u14 14) u78 78),Z641,Z641⟩,⟨Z1729,Z5859,Z1729,Z1729⟩,⟨(R (R Z2660 u116 116) u123 123),Z6894,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3708⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5121 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1934,Z6144,Z1934,Z1934⟩,⟨(R u120 Z2860 120),(R Z7247 u75 75),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4735 u14 14) u78 78) u90 90),Z165,Z165⟩,⟨(R u120 Z1228 120),(R Z5390 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6511,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4917 u14 14) u78 78) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1592 91),Z5707,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6780,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3506⟩,⟨⟨(R u7 Z723 7),(R (R Z5011 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,Z5972,Z1760,Z1760⟩,⟨(R (R u52 Z2692 52) u56 56),Z7009,(R (R u52 Z2692 52) u56 56),(R (R u52 Z2692 52) u56 56)⟩,Z3762⟩,⟨⟨(R u52 Z977 52),(R Z5152 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1992 7),(R Z6222 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),Z7408,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4065 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4115 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1101 u21 21) u30 30),Z5231,(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u104 Z2069 104),Z6300,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7581,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4780,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5538,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2330,Z6626,Z2330,Z2330⟩,Z3326⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4944 u14 14) u78 78) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1650,Z5770,Z1650,Z1650⟩,⟨(R u121 Z2542 121),Z6812,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3595⟩,⟨⟨(R Z805 u78 78),(R (R Z5043 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u52 Z1834 52),Z6032,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u62 Z2792 62),Z7088,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),Z5308,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6370,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7745 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4848,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1479,Z5653,Z1479,Z1479⟩,⟨(R u62 Z2365 62),Z6723,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3384⟩,⟨⟨(R u108 Z588 108),(R (R Z4977 u14 14) u78 78),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1698 65),Z5831,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6860,Z2611,Z2611⟩,Z3644⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z5081 u84 84) u90 90),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1902,Z6092,Z1902,Z1902⟩,⟨Z2843,(R (R Z7192 u28 28) u75 75),Z2843,Z2843⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4574,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1184,(R Z5357 u90 90),Z1184,Z1184⟩,⟨Z2187,Z6422,Z2187,Z2187⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z363 71),Z4900,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1577,Z5683,Z1577,Z1577⟩,⟨(R u107 Z2433 107),(R Z6751 u75 75),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3441⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z4996 u14 14) u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1743,(R Z5886 u75 75),Z1743,Z1743⟩,⟨(R Z2665 u123 123),(R Z6910 u75 75),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3715⟩,⟨⟨(R Z938 u27 27),(R Z5127 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1949,(R Z6179 u75 75),Z1949,Z1949⟩,⟨Z2877,(R (R Z7254 u28 28) u75 75),Z2877,Z2877⟩,Z4002⟩⟩,⟨⟨⟨Z189,(R (R Z4740 u14 14) u78 78),Z189,Z189⟩,⟨(R u57 Z1244 57),(R Z5403 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2280 108),Z6531,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u65 Z422 65),(R (R Z4924 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1598 91),Z5715,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6785,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z3531⟩,⟨⟨(R u71 Z740 71),(R (R Z5016 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1764,Z5980,Z1764,Z1764⟩,⟨(R Z2741 u21 21),(R (R Z7043 u28 28) u75 75),(R Z2741 u21 21),(R Z2741 u21 21)⟩,Z3776⟩,⟨⟨(R u52 Z986 52),(R Z5166 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1997 7),Z6236,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R Z7434 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4071 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29795 ok29795)
