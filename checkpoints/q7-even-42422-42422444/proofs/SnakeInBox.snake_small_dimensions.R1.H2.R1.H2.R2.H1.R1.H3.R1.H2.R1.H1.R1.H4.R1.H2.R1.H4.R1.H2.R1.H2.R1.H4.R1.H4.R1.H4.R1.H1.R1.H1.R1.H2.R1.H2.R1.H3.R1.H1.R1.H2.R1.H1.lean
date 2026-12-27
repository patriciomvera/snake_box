import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s34245 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326231) (lf 90117) (lf 90117)) (node (lf 4228112407) (lf 7822239225953552613400) (lf 4228112407) (lf 4228112407)) (node (lf 954875284611965060) (lf 8634040102376557953088) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14832738461) (lf 792710506137124876) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 3342667) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035923583015338118) (lf 837755299309240348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053955576194228418) (lf 9150639015030982262860) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7449927719) (lf 7674566193072293806102) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 7896161321232462676012) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 9150621011627589025888) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177963) (lf 8781442900588476366880) (lf 16175177963) (lf 16175177963))) (node (node (lf 88520954912905) (lf 1080969472745799744) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665770) (lf 8634058111277509328950) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 999917328870719638) (lf 7305703361494888349704) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 108863999754302) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 9150485864056349065240) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127008023109831) (lf 8855491103254022799424) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025195679) (lf 675621313871790100) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 647185) (lf 3359063) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 8855355975473992138780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 8634085149367948017748) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584145509) (lf 7305703369191469744150) (lf 7584145509) (lf 7584145509))) (node (node (lf 14295441557) (lf 900803497418096664) (lf 14295441557) (lf 14295441557)) (node (lf 91882494649641645491191824) (lf 1008900881242652716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8855378520966094717072) (lf 909811795379175450) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192058063) (lf 6494001601647080685604) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 102815008792731) (lf 1035940073541779532) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 864793389747929146) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769429) (lf 909801897425715208) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039992) (lf 891820484265033796) (lf 2039992) (lf 2039992)))) (node (node (node (lf 13221568645) (lf 3260721) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454617) (lf 9150548914451132366872) (lf 123708011454617) (lf 123708011454617)) (node (lf 4899528713) (lf 1117002666804543560) (lf 4899528713) (lf 4899528713)) (node (lf 53332287299617) (lf 7305703368091958116372) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1140957193) (lf 3440993) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 8855446047466539712540) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1008923970986836054) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 991345) (lf 999881586957074454) (lf 991345) (lf 991345))) (node (node (lf 118208171548823) (lf 981870489734168604) (lf 118208171548823) (lf 118208171548823)) (node (lf 1507492) (lf 7822284278442500816950) (lf 1507492) (lf 1507492)) (node (lf 14698569923) (lf 7305577260705321746440) (lf 14698569923) (lf 14698569923)) (node (lf 132507192107217) (lf 7305703377987562766374) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18143888236557) (lf 1117010364392734806) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 8634058113476532584506) (lf 1597507) (lf 1597507)) (node (lf 104576584825607806998102042) (lf 7674512144379207122956) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1949918))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 15235080355) (lf 6862963500321660567580) (lf 15235080355) (lf 15235080355)) (node (lf 936859236700815496) (lf 981896875664425036) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7181475939) (lf 936830092259754004) (lf 7181475939) (lf 7181475939))) (node (node (lf 14026940553) (lf 3162479) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 837764095402262572) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 9150593986731289870426) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458690250) (lf 6494019610548032061466) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 48929945346057) (lf 1035927978913873974) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107986675685179542) (lf 8043735279319965663286) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 117112082825364) (lf 828750301493461000) (lf 117112082825364) (lf 117112082825364)) (node (lf 1007699) (lf 936842186350641194) (lf 1007699) (lf 1007699))) (node (node (lf 121506840682645) (lf 1053968763756265483) (lf 121506840682645) (lf 121506840682645)) (node (lf 55530505183301) (lf 8265060184905422045248) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241869853) (lf 7453178237092054122508) (lf 6241869853) (lf 6241869853)) (lf 3260685)))) (node (node (node (node (lf 155659) (lf 3522841) (lf 155659) (lf 155659)) (node (lf 10805829783) (lf 8633895965198249279512) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 981890278594658368) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690034767) (lf 7453376395475658784780) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 95118293082253) (lf 3539277) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288653861) (lf 7822284264148849655836) (lf 3288653861) (lf 3288653861)) (node (lf 1679437) (lf 963886875201421396) (lf 1679437) (lf 1679437)) (node (lf 131407143526567) (lf 6493992586751244533782) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 46731190509573) (lf 3375485) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879702695) (lf 8486457131592242069548) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 1080990361923141732) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177901) (lf 87966836310048) (lf 16175177901) (lf 16175177901))) (node (node (lf 6789122479188201341064) (lf 954873081225707592) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532058) (lf 9150593966940080570422) (lf 1532058) (lf 1532058)) (node (lf 9076798001593970114710) (lf 891813890416492552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 107764488273988) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597603) (lf 3326241) (lf 1597603) (lf 1597603)) (node (lf 123705863954589) (lf 8043735262827291246616) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466157489772093574) (lf 918844281857867848) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 14967070935) (lf 693635712381304852) (lf 14967070935) (lf 14967070935))) (node (node (lf 1187975) (lf 3342681) (lf 1187975) (lf 1187975)) (node (lf 102815948431523) (lf 954848889621086236) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301381) (lf 1053958868151599188) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121098343) (lf 8191147084731138834454) (lf 8121098343) (lf 8121098343))) (node (node (lf 14295408773) (lf 981868290710913048) (lf 14295408773) (lf 14295408773)) (node (lf 106114751766673) (lf 9150593961442522431532) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 5682227753418909384712) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 747687704002871332) (lf 16040943823) (lf 16040943823))) (node (node (lf 120409073885339) (lf 963886877550231636) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 9150485882748046737466) (lf 1581121) (lf 1581121)) (node (lf 66526426865689) (lf 5534689831825006821388) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007709) (lf 936857580050448454) (lf 1007709) (lf 1007709)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773784) (lf 1008889886126374936) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5973286981) (lf 9150666034429723279432) (lf 5973286981) (lf 5973286981)) (node (lf 12986944727638820388896) (lf 936849887495585812) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 2214731785) (lf 3375461) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 1080949679992897564) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1035945568885309526) (lf 6376005711) (lf 6376005711)) (node (lf 59930565173291) (lf 891795195497594902) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 118209782210711) (lf 1080949681536499740) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 8633941017687197483062) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 6124994647185017716744) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507124990160) (lf 909828290939273254) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 18143888187405) (lf 1117012563415990362) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 1035930175722520634) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066955) (lf 5682272791614206427148) (lf 122610245066955) (lf 122610245066955)) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 3506497) (lf 110511187435657) (lf 110511187435657)) (node (lf 6778363941) (lf 774704904525938716) (lf 6778363941) (lf 6778363941)) (node (lf 114362699776136) (lf 9150566957436944203852) (lf 114362699776136) (lf 114362699776136)) (node (lf 15504007331) (lf 6493947550754970746902) (lf 15504007331) (lf 15504007331))) (node (node (lf 7674638256168252833928) (lf 3457393) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 8486367059599694495788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 1117012562409193562) (lf 16040714439) (lf 16040714439)) (node (lf 1071985919098699946) (lf 6125057710773940551712) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 48930482233353) (lf 1116992772206690358) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622839) (lf 8634031089679745056822) (lf 16711622839) (lf 16711622839)) (node (lf 52232775721031) (lf 6493992579054663139336) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 909828291610361904) (lf 2023651) (lf 2023651))) (node (node (lf 990879889489084564) (lf 1117021359509012586) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112713432342723) (lf 9150503900445091135552) (lf 112713432342723) (lf 112713432342723)) (node (lf 6241820749) (lf 720652910354235404) (lf 6241820749) (lf 6241820749)) (lf 3244303)))) (node (node (node (node (lf 548883) (lf 3293467) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 7896071238244798824472) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 8634085138372831739968) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 52232909938767) (lf 999876089399148556) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112711552835717) (lf 3260753) (lf 112711552835717) (lf 112711552835717)) (node (lf 401447) (lf 8855301932278463594524) (lf 401447) (lf 401447)) (node (lf 59928551710789) (lf 9150548947436481200212) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407143297191) (lf 6494001593950499291158) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10268876947) (lf 3473789) (lf 10268876947) (lf 10268876947)) (node (lf 16040452263) (lf 8265105209906579554348) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 1117024657037197412) (lf 123709085556881) (lf 123709085556881)) (node (lf 110620845065368920025317422) (lf 891800693055733792) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 828750302635278472) (lf 1008916274136809483) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124077) (lf 1116992771199893558) (lf 4094124077) (lf 4094124077)) (node (lf 48934106603545) (lf 891787497708175368) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781975) (lf 114361558040656) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 8634031073187070640152) (lf 88521223381137) (lf 88521223381137)) (node (lf 48933166964805) (lf 8265096218100487585864) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967038159) (lf 7453205263087864905748) (lf 14967038159) (lf 14967038159))) (node (node (lf 1302663) (lf 3473755) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 9150548916650155622428) (lf 129204361715875) (lf 129204361715875)) (node (lf 130306155323533) (lf 9150621005030519259220) (lf 130306155323533) (lf 130306155323533)) (node (lf 843849) (lf 909828289865531414) (lf 843849) (lf 843849))) (node (node (lf 47832447000599) (lf 1035911486239457304) (lf 47832447000599) (lf 47832447000599)) (node (lf 864788446912544912) (lf 1116987273641754668) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 828739306377019400) (lf 5839151123) (lf 5839151123)) (node (lf 8855513644349823500462) (lf 792723700276658212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 120409073868947) (lf 1035944471588290644) (lf 120409073868947) (lf 120409073868947)) (node (lf 11806208975238779502624) (lf 9150503897146556252218) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 66526426767385) (lf 6124985642184786214924) (lf 66526426767385) (lf 66526426767385)) (node (lf 761917) (lf 999910174259609674) (lf 761917) (lf 761917)))) (node (node (node (lf 73735) (lf 3391803) (lf 73735) (lf 73735)) (node (lf 1335331) (lf 1035911484024848408) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 954875277900152908) (lf 48933703852041) (lf 48933703852041)) (node (lf 123709890896033) (lf 7305793440084505690132) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5436088337) (lf 3506533) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238059478307651596) (lf 9150666010240467468316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731147) (lf 9150621006130030886998) (lf 7449731147) (lf 7449731147)) (node (lf 109412288176133265261609002) (lf 936831191771381782) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7896026205551489900678) (lf 1035922479140667403) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512780695877238806) (lf 9150485880549023481910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974708232082422267924) (lf 675614716802023432) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132506990543024) (lf 891803991590617126) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 85837127663781805736230924) (lf 1080987064931844192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13624729795) (lf 8634112156672061128762) (lf 13624729795) (lf 13624729795)) (node (lf 999920078253867210) (lf 6493929530858903093260) (lf 999920078253867210) (lf 999920078253867210)) (lf 3383707))) (node (node (node (lf 900803497552822404) (lf 3162439) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3691372583) (lf 8043600157037493141532) (lf 3691372583) (lf 3691372583)) (node (lf 99740291179273090748661770) (lf 9150593979034708475980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693667) (lf 7674539171474529533974) (lf 7315693667) (lf 7315693667))) (node (node (lf 1812127763) (lf 3424627) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693858444) (lf 7896125292435443646508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418185) (lf 9150639022727563657306) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315742797) (lf 828753601639006240) (lf 7315742797) (lf 7315742797))) (node (node (lf 10330573015638421454856) (lf 102263641899066) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16711688377) (lf 963870382527004726) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038939215151126) (lf 8191093033839028895752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991349) (lf 96762929332272) (lf 991349) (lf 991349))) (node (node (lf 1302559) (lf 8486204919017992585240) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 954868680830386240) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853205) (lf 6494001588452941152268) (lf 14832853205) (lf 14832853205)) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 9150449835259330035736) (lf 53328528777241) (lf 53328528777241)) (node (lf 118211393167559) (lf 1053947873035321408) (lf 118211393167559) (lf 118211393167559)) (node (lf 12913148743045081579550) (lf 828744804740546580) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 918828891648401540) (lf 3391829) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 303113) (lf 7896125283639350624284) (lf 303113) (lf 303113)) (node (lf 100344827939109294114947140) (lf 8855419056655101018196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1071983720075411622) (lf 6494019608349008805910) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10537345173) (lf 126452897726475) (lf 10537345173) (lf 10537345173)) (node (lf 7583703085) (lf 8265123224305089069100) (lf 7583703085) (lf 7583703085)) (node (lf 132505178546321) (lf 74775045799944) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194347) (lf 936836689329520672) (lf 16175194347) (lf 16175194347))) (node (node (lf 85231410240267290920763402) (lf 1117002667811340360) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 8855491097756464660534) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882121) (lf 882780299661443080) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988264583256) (lf 999913472794427454) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 4630814725) (lf 3440941) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938193) (lf 8265105198911463276568) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436416071) (lf 9150548940839411433544) (lf 5436416071) (lf 5436416071)) (node (lf 53332690018385) (lf 7305658332095684329492) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 9150566931048665137180) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8117504253868195217548) (lf 981902373222563926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121000009) (lf 891795194289569814) (lf 8121000009) (lf 8121000009))) (node (node (lf 84023517546408279848181766) (lf 819740903148535836) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1080969475564880016) (lf 9150666019036560490540) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295916691) (lf 6124985639985762959368) (lf 14295916691) (lf 14295916691)) (node (lf 62129856716849) (lf 891802892078989348) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 981886983818403986) (lf 1008923973335646294) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953518256) (lf 963872581550260282) (lf 12953518256) (lf 12953518256)) (node (lf 104576584825608357357961290) (lf 666609714825691148) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16577847519))) (node (node (node (lf 1122439) (lf 3522875) (lf 1122439) (lf 1122439)) (node (lf 11208532131) (lf 9150620972045170425880) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 963882477154910284) (lf 110514274869385) (lf 110514274869385)) (node (lf 123709957996704) (lf 891794095985967124) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 11879456909) (lf 3441003) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 819749696892747820) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1008926170010091610) (lf 14027448523) (lf 14027448523)) (node (lf 131407411962059) (lf 720660606935629850) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 13745439023113) (lf 954863185621057590) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 8486421108292781178934) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 693629115311538184) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007735) (lf 828759099868315690) (lf 1007735) (lf 1007735))) (node (node (lf 86322065875085) (lf 131948912345095) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 9150485886046581620800) (lf 15235375299) (lf 15235375299)) (node (lf 1810525) (lf 7453160222693544607756) (lf 1810525) (lf 1810525)) (lf 3326217))) (node (node (node (lf 352267) (lf 3293511) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 7084387479601361141788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 1117004865827799116) (lf 129206375243971) (lf 129206375243971)) (node (lf 6778560549) (lf 828750302432985110) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 8486421102795223040044) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 1080987063388242016) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194605) (lf 828759099197227040) (lf 7584194605) (lf 7584194605))) (node (node (lf 101715094462613) (lf 105562176782400) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 9150548930943806783542) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 7674593206973476683784) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 8191246178216592326704) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375612447) (lf 7895981166252251250712) (lf 6375612447) (lf 6375612447)) (node (lf 7822338331541218279556) (lf 9150539929242110165056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305037) (lf 7453250294686092181516) (lf 15101305037) (lf 15101305037)) (lf 3211543))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 7896026202248525037592) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 8855401031261475225664) (lf 1630279) (lf 1630279)) (node (lf 8265136760400524181660) (lf 8781442889593360089100) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 81000833945388945089052676) (lf 3391821) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981061849222) (lf 8855274910680699322396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173398221003) (lf 9150666036628746534988) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 6912794663) (lf 720658409657204758) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944596496403) (lf 3539321) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228243495) (lf 8043735273822407524396) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 9150639026026098540640) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906726093) (lf 909828290536620064) (lf 15906726093) (lf 15906726093))) (node (node (lf 101715631349909) (lf 1080969471201902603) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124558541550665754) (lf 9150566945342316298294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568553951382) (lf 792708307113869320) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 111063023042622) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597575) (lf 3211553) (lf 1597575) (lf 1597575)) (node (lf 87046201075363972919787536) (lf 918817893578801176) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7896134315035445444742) (lf 9150639008433912496192) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101321431) (lf 8191029990041315360788) (lf 15101321431) (lf 15101321431))) (node (node (lf 385035) (lf 3408215) (lf 385035) (lf 385035)) (node (lf 90068884478223274941366282) (lf 9150503880653881835548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 8855446078252865290324) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121016421) (lf 7453277321781414592534) (lf 8121016421) (lf 8121016421))) (node (node (lf 10537312389) (lf 918817895927611416) (lf 10537312389) (lf 10537312389)) (node (lf 106114751783085) (lf 8486511174787770613804) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855446076609906966672) (lf 101165808132128) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194319) (lf 7305658340891777351716) (lf 16175194319) (lf 16175194319))) (node (node (lf 120407194837147) (lf 1035940071326973963) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893935505438) (lf 8486367067296275890234) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287332377) (lf 936823495189987336) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007723) (lf 936856480538820676) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454609) (lf 8265123213309972791320) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852101) (lf 9150620998433449492552) (lf 48933703852101) (lf 48933703852101)) (node (lf 12986944728738600517712) (lf 7674638249566820237332) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2214731789) (lf 3490145) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 9150593952646429409308) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 8634085150467459645526) (lf 1695823) (lf 1695823)) (node (lf 925769) (lf 7453367393773962166294) (lf 925769) (lf 925769))) (node (node (lf 118209782161559) (lf 85770967482396) (lf 118209782161559) (lf 118209782161559)) (node (lf 1507476) (lf 7896071254737473241142) (lf 1507476) (lf 1507476)) (node (lf 14698569875) (lf 7674512142180183867400) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107185) (lf 792724799788285990) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 33537319477275) (lf 1035947770123173978) (lf 33537319477275) (lf 33537319477275)) (node (lf 4765294659) (lf 9150566947541339553850) (lf 4765294659) (lf 4765294659)) (node (lf 122610379350219) (lf 666609716570521612) (lf 122610379350219) (lf 122610379350219)) (lf 16510730462))) (node (node (node (lf 4899151881) (lf 3375425) (lf 4899151881) (lf 4899151881)) (node (lf 15235113123) (lf 7084324429206577840156) (lf 15235113123) (lf 15235113123)) (node (lf 936859236700815496) (lf 8486484170782192386124) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7181492323) (lf 8781587009179482718228) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879587985) (lf 3285391) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577765) (lf 8486340038001930223660) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 1035947767908565082) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458690218) (lf 7453250302382673575962) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 18143619751945) (lf 1035927976698888203) (lf 18143619751945) (lf 18143619751945)) (node (lf 135252212498582) (lf 8265096208204882935862) (lf 135252212498582) (lf 135252212498582)) (node (lf 990909030104334484) (lf 7305631303900850290696) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 811091) (lf 909820589123387434) (lf 811091) (lf 811091))) (node (node (lf 121506840682637) (lf 1080990361923141643) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042054213) (lf 918839883811356736) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321749) (lf 7674539165976971395084) (lf 6510321749) (lf 6510321749)) (lf 3293453)))) (node (node (node (node (lf 286731) (lf 3195163) (lf 286731) (lf 286731)) (node (lf 14966595743) (lf 9150404799263056248856) (lf 14966595743) (lf 14966595743)) (node (lf 98530627489893313900199942) (lf 8855419045659984740416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690034719) (lf 891789697939456012) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 112710479126669) (lf 3178833) (lf 112710479126669) (lf 112710479126669)) (node (lf 2617548809) (lf 8043645193033766928412) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921925) (lf 8486466160781729382484) (lf 44535388921925) (lf 44535388921925)) (node (lf 127008828350631) (lf 828752501456273430) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10182728842672787832836) (lf 3391869) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16040468655) (lf 8634031084182186917932) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579145) (lf 1117019159478976612) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906480301) (lf 999887084515213344) (lf 15906480301) (lf 15906480301))) (node (node (lf 720660063086346376) (lf 963880280480464968) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550750362) (lf 1035927976699265078) (lf 12550750362) (lf 12550750362)) (node (lf 53332287348821) (lf 936849886690279432) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 936857586492899398) (lf 2023655) (lf 2023655)))) (node (node (node (lf 873787397950718084) (lf 3227943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677910169) (lf 8265096191712208519192) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486466157489704943750) (lf 8855355999663247949896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 122610245099679) (lf 828750302298767380) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1302673) (lf 3359067) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 8855392004271011168284) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323589) (lf 1080980466318475348) (lf 130306155323589) (lf 130306155323589)) (node (lf 925799) (lf 8781442895090918227990) (lf 925799) (lf 925799))) (node (node (lf 7822122132367603810436) (lf 1008889888475185176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607917) (lf 1035922479141126188) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 5903588682303826657288) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 8191102056431446442020) (lf 16040943791) (lf 16040943791))) (node (node (lf 102815008776339) (lf 981901276059746388) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356162593) (lf 8043699252721969889338) (lf 35738356162593) (lf 35738356162593)) (node (lf 66526963769417) (lf 5682263784414951669772) (lf 66526963769417) (lf 66526963769417)) (node (lf 958525) (lf 8781587036667273412678) (lf 958525) (lf 958525)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624773776) (lf 8486511163792654336024) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166948361) (lf 7896161338824648720460) (lf 48933166948361) (lf 48933166948361)) (node (lf 123710025212113) (lf 101165002588180) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 3288473609) (lf 3391845) (lf 3288473609) (lf 3288473609)) (node (lf 33538124898317) (lf 1116978477548732444) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449747535) (lf 1080981565830103126) (lf 7449747535) (lf 7449747535)) (node (lf 61030076801099) (lf 8191246163922941165590) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 6715326495144419672198) (lf 1116978478555529244) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 9150449851752004452406) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 6493929528659879837704) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990128) (lf 101166210547750) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 33537319477269) (lf 123154362826848) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624713411) (lf 1053944574500438074) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066907) (lf 5903633720499123699724) (lf 122610245066907) (lf 122610245066907)) (lf 3482023))) (node (node (node (lf 684626317392527492) (lf 3522881) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611185315) (lf 8633850931400998748188) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 1008918473428697164) (lf 1663051) (lf 1663051)) (node (lf 15772442819) (lf 828747003898052630) (lf 15772442819) (lf 15772442819))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907620) (lf 9150449846254446313516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 8634112174264247173210) (lf 16040845519) (lf 16040845519)) (node (lf 1941613) (lf 6493992592248802672672) (lf 1941613) (lf 1941613))) (node (node (lf 10330320810210796666888) (lf 918836587625283642) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115288719513) (lf 9150539923744552026166) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232775720983) (lf 7305649318299359805448) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 101166881636400) (lf 2023635) (lf 2023635))) (node (node (lf 990879889489084556) (lf 1117024658043895920) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111478853827) (lf 7896161332227578953792) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241820701) (lf 7305631306099873546252) (lf 6241820701) (lf 6241820701)) (lf 3260687)))) (node (node (node (node (lf 548899) (lf 3326235) (lf 548899) (lf 548899)) (node (lf 999887088878043286) (lf 8043645190834743672856) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 98531217821735768159698950) (lf 8855446067257749012544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12913153249393756520526) (lf 5903633724897170210836) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 112711552966797) (lf 3293521) (lf 112711552966797) (lf 112711552966797)) (node (lf 319497) (lf 9150449837458353291292) (lf 319497) (lf 319497)) (node (lf 42336231399437) (lf 8265123246295321624660) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 828753600967917590) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10537312403) (lf 3506557) (lf 10537312403) (lf 10537312403)) (node (lf 1450033) (lf 963864884968865836) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 9150639029324633423974) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503521126143398363182) (lf 8781541979780278698016) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 828750302635262088) (lf 109960223293512) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4094124061) (lf 8634112154473037873206) (lf 4094124061) (lf 4094124061)) (node (lf 53332287348809) (lf 74772696776712) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 936857579513495614) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893785) (lf 8855392002071987912728) (lf 106113677893785) (lf 106113677893785)) (node (lf 4899528773) (lf 8486457146985404858440) (lf 4899528773) (lf 4899528773)) (node (lf 14967038111) (lf 7674566191972782178324) (lf 14967038111) (lf 14967038111))) (node (node (lf 1433735) (lf 3490139) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 8265123215508996046876) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793800333) (lf 9150639019429028773972) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121098341) (lf 936849887629803542) (lf 8121098341) (lf 8121098341))) (node (node (lf 84022336846697872777953286) (lf 1035911484024225803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080969475564880044) (lf 9150620983040286703660) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150867) (lf 7305541231908302716936) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 101166076330020) (lf 1974385) (lf 1974385))) (node (node (lf 837756402579759250) (lf 1035944469373550603) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1441187619047604256) (lf 954865382295502906) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 103972048137830297584074776) (lf 6272559594774731063308) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020074998952721350716) (lf 999913472794493008) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 188423) (lf 3440955) (lf 188423) (lf 188423)) (node (lf 2617548835) (lf 1053925882802765848) (lf 2617548835) (lf 2617548835)) (node (lf 5436416009) (lf 8486457149184428113996) (lf 5436416009) (lf 5436416009)) (node (lf 123709958095056) (lf 882786896731209748) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5436219409) (lf 3539301) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238057828838834188) (lf 7527091331768779194412) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6375989319) (lf 8855491115348650704982) (lf 6375989319) (lf 6375989319)) (node (lf 109412288176133265261412394) (lf 8781587010278994346006) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7896026205551422750854) (lf 1116987274648551468) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7896125297933001785398) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 8191029983444245594120) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958563) (lf 909818390100131878) (lf 958563) (lf 958563))) (node (node (lf 88521223397525) (lf 1117015861950873696) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 9150620990736868098106) (lf 14161600707) (lf 14161600707)) (node (lf 999920078253867162) (lf 828744804203675660) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178761))) (node (node (node (lf 900803498022609030) (lf 3211591) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 6912598055) (lf 819740900799725596) (lf 6912598055) (lf 6912598055)) (node (lf 99740291233317385788735498) (lf 1035940071327170636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6778806341) (lf 693636811892932630) (lf 6778806341) (lf 6778806341))) (node (node (lf 10134659219) (lf 3506547) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 8043699245025388494892) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 9150666044325327929434) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315742765) (lf 747685504979615776) (lf 7315742765) (lf 7315742765))) (node (node (lf 10330573015638421438472) (lf 1035930175722176523) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16711622809) (lf 8486466144289054965814) (lf 16711622809) (lf 16711622809)) (node (lf 103367511405016791359471638) (lf 6494001586253917896712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958565) (lf 999895880608235568) (lf 958565) (lf 958565))) (node (node (lf 2214846491) (lf 8855139800492854706200) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 8486457142587358347328) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853197) (lf 7453232280287582666764) (lf 14832853197) (lf 14832853197)) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 1335429) (lf 1335429)) (node (lf 53330676293661) (lf 7822320290746845429784) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 1080969471202197568) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025195735) (lf 675621312126959636) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 918828892453732493) (lf 3424597) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 401417) (lf 8043699236229295472668) (lf 401417) (lf 401417)) (node (lf 100344827939109294114947084) (lf 9150566961834990714964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1108012517094375590) (lf 7453250300183650320406) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117108525703317) (lf 702645113813434392) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 981879283478380588) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 720652914045222924) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192090831) (lf 8781587015776552484896) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 85232590831888008332066826) (lf 954875280248963148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 9150639002936354357302) (lf 35738356244535) (lf 35738356244535)) (node (lf 48934106505241) (lf 7674737322161552801800) (lf 48934106505241) (lf 48934106505241)) (node (lf 2040054) (lf 1071971067906097214) (lf 2040054) (lf 2040054)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454621) (lf 963853889852588056) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453641) (lf 9150593976835685220424) (lf 44535120453641) (lf 44535120453641)) (node (lf 53332690018337) (lf 747678907909849108) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695919) (lf 3342687) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 1008892085149630492) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8707800064226900869260) (lf 8486484176279750525014) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 991333) (lf 909809593067487254) (lf 991333) (lf 991333))) (node (node (lf 84023517546408279781031942) (lf 900805696441352220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080969475564863632) (lf 837769592960401462) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698602707) (lf 6493920521460625080328) (lf 14698602707) (lf 14698602707)) (node (lf 7584194641) (lf 936838888352776228) (lf 7584194641) (lf 7584194641))) (node (node (lf 981886983952621714) (lf 1035945571099918422) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953518240) (lf 8855401027962940342330) (lf 12953518240) (lf 12953518240)) (node (lf 104576584825608357357961242) (lf 7231790286609372577804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16510730462))) (node (node (node (lf 1237127) (lf 3162431) (lf 1237127) (lf 1237127)) (node (lf 11476967587) (lf 8855491081263790243864) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 8855401037858544992332) (lf 114912455614601) (lf 114912455614601)) (node (lf 123709823778976) (lf 8781541973183208931348) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 14026940557) (lf 3457387) (lf 14026940557) (lf 14026940557)) (node (lf 130304007577771) (lf 8633895976193365557292) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 8486511200076538052698) (lf 14027448519) (lf 14027448519)) (node (lf 131407411962027) (lf 7674566195271317061658) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 48929945346069) (lf 963870384875814966) (lf 48929945346069) (lf 48929945346069)) (node (lf 101167352037526) (lf 8633995060882726027318) (lf 101167352037526) (lf 101167352037526)) (node (lf 121510330671253) (lf 6051252706886319079432) (lf 121510330671253) (lf 121510330671253)) (node (lf 974947) (lf 792726998811541546) (lf 974947) (lf 974947))) (node (node (lf 121506572230805) (lf 131950455947364) (lf 121506572230805) (lf 121506572230805)) (node (lf 8338874188302428700867) (lf 7822338327135587500096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321755) (lf 7674521151578461880332) (lf 6510321755) (lf 6510321755)) (lf 3178765))) (node (node (node (lf 614411) (lf 3342663) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 7527109337371195686940) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314784459) (lf 8634112166567665778764) (lf 129207314784459) (lf 129207314784459)) (node (lf 107598678076771388835266596) (lf 720658407912374294) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 8633995055385167888428) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298454544) (lf 1117015860944076896) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315693645) (lf 7305703374689027883040) (lf 7315693645) (lf 7315693645))) (node (node (lf 88520954929289) (lf 1035933476472012864) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064422427) (lf 8265123229802647207990) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804653068487) (lf 747672310840082440) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 909823887658270768) (lf 8121147479) (lf 8121147479))) (node (node (lf 2080595991) (lf 8264916047727113371672) (lf 2080595991) (lf 2080595991)) (node (lf 918844288368394372) (lf 8043744292016778559552) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101304989) (lf 828759097855049740) (lf 15101304989) (lf 15101304989)) (lf 3227927))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 819738701776470040) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 9150548936441364922432) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826911) (lf 936825693676224524) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981531652230) (lf 9150422815860589019164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053962173263995074) (lf 8043744303011894837332) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61029808136231) (lf 8191075027137100775446) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449600047) (lf 8265096202707324796972) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 9150666047623862812768) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906726061) (lf 101165807894560) (lf 15906726061) (lf 15906726061))) (node (node (lf 101715094446217) (lf 1116998269764829248) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178115550791936065562) (lf 1008906378800791606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1108003719927611542) (lf 101164197068808) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2040055) (lf 12348751934) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335443) (lf 3244321) (lf 1335443) (lf 1335443)) (node (lf 88521357631641) (lf 9150503878454858579992) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486430125394151096454) (lf 9150666030031676768320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101321423) (lf 693635710636474388) (lf 15101321423) (lf 15101321423))) (node (node (lf 647199) (lf 3424599) (lf 647199) (lf 647199)) (node (lf 90068884532267569981440010) (lf 8043735265026314502172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 9150593983432754987092) (lf 121509793849541) (lf 121509793849541)) (node (lf 6913040457) (lf 7674638250666331865110) (lf 6913040457) (lf 6913040457))) (node (node (lf 117108525670533) (lf 954846692946640920) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849709) (lf 8634085127377715462188) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906933904) (lf 87969185333280) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194287) (lf 7453232293481722200100) (lf 16175194287) (lf 16175194287))) (node (node (lf 102814874558611) (lf 1053954472051294284) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893667069982) (lf 8855301948771138011194) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426865737) (lf 8191291192222633558024) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007707) (lf 909835982286176326) (lf 1007707) (lf 1007707)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 11074117765) (lf 11074117765)) (node (lf 7084274890716363292816) (lf 981868288362102808) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5436416069) (lf 8855491107652069310536) (lf 5436416069) (lf 5436416069)) (node (lf 12986944728738600517664) (lf 792714904183635988) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 3288473613) (lf 3514795) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 1035913683048103964) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8855446079352376918102) (lf 5436465227) (lf 5436465227)) (node (lf 991305) (lf 7674728322658879438870) (lf 991305) (lf 991305))) (node (node (lf 100615985488019) (lf 1035913685262712860) (lf 100615985488019) (lf 100615985488019)) (node (lf 1343636) (lf 8043645207327418089526) (lf 1343636) (lf 1343636)) (node (lf 8043744303020015894674) (lf 666607517547266056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507191877809) (lf 101166210334758) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15944730714125) (lf 1035947767908483083) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1008908577824047162) (lf 5033730115) (lf 5033730115)) (node (lf 122610379350171) (lf 8191020978444014092300) (lf 122610379350171) (lf 122610379350171)) (lf 3195139))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1017906985415508131) (lf 7527046286976412385308) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 110514207752328) (lf 8634058123372137234508) (lf 110514207752328) (lf 110514207752328)) (node (lf 15772475619) (lf 5903651740395191353366) (lf 15772475619) (lf 15772475619))) (node (node (lf 14027071633) (lf 3309935) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577741) (lf 9150422824656682041388) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1053962166686482522) (lf 16040714443) (lf 16040714443)) (node (lf 1071986469458493610) (lf 891797394520850458) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 48930482233365) (lf 1053942377423388726) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526455) (lf 954863183272247350) (lf 12953526455) (lf 12953526455)) (node (lf 120960574849172) (lf 720650713075810312) (lf 120960574849172) (lf 120960574849172)) (node (lf 811059) (lf 8781587021274110623786) (lf 811059) (lf 811059))) (node (node (lf 121506572181645) (lf 1117019160485757030) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 8486421113790339317824) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321741) (lf 693631314334793740) (lf 6510321741) (lf 6510321741)) (lf 3162383)))) (node (node (node (node (lf 548875) (lf 3244315) (lf 548875) (lf 548875)) (node (lf 10671579287) (lf 9150422813661565763608) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 9150566950839874437184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690001999) (lf 8781541968785162420236) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 112711552868493) (lf 3211601) (lf 112711552868493) (lf 112711552868493)) (node (lf 319525) (lf 864776897073512476) (lf 319525) (lf 319525)) (node (lf 59928820162635) (lf 8634040113371674230868) (lf 59928820162635) (lf 59928820162635)) (node (lf 135805726941383) (lf 738672808166719510) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 1080992560946430052) (lf 114912724066449) (lf 114912724066449)) (node (lf 1080994218401956012) (lf 7453376406470775062560) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 828750302635278484) (lf 981894678989979720) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550750362) (lf 1053942375477182518) (lf 12550750362) (lf 12550750362)) (node (lf 48934106603593) (lf 101164197281800) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023639) (lf 108863999901766) (lf 2023639) (lf 2023639)))) (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 954846690597830680) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 14967070927) (lf 720657308400746516) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433745) (lf 3391835) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 9150539909450900865052) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 1117009263874310228) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121016393) (lf 101165136592918) (lf 8121016393) (lf 8121016393))) (node (node (lf 1237015) (lf 83571944226840) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 1053936877919043628) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 6124949611188743929864) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 765702102512386084) (lf 16040911055) (lf 16040911055))) (node (node (lf 120407194820755) (lf 1008922873824018516) (lf 120407194820755) (lf 120407194820755)) (node (lf 1441187619047702576) (lf 918836585276473402) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332287234073) (lf 5903624713299868942348) (lf 53332287234073) (lf 53332287234073)) (node (lf 893021) (lf 999907975236354118) (lf 893021) (lf 893021)))) (node (node (node (lf 13221798021) (lf 3522871) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624741008) (lf 8855446045267516456984) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4899512329) (lf 8043735291414593568844) (lf 4899512329) (lf 4899512329)) (node (lf 123710025212065) (lf 936830091722735636) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5435957257) (lf 3424613) (lf 5435957257) (lf 5435957257)) (node (lf 33538124849165) (lf 9150620974244193681436) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302214727) (lf 1117010363385938006) (lf 5302214727) (lf 5302214727)) (node (lf 61030076604459) (lf 7674755344256643710998) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7895918115861830975622) (lf 819749699241558060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503578662) (lf 8265042165009354391606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632900) (lf 828744803935240200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919390896) (lf 882796792335859750) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85837127663781805736280084) (lf 1035951068658057312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161584323) (lf 1080966172667314234) (lf 14161584323) (lf 14161584323)) (node (lf 122610245001371) (lf 6051207673089068548108) (lf 122610245001371) (lf 122610245001371)) (lf 3514795))) (node (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185285) (lf 9150359765465805717532) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 8486511192379956658252) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772442787) (lf 693636810148102166) (lf 15772442787) (lf 15772442787))) (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 9150485875051465343020) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712209) (lf 9150621008329054142554) (lf 1712209) (lf 1712209)) (node (lf 7584194667) (lf 738678305724858400) (lf 7584194667) (lf 7584194667))) (node (node (lf 10330573015638421454868) (lf 954865384644313146) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136901614297241) (lf 8043744286519220420662) (lf 136901614297241) (lf 136901614297241)) (node (lf 48934106488855) (lf 7674584199774221926408) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 891809487940730928) (lf 1859795) (lf 1859795))) (node (node (lf 990878240020267148) (lf 7895909108658213191704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 8043735284817523802176) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241755165) (lf 7674566187574735667212) (lf 6241755165) (lf 6241755165)) (lf 3293455)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 864774698050256920) (lf 1318945) (lf 1318945)) (node (lf 113812943986883) (lf 9150593972437638709312) (lf 113812943986883) (lf 113812943986883)) (node (lf 105784551419033653416149022) (lf 6124994653782087483412) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 774704907479523460) (lf 3342673) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288637449) (lf 8265042150715703230492) (lf 3288637449) (lf 3288637449)) (node (lf 59928820162629) (lf 981901273710936148) (lf 59928820162629) (lf 59928820162629)) (node (lf 1108016365720846534) (lf 747680007421476886) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 117108525670547) (lf 3539325) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477615) (lf 8855401020266358947884) (lf 4362477615) (lf 4362477615)) (node (lf 132506252353737) (lf 9150666050922397696102) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503516619794991923246) (lf 7674755349754201849888) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269787) (lf 1035937874518523976) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 8855473083357955145782) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769431) (lf 7305793433487435923464) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 111056580591678) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938201) (lf 9150539907251877609496) (lf 123705863938201) (lf 123705863938201)) (node (lf 40136939708425) (lf 9150539933640156676168) (lf 40136939708425) (lf 40136939708425)) (node (lf 8265145767599913156766) (lf 720657310145576980) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1695879) (lf 3162463) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 981870487385358364) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886822541) (lf 9150666041026793046100) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584129097) (lf 101165136805910) (lf 7584129097) (lf 7584129097))) (node (node (lf 84023517438318590189256710) (lf 1080947482513244184) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961229026328720) (lf 8855491092258906521644) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698586323) (lf 630578720528236552) (lf 14698586323) (lf 14698586323)) (node (lf 7584211025) (lf 882795692824231972) (lf 7584211025) (lf 7584211025))) (node (node (lf 981871590655615122) (lf 1117009264881107028) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1441187618913386528) (lf 8486457139288823463994) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1794139) (lf 6493920523659648335884) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 1071971067906162768) (lf 1941725) (lf 1941725)))) (node (node (node (lf 319495) (lf 3473723) (lf 319495) (lf 319495)) (node (lf 2885984291) (lf 1080947480969642008) (lf 2885984291) (lf 2885984291)) (node (lf 5973286921) (lf 9150539935839179931724) (lf 5973286921) (lf 5973286921)) (node (lf 123709958095008) (lf 7453376399873705295892) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 9731940489) (lf 3359083) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238059478307602444) (lf 7822239236948668891180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449731143) (lf 9150639020528540401750) (lf 7449731143) (lf 7449731143)) (node (lf 109412288167125515646877738) (lf 999881586957287446) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1253401) (lf 900819990092513334) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 8043699250522946633782) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 5903651732698609958920) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958547) (lf 936839987864404006) (lf 958547) (lf 958547))) (node (node (lf 88521223397517) (lf 126452897726564) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 9150639005135377612858) (lf 15235342531) (lf 15235342531)) (node (lf 999920078253801626) (lf 675616914080448524) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227913))) (node (node (node (lf 106507) (lf 3227975) (lf 106507) (lf 106507)) (node (lf 6912663591) (lf 8633895967397272535068) (lf 6912663591) (lf 6912663591)) (node (lf 113813212455107) (lf 1053954470105088076) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930162520133) (lf 6272613643467817746454) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 8265060173910305767468) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 1035951066443448416) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194661) (lf 828755800662294560) (lf 7584194661) (lf 7584194661))) (node (node (lf 88520954929301) (lf 1116994971229945914) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184537) (lf 8634040096878999814198) (lf 136902151184537) (lf 136902151184537)) (node (lf 122609976631495) (lf 828753600028393480) (lf 122609976631495) (lf 122609976631495)) (node (lf 958549) (lf 7674737344151785357360) (lf 958549) (lf 958549))) (node (node (lf 2214846487) (lf 9150287705672744402968) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 8634031095177303195712) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853149) (lf 747674509863337996) (lf 14832853149) (lf 14832853149)) (lf 3227925)))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 7896107267041817853976) (lf 53330676293657) (lf 53330676293657)) (node (lf 127008023060679) (lf 1116998268758032448) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025195727) (lf 7453160227091591118868) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 918828892453707908) (lf 3473749) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 1008922871475208276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1108016365720617126) (lf 765694405930991638) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10268876933) (lf 819738704125280280) (lf 10268876933) (lf 10268876933)) (node (lf 4362477585) (lf 8855419034664868462636) (lf 4362477585) (lf 4362477585)) (node (lf 8855446076609906966728) (lf 720652914447876108) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192090799) (lf 1071944679627096096) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85232590957989897410068490) (lf 963882479503720524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 9150666024534118629430) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526426882073) (lf 891787498916200456) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712122552) (lf 122052099637310) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 10000343173) (lf 3522861) (lf 10000343173) (lf 10000343173)) (node (lf 106113677861009) (lf 8486466127796380549144) (lf 106113677861009) (lf 106113677861009)) (node (lf 5973286983) (lf 1035937872303915080) (lf 5973286983) (lf 5973286983)) (node (lf 53332689952801) (lf 7674611227969055965204) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 927837191354318982) (lf 3375457) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944578930204834) (lf 8486511165991677591580) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898132620) (lf 8855419057754612645974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 827465) (lf 936831191234363414) (lf 827465) (lf 827465))) (node (node (lf 87421443301523) (lf 954848891969896476) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959873587) (lf 8633913996089433210934) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 828743704423596040) (lf 14430134467) (lf 14430134467)) (node (lf 7583965233) (lf 7453250308979743342630) (lf 7583965233) (lf 7583965233))) (node (node (lf 1286173) (lf 1035945568885194763) (lf 1286173) (lf 1286173)) (node (lf 12953452704) (lf 9150548933142830039098) (lf 12953452704) (lf 12953452704)) (node (lf 104576584825608357357895706) (lf 7305577262904345001996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2015470))) (node (node (node (lf 1368199) (lf 3277119) (lf 1368199) (lf 1368199)) (node (lf 15235063971) (lf 9150638986443679940632) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 9150548943038434689100) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859683) (lf 7674755343157132083220) (lf 1859683) (lf 1859683))) (node (node (lf 10805715081) (lf 3506539) (lf 10805715081) (lf 10805715081)) (node (lf 95119232770189) (lf 9150404810258172526636) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 8634085152666482901082) (lf 14966989007) (lf 14966989007)) (node (lf 131407411765419) (lf 720660608680460314) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 18143619768329) (lf 981884783385329718) (lf 18143619768329) (lf 18143619768329)) (node (lf 135252279746726) (lf 9150503894947532996662) (lf 135252279746726) (lf 135252279746726)) (node (lf 120960574963908) (lf 6125039683181291503624) (lf 120960574963908) (lf 120960574963908)) (node (lf 974931) (lf 909828291207708714) (lf 974931) (lf 974931))) (node (node (lf 121506572230797) (lf 131948912345099) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 7896125303430559924288) (lf 1613893) (lf 1613893)) (node (lf 6241869909) (lf 675616915825278988) (lf 6241869909) (lf 6241869909)) (lf 3195149))) (node (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 7822257242551085383708) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768067) (lf 9150621000632472748108) (lf 129207314768067) (lf 129207314768067)) (node (lf 1892455) (lf 7305631311597431685142) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 8855355984270085161004) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461164236816) (lf 8634112177562782056544) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315693613) (lf 7674638256163890004000) (lf 7315693613) (lf 7315693613))) (node (node (lf 101715631349911) (lf 1035933474257109003) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638576050203) (lf 981884781036519478) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976533143) (lf 8191102041038283653128) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 936845485422542896) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112411) (lf 774702705502683160) (lf 4228112411) (lf 4228112411)) (node (lf 954873085387358340) (lf 8265105220901695832128) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14832804045) (lf 7305703363693911605260) (lf 14832804045) (lf 14832804045)) (lf 3277079))))) (node (node (node (node (node (lf 548869) (lf 3490073) (lf 548869) (lf 548869)) (node (lf 10805829787) (lf 8486322012608304431128) (lf 10805829787) (lf 10805829787)) (node (lf 56630151028807) (lf 8265123235300205346880) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332690034775) (lf 76971720032268) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000834017453136398098442) (lf 3490125) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8486322024707295297670) (lf 7527136358968959959068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 8265105231896812109908) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407143526599) (lf 6125057705276382412822) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 954857685714108460) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595529) (lf 1053968763756265572) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177933) (lf 936836688792502304) (lf 16175177933) (lf 16175177933))) (node (node (lf 101715631349897) (lf 918844284206678088) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532074) (lf 8486511180285328752694) (lf 1532074) (lf 1532074)) (node (lf 1108007568553853078) (lf 882806691161735176) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130791) (lf 891820490707484740) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 106113677910173) (lf 7896161310237346398232) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486466154191170060422) (lf 8265060189303468556360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321375) (lf 7674539170375017906196) (lf 15101321375) (lf 15101321375))) (node (node (lf 81605370723245044590002182) (lf 3490135) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082665643) (lf 8265096193911231774748) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 1035944469373681748) (lf 112713566560397) (lf 112713566560397)) (node (lf 843877) (lf 792716003695263766) (lf 843877) (lf 843877))) (node (node (lf 14295474325) (lf 963853892201398296) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607919) (lf 8855446056262632734764) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855446076609772716176) (lf 5460866824533992112136) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040943847) (lf 7674593222366639472676) (lf 16040943847) (lf 16040943847))) (node (node (lf 120407060603027) (lf 1117004866834595916) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 9150449853951027707962) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 48933972287513) (lf 999873890375893000) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007675) (lf 8781560015069509140550) (lf 1007675) (lf 1007675)))) (node (node (node (lf 13221601413) (lf 3408183) (lf 13221601413) (lf 13221601413)) (node (lf 8264866511433774596240) (lf 9150566928849641881624) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535120437257) (lf 9150639012831959007304) (lf 44535120437257) (lf 44535120437257)) (node (lf 12986944728738600452128) (lf 8781442893991406600212) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 5435957261) (lf 3539297) (lf 5435957261) (lf 5435957261)) (node (lf 33538124898341) (lf 1053928081826021404) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465223) (lf 9150593984532266614870) (lf 5436465223) (lf 5436465223)) (node (lf 1925227) (lf 882787996242837526) (lf 1925227) (lf 1925227))) (node (node (lf 118209782145171) (lf 1035913683047514123) (lf 118209782145171) (lf 118209782145171)) (node (lf 12349374612) (lf 864791190724673590) (lf 12349374612) (lf 12349374612)) (node (lf 1744981) (lf 6051207670890045292552) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 891813892429758502) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537051025429) (lf 1080983766396960858) (lf 33537051025429) (lf 33537051025429)) (node (lf 5033746499) (lf 9150593969139103825978) (lf 5033746499) (lf 5033746499)) (node (lf 121510733373595) (lf 8781316788803793485836) (lf 121510733373595) (lf 121510733373595)) (lf 3227907))) (node (node (node (lf 110511187370117) (lf 3440961) (lf 110511187370117) (lf 110511187370117)) (node (lf 1351717) (lf 8043555121041219354652) (lf 1351717) (lf 1351717)) (node (lf 114362699792520) (lf 8855419052257054507084) (lf 114362699792520) (lf 114362699792520)) (node (lf 15504007363) (lf 6272586621870053474326) (lf 15504007363) (lf 15504007363))) (node (node (lf 14027202705) (lf 3342703) (lf 14027202705) (lf 14027202705)) (node (lf 130303739076749) (lf 864785693166534700) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1080983764853358682) (lf 14966972615) (lf 14966972615)) (node (lf 1062978719843958954) (lf 909811793030365210) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 48929945329673) (lf 1080963975187660854) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 8486457137089800208438) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 6125057697579801018376) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 891813893100847152) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 720662262378037388) (lf 1117019159478976523) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681079912863791333380) (lf 8855355995265201438784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321693) (lf 828750301761896460) (lf 6510321693) (lf 6510321693)) (lf 3211535)))) (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 7822284261949826400280) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 1008911876358930496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690001951) (lf 8781587004781436207116) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 112710479093893) (lf 3244369) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288653833) (lf 8486367050803601473564) (lf 3288653833) (lf 3288653833)) (node (lf 44535388921869) (lf 8855401042256591503444) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 6272640665065582018582) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 86321931657363) (lf 3441021) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 8043744281021662281772) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 1117021358502264932) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 7674737335355692335136) (lf 1957999) (lf 1957999))) (node (node (lf 828746454143238280) (lf 1008916276754251848) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575931) (lf 1080963973644058678) (lf 4362575931) (lf 4362575931)) (node (lf 66526426882133) (lf 999900281473581064) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023607) (lf 111063023157322) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454623) (lf 8486457120597125791768) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453701) (lf 7896161336625625464904) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967070879) (lf 7305631310497920057364) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695889) (lf 3440987) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 8855401011470265925660) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301325) (lf 8634112170965712289876) (lf 121510062301325) (lf 121510062301325)) (node (lf 991335) (lf 891813891356016662) (lf 991335) (lf 991335))) (node (node (lf 30238650343447) (lf 83569594793995) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607889) (lf 1080958476085919788) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 6493884492663606050824) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 7305703376888051138596) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073901723) (lf 116557293060180) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441187619047702560) (lf 8486421110491804434490) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 66526963769369) (lf 6051198665889813790732) (lf 66526963769369) (lf 66526963769369)) (node (lf 892989) (lf 8781587038866296668234) (lf 892989) (lf 892989)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 8265006124671490523280) (lf 9150593950447406153752) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5973352521) (lf 8265096220299510841420) (lf 5973352521) (lf 5973352521)) (node (lf 123710025113761) (lf 81369766543380) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288604689) (lf 3457381) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 9150638988642703196188) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6375989323) (lf 8855473100950141190230) (lf 6375989323) (lf 6375989323)) (node (lf 109412288176133265261609034) (lf 909809594007109654) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7896026202252887867526) (lf 900814492534374444) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578646) (lf 8633977046484216512566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632852) (lf 7305586267904576503816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124760752) (lf 7674737338654227218470) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85837127663781805736280076) (lf 1035951066443415563) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235326147) (lf 1116994970223149114) (lf 15235326147) (lf 15235326147)) (node (lf 120410684874907) (lf 6124994649384040972300) (lf 120410684874907) (lf 120410684874907)) (lf 3547567))) (node (node (node (lf 900799099506311300) (lf 3227973) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 94569074278532) (lf 7527091322972686172188) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 8634085144969901506636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1053968771877191842) (lf 7453178242589612261398) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 7822338316140471222316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 8855491117547673960538) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315742821) (lf 6494001599448057430048) (lf 7315742821) (lf 7315742821))) (node (node (lf 10330573011789929414664) (lf 963872583899070522) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 8265105215404137693238) (lf 12953526425) (lf 12953526425)) (node (lf 52232641372183) (lf 738665111585325064) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510632146) (lf 936845484885524528) (lf 16510632146) (lf 16510632146))) (node (node (lf 990879889489035404) (lf 702645111464624152) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747322053) (lf 8265096213702441074752) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305051) (lf 720652912099065868) (lf 15101305051) (lf 15101305051)) (lf 3326223)))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 8855301930079440338968) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007083520195) (lf 1035933474257403968) (lf 127007083520195) (lf 127007083520195)) (node (lf 12913153249393488019486) (lf 6493929535256949604372) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 918820095555379332) (lf 3375445) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 401445) (lf 7822338307344378200092) (lf 401445) (lf 401445)) (node (lf 44535388872717) (lf 8634058127770183745620) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846502) (lf 8191102048734865047574) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14295408787) (lf 3383707) (lf 14295408787) (lf 14295408787)) (node (lf 4362477613) (lf 9150548925446248644652) (lf 4362477613) (lf 4362477613)) (node (lf 123709085524113) (lf 9150666053121420951658) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192090855) (lf 909815091565248544) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 50031738724379) (lf 1080973870792310856) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575901) (lf 9150620988537844842550) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348761) (lf 7674728314962298044424) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 114355115524158) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893777) (lf 8043744270026546003992) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852103) (lf 8265105225299742343240) (lf 48933703852103) (lf 48933703852103)) (node (lf 1843297) (lf 6494001592850987663380) (lf 1843297) (lf 1843297))) (node (node (lf 1433759) (lf 3277151) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 8855419025868775440412) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8707854109071898132676) (lf 8265123247394833252438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 925797) (lf 999900282413105174) (lf 925797) (lf 925797))) (node (node (lf 84023517546404981246148614) (lf 1116976279532273688) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8855301943827497320592) (lf 9150638997438796218412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916739) (lf 5534689829625983565832) (lf 14295916739) (lf 14295916739)) (node (lf 7584210993) (lf 7674737337554715590692) (lf 7584210993) (lf 7584210993))) (node (node (lf 981886983952629915) (lf 981902375571374166) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115288670369) (lf 9150539925943575281722) (lf 106115288670369) (lf 106115288670369)) (node (lf 52232909840411) (lf 828743704692031500) (lf 52232909840411) (lf 52232909840411)) (node (lf 1933532) (lf 8781650092559614853200) (lf 1933532) (lf 1933532)))) (node (node (node (lf 581639) (lf 3506491) (lf 581639) (lf 581639)) (node (lf 2886000675) (lf 1116976278525476888) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 8265105227498765598796) (lf 114912455614661) (lf 114912455614661)) (node (lf 1013431976714698912) (lf 7674737328758622568468) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10805715085) (lf 3391851) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 8043600165833586163756) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 9150666042126304673878) (lf 7449862223) (lf 7449862223)) (node (lf 131407546245291) (lf 828750302701420570) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 18143619768341) (lf 918834388602028086) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669463) (lf 918834386253217846) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330785941) (lf 7305604282303086018568) (lf 121510330785941) (lf 121510330785941)) (node (lf 958515) (lf 999890383050309670) (lf 958515) (lf 958515))) (node (node (lf 121506840682651) (lf 126450683117579) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161633475) (lf 9150666026733141884986) (lf 14161633475) (lf 14161633475)) (node (lf 990912328639266970) (lf 7231799293808627335180) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260681))) (node (node (node (lf 221195) (lf 3260743) (lf 221195) (lf 221195)) (node (lf 30239724199971) (lf 9150404801462079504412) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410282221763) (lf 1080976068271964236) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693637) (lf 6493974572352735019030) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 918828888695078956) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 1053965465221365856) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194637) (lf 7674611234566125731872) (lf 7584194637) (lf 7584194637))) (node (node (lf 84122774184073) (lf 963875882433953856) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116998273120780440) (lf 8855401025763917086774) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122609976631447) (lf 7305658325498614562824) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 891809489148756016) (lf 2023543) (lf 2023543))) (node (node (lf 4228128799) (lf 7822194189957278826520) (lf 4228128799) (lf 4228128799)) (node (lf 954875284611965122) (lf 8855392024062220468288) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15101305045) (lf 828755799320117260) (lf 15101305045) (lf 15101305045)) (lf 3162391)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 87045020344130017658339344) (lf 8265042148516679974936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127008023044291) (lf 9150620994035402981440) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321435) (lf 7674521155976508391444) (lf 15101321435) (lf 15101321435))) (node (node (lf 253969) (lf 3490133) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 918820092602056732) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 8486511196778003169364) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870067985174806694) (lf 828759098526138390) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108257235077) (lf 837753102634795032) (lf 117108257235077) (lf 117108257235077)) (node (lf 7583834161) (lf 9150566939844758159404) (lf 7583834161) (lf 7583834161)) (node (lf 8265082710607389065360) (lf 909811794976522266) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194343) (lf 6272640672762163413028) (lf 16175194343) (lf 16175194343))) (node (node (lf 87421711769747) (lf 112159246549068) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211743) (lf 7822284280641524072506) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332287332425) (lf 8191246156226359771144) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712122552) (lf 7674737355146901635140) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (node (lf 123705863905425) (lf 8855401009271242670104) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933166964745) (lf 1080973869248708680) (lf 48933166964745) (lf 48933166964745)) (node (lf 53332555735073) (lf 792714902438805524) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 8634085118581622439964) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8707854107422429315212) (lf 9150566962934502342742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121098313) (lf 82469278171158) (lf 8121098313) (lf 8121098313))) (node (node (lf 118207768879251) (lf 963856091224653852) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416491669) (lf 9150422830154240180278) (lf 12416491669) (lf 12416491669)) (node (lf 14430134419) (lf 7231790284410349322248) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510795824) (lf 828759099599880230) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18143888236565) (lf 1080981567373705302) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115221553312) (lf 981886980059775034) (lf 106115221553312) (lf 106115221553312)) (node (lf 104576584816600607743361050) (lf 7453151215494289850380) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2015454))) (node (node (node (lf 1630343) (lf 3309887) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 9150666008041444212760) (lf 11476983971) (lf 11476983971)) (node (lf 114362699792580) (lf 8265123241897275113548) (lf 114362699792580) (lf 114362699792580)) (node (lf 6913040483) (lf 909808494495481876) (lf 6913040483) (lf 6913040483))) (node (node (lf 11879456905) (lf 3539307) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125925) (lf 7084387488397454164012) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 8855446081551400173658) (lf 16040730831) (lf 16040730831)) (node (lf 129207851638955) (lf 7453232287984164061210) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 48930482233367) (lf 100064618643510) (lf 48930482233367) (lf 48930482233367)) (node (lf 135252279746710) (lf 7896161326730020814902) (lf 135252279746710) (lf 135252279746710)) (node (lf 120960574963860) (lf 6493974564656153624584) (lf 120960574963860) (lf 120960574963860)) (node (lf 974899) (lf 101166478983210) (lf 974899) (lf 974899))) (node (node (lf 88521223348365) (lf 136348502524004) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412161093) (lf 8043699256020504772672) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869901) (lf 693631312589963276) (lf 6241869901) (lf 6241869901)) (lf 3244301))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 42334217805837) (lf 42334217805837)) (node (lf 819750800901554310) (lf 8043618171436002656284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982156300482) (lf 8855491109851092566092) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7449927751) (lf 7453205264187376533526) (lf 7449927751) (lf 7449927751))) (node (node (lf 945840594210685075) (lf 3449251) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 8855473106447699329120) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315497005) (lf 792721501253402656) (lf 7315497005) (lf 7315497005))) (node (node (lf 101715094462601) (lf 1080969471201902599) (lf 101715094462601) (lf 101715094462601)) (node (lf 32439015923739) (lf 8486484158687564480566) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568553951430) (lf 828759097586614280) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798679) (lf 8781587024572645507120) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596059) (lf 9150359763266782461976) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 963875880085143616) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14832803997) (lf 7674638245168773726220) (lf 14832803997) (lf 14832803997)) (lf 3293463))))))
set_option maxRecDepth 524288 in
private def p34245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108e02f84228f0f1e1c3cd501187a240427fcc03f1ff13eee02e8fbaa20b209410f51038cd600aa41dc8eb1075440602d820902f6052a804c70b05d53f5e327900890bb176c7eb46118c2204ec3ff885f074d1846308885d074d10ae02f842aa1ff1c643e0485f9172217a758cf4906963ac2440c861110140a601f9028a1fb142c25b50fb81da055c09950f9804e0ffa87bc20f213543d612c826ea1e710742c247eb80b200fc03740a78fd6029a878c03f200543be07384db0179435e2958fd4a137039c3fdc4dd0179021684d80848fd3014405380510fd223dc3fd90d7026543b603c90a0a1d721c43e950e9a16e088a43ec90710f9439e18380bca1170cb405e4875814e422c09a47e5814e1f943f4890511ee1f4c43a8065000e102a872c05d061202f2870c1fd00ee4382871c0e30cb54386078834b2141437e0168084a1bb014421d840ca1b7222c27c47ef8fde029a86cc05102ba04d286bc34904fd435631e8ff4a1a71f94053485d90ba029a477c90d11de1d9a868c36706bd433e0288031089a0192866c63d09f521763f588e310b9432e846880c906b22e441a486f91ee21ba43dc86110f5432642f88b91021426e84d80a68fcf1f9c053508586fa029c84281989feb029c27d8ff50fc9431e1858748a18b219c1da50c380a20304040806521831f543ef42a186fa0a8285fc5db0a5e181c2dd48e980ba23a285ecce308da31ca85dc079054142e61ca8317076921464868850a16f423441247e3906a22e43f1509d81b20b8484e486791fa219a85ac30904fd42ce3d988fb121a242a035c0ab016201aa3ccc7710a5a16a42ee87988f9b1f3444f48e9861223a2293c5270c8922b648688ac90c70c7c1d6484f909e245c43148fd91fe23f23f6c7ed014d42c61b283ba9133243444c50af82320d0a5e5c6a3179542b61d687d18fa2213a855c23b077942a61df907f81ae41fa853c26f0689429626f80bca133035484c482b91ee20aa3eac8f70fa9428e0ae821ea143014c053908b0275427e48b884e8fbb241c3ee4fd58ece1ecc7ea88eca13b011404a4831920e20c284dc7e5120a1f6a84cc03b0129425e3f480a6a12b23dc43a5093878e15bc209509183a60d0a035c03d00d5423e84580a69087210c053508d91ee1fea845c7fb11ee1fa2421c7eb203204ca3e4c7c9108541fe0ef907e8fef24143fb480f91c6203a844c1fb0265421e02c806a9017241c4054871920a21c2842c80b120e1f9a416c0ab06611ff63fe88e31059420e3fb89050fa5208e10f810b10461fce48387f2905f1f2441748d7921a235a840c0f9037541fe021809491d3096413f407180b201c23e5c7cb11d13fa60208fe8a0fb1c7c3de484d87de17f42ae47cf8f9e213283dc2610edd40ce3009032a0f304c413a8e948f33153c44f87990f9b1f3448050778bce0864322486390c60eba83ac08b098141ce0cb81cca0e304640c55043a086213a82fc7b30c8e417c485506f91861f3443483aea0db1ec41d7506ba02600aa3e8c7d110c541a632287750a56230444d854ea0cf096c022826ea0cb14cc2ff81270abd418e4318845922e2112830c3730685417e48688bea0bb14cc82dc5ff0236157a82cc36f20af04841a150558ee21e62829c5f30f6d4146098834e91e323c43b3504f9032226e47f889a915722ac48b8814a09b1e143de48078f9a201a825c8b3118a215a824c897208f245c45550459156410e48b88f8a083038c198503f8b761d9c45788ff11e140f644b88a1922e228281dc32f064e02f281cc025004e19ba81bc601011608e40f5503584c60c3c15c5033846e022c0f550318f06165c0988570a05f0c3415c502d8c86149e47e88ff1181147628e80af0a4d40ae2be857501fd40a602c80df00d53fc61e88ff0a04f13841e88486a04b315435d8c50a047408c6d184391b39408e227843d1b3540863c2879e90b7139c108857d0c690e8e17c8321074620fc482885aa03f02bc05c8246a03b017c21287910845406e43b901991c61ff280bc0b5005540563d988cd11fe243a809c25d0edd16063c8858100be1384212501180be1384211500f89c6121a806c0f70a89402e2fc84bca0131374803c20b0c6940163c3879ea007037402c818700d522d648288b482eb05d4800c0f302553ffe2fc84c0849f02a4058824a8493093c05582489ffb1c2c3db4ffb816e092a7fcc05901be01ba7fbc8711feb24144454ff3822209ac0154ff189c211fa2c3c5870ed61602328c6510f6d3fbe32587b69fdb082c123864d0f6d3f961e58fe49fd7136c02f8457079210927f4c05901c211740374fe780b2136c22d84249fcb127c7f1c4d908fd3f863d983ad121624344324fdf8efa16bc3cc4fdd8e163f6e30087b69fb3177c3d2846d0de216e47ebc7b311563f5648b890885770c3c15d4fd384be0ada7e8c7a50de211b436948cb921a232a7e7c7b3107623ac4884fcd8e163f2e2fc87b69f931e942ef846d0b7d3f1e2ed85ba8a0b141428b80bc9f8b1dc43bd859d0f313f0e07e81b49f831db43b5869b0d2a0c4413f4ba5974a328c2c78cc4974b16542d08c8e95231dc43be879895072a441c7839715052a46548839317493efe29b853900553ef63d3833d07360e3c1c04fbb84be0c341434fb98bb61e94303852f0b7113d618d86f9059d13c627884f518e1) (ReplayFast.packedGroup 6 0x222638787bc9107222441e86eb00ea01e48d189e10e0a254444191a58e0a25441c889730f7a1b5c1c351a380f601e48c4519f8e664674375881700f601d446e88db110e468c375870b0e0625444f089d70f461dcc47a839112e61efc3de8387061e13ac398519d8dd601ec03a80790f6217944d1870b0e0625444f089d70cc21b5446f883d110709a416948178f0a279c40b88830bca268c38389e323371acc4eb4883902e1bac3c689bd0f0a279c2ca87710eee01ec03a919b12e61e9c82a88fb1106235c470918b072246944f1519b8f1a26f43c289e70b2a1ddc8cd918f1031466e40b86eb0f1a26f43c289e70b2a1ddc03b807b00ea466c4be8389233a27140d4894720aa23ec41b888311ae462c4f1919f234b254438591a393464686279849aa33f1bac03b807500f20e6416881cf062608541de519d8b2a46428cdc78d137a1e144f385950f1e258c03d8a9111f622b47dc89c51d62251c8ccc1a907113ac603b80752331205e3c689bd0f0a279c2ca878f12c601dc03d80751d6225f454888fb102e22b47dc89c50f6e17642fa894723330e5c8cbc21b039d3ac63c689bd0f0a279c2ca878f0eee01dc75889c5232342fc7ddd18f115d3ac64b189bd00f646444b98389070e1edc2e381a9035e06c47dd85d90be2251c0a989b30a563ac482a88fb1132153c083893386de24ca8cac89b0a9a464e1f289d6a3230cf43db807700f217d44a38393070a214c8c7c8fd20a9463626e851b0179462e03d80790e02275c4f091898cc21b528c3c52d0b7d461606b80bca30740cc05e51818be6175a8bfc047012d45f61be83a6a2f7120c24383cb1ffd44d60729134a2f31f7443947fb841603943fd490780a615bc483901b027545d60198053018645d447f91778fee1f6a8bac1c901010e8617c83ab074145ce33286e0a2e30be41d587ed10be0e828b7c5fb03dd45b60188435081a43ae8758064a2d70c2c3a2916989be1cc2880c0f92201459e312861f017a007c0da51658a7617428b1c20d01f206ca8b0c70b097d457e2e58fc28e231cd433f8710a2bb1e343de515b84020d2c099515981ea081c0e981b2a20719b4881468d8d0e1a343b751578cde1dba8aac5ff0f6d454e3118652a10b0f541e9876e9f0701e417f90849d633ac47c1515189b610928a7c63b0c2d453639187baa297139c21551498c9e09328a3c78d228b188c3df5143912a13ea8a0c211029544fe3818fdaa27b037c88a513b8e021c643725115807a445289cc17f20511d1e3a387b6a26f038c28f85210e8e194289ac64f049544ce2fe87b6a2631c1c3db50d986fa07f40cc480d83324364406512f86721c24177512d8e0e3f6a895c533109944a632084f6a24f03cc0a951258bfa157a891c4db08454486320822085cf0b9c3db511f87920fe288ed01304dd446e09a87f70fe144662b7813aa1b7231486d511790b21d9a88ac185210d444e09a90cb033544461e4842aa21f159c33e842aa21b00fc843510b89b610aa87dc78d0f7543be28a8750a1c3142c3a850df8e061eda86ec8a711d943663fa810aa1a71f3c3b350cd81b612b404c50c381ca091a849c7b310d60eba7f9c5f904950f3e1e783cd0edd12d602282e7096a02627e3c78d0c461eea48bc0dd030200f48434915910e243a489c15d21111fa602e87e88c230814308408580ea02122c0c5810b05244608e8ff2854301e4150490d8992433230cc4d70c31242e18190e0920f133c849490580ea430a47fc1f521f523de02f90ee91e307d486c48eb898e4372473c07521bd019602880648da71e8c36946d58f461b52368c7a30da11b3e3d186ce8b831e942e045bd8f4a16f22dcc7a50b7119ee3b9867a833301dc0cc42a380f20a8a0cdc0770335067603b819c881f015c207440d80ae1032040c075010111c603d84708817015c205441380ae104a208c057082109e602a82788277014c09d413580a604d209bc053026d04e602981388267014c099446f80f611ba041c0750105021e03a80868aa31dd42a845558eea15522a9c7750aa5153e3ba854e854b01e4152447380f611ca1c0c7a7070116fe3d285be8b771e942dd48e58f4a3f1a1c2c7a707090e0e3d383828a9b1dd42a644f5872a13d2471c8ff11e1229647f88a4909323fc424480591fe2012466c8ff11992386486890a910724344414837921a20da40bc90d102d005647b80148feb23dc3fa48c5920a434a436c90511c121ae436886a90b321b442c483d90da20f240fc86d103d202643688089187231446148b3918a22ca453c8c5114d227e462889e910f2314443481d918a207246dc8eb11b522164758884919f23ac46747c7922e1f1a46ac91711a9218643088e69177218445d48a990c222a244ac861112922e645c88e4916f238c45b482791c6209a3e2c9070f891ece48a87b2921f244c3d9490b92161eca484c9090f6523d648887b291e7243c3d9476791ea1d9a476c8f30ecd1f1e4768766802b1f1c00a47c58f8a0052884c37d03fa0bfc1d0508981e2014c844510781aa00ec84350b580ba42d285fc7a5217d09fe02e827e850f0174143428380ba0a0a140c05d05010a1602e8284884b017c212414b80b6052a0a8c05b02a1054e02d815280db0164036407380b201ca0a7c05b029d053602d814c80df0164037442780be109a214c05f0851)) (q (ReplayFast.packedGroup 6 0x122c6dd51e38cc2267a859ca91072a42ca8f0c39506363f82875d0eb0815477e6e181611b514776374870308fd476e02f8586a3b3039406b8dc0a17710ec20847e3858a02043f190baa3af1a4414351d59186243a8e9c0cd098a21d28e8cfe51b7d473e07680f11b55473625880990e12148a43ac05310e9432e07681c503f606648658134a397013401551c98cce471e3c9876ea38b135433f840ca38702ec0578281003601ba8e0c20d01f2054a8d1c4e12345423e0fa908f02710cee14e838686670cec0568332a37f180404981ee973f09041dd4a7d94fa0e5c5cf50698f62162c83451bd8a56162c2a751bb8bee1eda8dcc5f70ab946de29d85d2a36b03d40d951b387de1592426c5351099469e29a855ca34b1c043db51a387a21092200c8cd11b10fde1fb801d0801467606d8098a337227c487479d86e61e728cac5db0c89464e2f885350abd462e29a8562a30f050c845c7950b11347e3ca835e93cf14cc2b049e38a2a196a4f0c8f511b61b524ebc5330abd273e11d83ba938b207448749bd917e190a4d9c7950286160a4d1c1a90ba525f644f890120a9258e44d854e92a323ec82a4947917e230444c888591fa153c3ae90548f5f16842a7854d02020f740f784c1042a13b432446d38a6a174211cc7bb0ed617420e7c239138a073c45888db0da6462c4be46d38da6273c11c89c50b8317bc3db4239910a1edc2e087af0472278c0e788b111b6275c8d189e11a3e46922e0c8850472278c0e788b111b617044f086ed234d221611c89e3039e22c444286d3139e01ec03a85d90bf217dc4d189b30dee464a2e0c947134608e44f186f70f6e17043828950928f1b4c4e788178bf2437a2e0c1cf116220ec03a807906320b4211cc1cf1162236c36989cf102e17044d185f904712466192908a902f205c11c86d3139e188c4de81cf115e23f42fb89b30f7a1e3c3c2896313ce163c5484817839e22c446d88af0da6273c11c85d90bf217dc4d189b30a5a17043dd878d0f0a26f44f3858f2329170603c870f0e323f444f04239839e467445841cf8da6273c2e08eb123361b4c4e785c1102e246403b807b047226cc0e7894712e627142e981a310ce1f024b9c5dd230d219e3928723017a08a428d86568b7b1c9405e41cf8da6273c40b85c1233616f40e786d3139e205c3db449b90ce0eba11cc5bd093508a611c8229017916f68cd86d3139e170440b87b10f6e16f438489c512a2174c1c8839912e606a44a3449ba3361b4c4e785c1102e46cc4a387b7039f01dc03d80750dd61c1c8c589a311be23742f6881f110e126c0e784ed042a195a8d9c07500f21edc37587092316254446f883d05a6099c8d7c1270689467646d87b723171bac8c5519b8da6273c8cd85c180ee01ec302861f0c4627144de852f0b81464e8c9849ca337278c68f87be9d631dac3df4de18dd61eda4bec9e312fa347e3c2919b13cd25f636989cf1267187c3df45bd8da6273c40b807700f6461c2de85bf13661814294852f137a1e342bf86531fd6157240bc07700f617642f785f723391b4e68f86d3102e24cc4a3860113461bdc37891ae9267347c36987ad00ee01ec499897d1d6220548238de113c61bdc4d185f30bfa46764e291871365378636987ad126625f47588815208e347c36987ad102e01dc03d87bf0f7a181438c85bd13c22714378919c9267347c36987ad102e246403b807b00ea01e43df87bd0c0a13ac4998815208e16f44e285f30b8a170c31789a31dc6378437b86ff061e46144f1895123630cac1de49338f5a1ebc03b8075039e085410c8933077546be4f089e323431c643de4d21a13e2052441c2ad0dc51b4e44186d30bb21eda369c8830f6e3484441881700ee01ec36988dd110e22cc8d089c50b7a46ae30287bea34301ec03a85f50be6251c4d183970732468424d897d12a2278c276875786561d42369c75713c2205c03d80790da534863ab89e10f46205c03d80791a3e348448488d50da5348603b807b00f21dd43a9875513661b542f888dd138a22cc2df4d1f91061eda48ac819103e23f440dc7b30eb241523abc8830f6e220c03b807b00ea1d5c4a385ff0bea18048d789b3138a268c4f191870e3222c4442849b09da1d223abc75712fa01dc03d83971d62206c40a881f110a411c48a89c50f4a16fc3aa87b2922b220c03d80750be6268c8d0849b13c613b438c87488eaf205c03b807b0eae25cc3df87bd0c0a1c644f191af128e46ac8d889c50be617142e189a31a42347c48a91a0a36301dc03d87a50b7a22c44598885121e46843ba89a30bfa26ca8d7c07700f617fc2fa8601136627144d19187234246b644288b0a3570e644a882ad070d1d5e441807700f601d43ab8391072625444a385ff0bea18044d989c51346461c45888852342126c4f184ed0e32215e195874c8eaf1e9c40b807700f601e442b83850eae1efc3de88f51212181438c8885208e16f44f189c5234246762f989a290af01dc03d885710b222cc3d987750eaa26cc2df85f11389220e40b807b00ea1bac8ce888313c6462c38387010e12237446a89a313ae2784443849d0ee61e8c1f289b3121225441c8839912e6251c09387bd070e0d148d4c30f233f096c15c4883a33a1bac40b919f110646844d1870313c2469e8d189d6a34301ec03a91a09107220c4eb46d38da6) (ReplayFast.packedGroup 6 0x3cde19f828b1e6d3ce602f805d1ea24a7c7a74f379e72114479b52d788a611547d452d588a6395a969d2d300b2017c6a084551cb14b4e22092d2a573070495c52d3887a01646a252d182be15b44934d439a8a10dc6a152c7842a062a95fc059258a4afc9638d44a59f21dc84a9019212e002409a52c7a57e4b1402f8059258e367295fd25b257d4b1e92d92c725a24b3c9628059067e35ba968c059258a3632967d2c5087a0a3402e80591af54b363b687690b094b2e00f80171fb604aa964c94b04362612963c5ab0b3e16b44da8121126d4a463c89290a58b110471c52c389521eda71cc45500be01741498f508d3b110402f805d052638e234cc69d0ed21a62960c5fd13ad4aee02f92baa57f16ac2cf8593136a4af66aa89c0a57711542208f8ca567017c02c84392566114c6c452b388a64aca95cc075005a020c3ef87db211a23141388132a56f057471052b588f61b82847c34b0606423a959c43909de496c02f8059256616ac2cf85ad0c82164c4d389c1136a24dc6b185fd0306275a959c43900b2017c6ce52b18e16024c26052af8046005c38383faa4ff1e2c93f52ad8162007c7ed81b49aab1e349484d2b8be21eda694cd291a5607146aa4d29839206fc69452ab8e0e1c0424052a980be016421c8d88a54f178c3225179a2f2020a952c6f524654a66145828f25320edc79852a38a561532950c371204145b61e1916c9e8325dc18f89be9e47017c02e80591aee3c8c14a8f40a53f017c02e8059086e11446bb529da53a162c2cf898aa53b263c2c689b893ab257c13a89d4a5370a241458d82a533016c02c92979d1a35bc0ae8eeca52b017402d80591af63a540ae8ef29a93017402d8059252a35240b38e14a52b017402c816102b634e2949d293252a26e42d6898aa52b165c2cd898ea52724ac4908593124d4a4602f805b0a661612947c9b104ea2562946c7030e614a2e2fe90de937726ec13a895aa51336340af8d4ca50f09e43fe813aa50b02d4054851f20a64a0e05a80a90a4a1c1c28f52818bea06a40f4527f80be017438f869ca4fb49f46ae82911abd49f6149829b1ddd49ee16b8330a4f317d43db4d3b9a760a4c71b4f2780ba016c1b14d6d9e4e0a4c6b6479d8f0a1e7293bc05d00b60d6a93ac7d710ee10ec205800700c949ce36e86df0d290e860fb83a0a4e3418c1d7526f8eda0992936c389057d49ae1e18431081521fe437887e8fc71e3c3de42c58b9606ea0ccd07b04fd02061be82c501020664001800f0fc50206408880f106a1f841508005010149a62db819ca4cf081418283a68fc70bd43f1526583f603c409d52638a7a49861ec876ea4bf0bf413c525d81f615e40a95113840204ea669c1fb01e206fc0ab91128f97451c3e54ccf8ca6476c2824cbd8486144432b4c5b81ca19525ddc1eb22de03d40dd4aaf89ca1b641ec84808f971dec3bb87cb126632f2503c229249d1f2e3bd875b0eba1ddc3af877d0ef2281c6018ccf137e2ddc3b887bf0f7a181431386250e1e1cbc39380bd0f962eec66985b5137e0e1c1c4829d032a2abc62d8fc91fa242c646d88b0955f02f42888aaf0572023438590b0955f02f4012827b036a0d8c1ae8229011645bc0bc814c8f97334c1c78fd918b649743858b15155e1f2a92ec51119a616d455787cb162a0234858d17b20152abe0ca8197206e2aba503cb77199e492c31387bd0e5e18944df80bd048642c2502ca070d46281281fc5e10f4a0cf40cb903ea4b71e143cd52598e3e495e3c587baa4ab14cc929c7950edd442e232910b08d1494601e8070a49f17ec32b524d86ce0d0a925c78f0f7d15263b185490cf549263da924783d607a40218098a48b11ec25f5243910e2342920c117068948fe385809305d943e600c90f8a47b1bf41ca8269062e0b5291dc047013948e62f58107242548de3c086631fa941f63c5907ca46b04042a7520f8de2483a762c65f0ee63f526ebcec51bb6122c6eb4ec5891e124c7625233a3aa1912918c5090cb548be38787c091db23b444f854ca45b17a490f522b8c0212f2914c6650e4e1ba2913c9470c8948963da82eca1e71e4487952238bee275a910c71311721fb290fd18f11e522162f18884a43b1df43cc48858ee2168448788f3113e221290dc46d0b7148662d192178a5a153a90ac6071da941463c19050a42714ac2c8854ea07b17ac3c181310b22041c2b8903d0a9d483e330829f08da1b52771c46d1dc5215630285ba8f971bcc14f83850da2236c42a43818f4e0e441c0473f91ea1f2c39f4de98f4e0e026efcde91bbd0d3e3be834e9bd3483c71681c51bd1484642888469bbf377c76c434f869e41543e78902a183227c4808a9091cf00b403290c111cd378e0e481bf1bc5258e4b188f29c4b466c2a64ddf9c4a07246ef520f837e07046dc520d838a37ba905c30d04be0a02904d0cf240f420c0995205861247ea901c04701310e06379829f1212427c1c0520184c61dba8ffc8ad117e19128fec07905ea1fb28fdc259050147e60738522a3ef038c1db8330a3eb13441e38685082547ce3428410a3e301ec26788c49b4b18ec3208da48c2f18e430b51ef81c6082c05e51ed860e0b5c8f5c25b056d47a601391c91f7e04aa886c0dd2219476e02d91da934714ec4d151e78cc219ea4cfd1e7130e0f8c4cf51e787ca0f7c4c951e5891e))) (q (q (ReplayFast.packedGroup 6 0x5640ad8d8c895300d402d80591a9a10fc75a43f9a586147a13bc059258a09dc9548d8a84ef00d402c8277258a4a7a13bc059258a01746ba842d016a02a41fc84a91a6214943a382911afd0056019807501da07d425780c30fbe1f6c8468015118a09dc0994d3187f2122419b8059258a10b46998d310066016c6a680ed1ac635846ab81f5095e159c3ef908d0269358e9628035066e040402d80590c9e36340c791db1ac50fe69628035066e040421680b50152016c02c8023002e147c1fc92231aae193c6c6818f1ac7363c2b489269aaf016402d92c51a9a00d419b8101031235849688d8c9a674abc05a80a9095a147c6a187b69363080c2b78134806b38e401a449f8046005c24f8fe523260fe23f9c31b072a0ed23f8c0b1015218047f9454b8be612f2259d2e100be3c8c1458f2e806b017c02c8337136200d46ce44af8392030c04143a590be0e92086c79506c500d621680350a8e017c02c854b257e365201ac05900be016c6a7815b020202c400f8d810fe234cc01a8d57036a07740ea818b124a275c493403580b2017c02d8d4f02b604046c087f11a6602a400b8035012e025438587b700be016425784b31b36110c6ca403580b2017c02d8d4f02b603b40fd81350ff21fcc3f88d33020206f40868037006a36546b58d630316249449385ff13ad358e05484b503c7078c3db47f180b2017c02d8d4f01da1fc46ab81fb2236358a3f8c03300b2017c02d8d4f01da01746bb80b1003e06d40de810d0fe21fdc8ad8d909b03017c02d91931352161c30d925b135a16ac4da49b180b2017c4d88d9b089e36726b1c033038a04326a1c023002e17dc96f49b19362016402f805b1a9e0cdc0808d431ac6055c6a1805900be016c6a78d9d031615ac2cc858d1b3e24dc492864b0f361dac2af4d4380b2017c02d8d4f0c9e367c2b58d9c9363016402f89b11b393506393869e9363164c2cc899ba4b6274a4bbc05f00ba1e4434d46b9885a266a204cfdb048d0dd614f8fbc866f10b405a80a90046005c19b8d4306ea102435c84a907f217dc28f46b980be016435c8d8908963e1a35cc43f0862361a204c3751a860cdc216805f00b2392c6c68f8d25ba10d47c443759a860cdc2ec86b90c0a476c21680b50152017c02e8023003e005c1ba85ef0bf217ec2fb852107f225dc6c0812b06e60d9c6a08e5124b24a3c4d884091ea1394635c860523b60cdc2ec83750bde17e42fb85fb085a008c00b83f912ee007c6c0812b06e60d9c6a0833f00ba0164295854f113e240470589a707be36647a6828b1e69382e3bd90549a8326a44db89c112b626742968a9107be34fe3e6854c92ef007c00b897702560dcc97389a90b4a27024bbc05f00b225dc6a0844b1ca125de21f84311a7d0dd66a183370d7218148ed842d016a02a402d80590a3e12a42fe860112ee36049498e0b03160dd41274d8180be01646a28e59086a394a4bbc3370f6a10b46a180b50152147c94292ad094212bc30085fd0952122427685d90d7218148ed805b00b244dc965815506e60dbc7058d8112ee15bc6a884351d8d25de4dc89a9127e27044bb89471d93086c3244e0b885a4a7497389a89b03017c02e805b00b2013c6ce8ec91ea23c447058fa51dca080c06484cf01e24ae26a1c3370d72181402f8f8b1a863fbc89b8f3b1b023cdc79c4f3b8c0a3fbc89b91db085a016479d929d087e10dc2b484311352156c6cb4f3b80ba3eb421d8f55067e0a2c79d5137816202a40f08183048d3fbe00f80170cb217ec2fb818302550cde19b8fef226e017c2208f39257611441478f74a577017c79c828f1eed3fbe7f783370882115402f805d1eee0a3c7a84fef80b23fbc02e8d7b066e0a446c14fef885a4ba402f80590d3b10f42248d94866f017c02c83370d3a350421e8d448d3b0cdc34e4d4380be350c96a843f087639826a1c05f00b2350c6a043378d7218148ed842d016a02a402f805b00b20cdc7c592bb1b1235346c684310e8e361c29292af0ca206449688d609f17017c7f78f8b087e10ec7c84f8b9f1a11447c54337866e1ae26d2c44d08aa3e8219bc605085a017c3db83370caa4a0c6d292eb888244de02f805920453eb630291db00b601646b28da31aa218f42b789b89b4b4b5c6c0c60523b6017c02d80591ac636746d28d4f0ad626e219bc7b7016a02cc05880a903060edc1268653226e1d1c38583368d7336042208d810d72017c96b46b98d7236047d6842d00be192c975844d25d23e82975c4551b014ba63db92af816a02a425592af0a414b9e2cc858d13694b86189828f1e453eb602f84551f59360602f80591b02408a96fc5f907f13fbe02f80591b12363421b8d8a9b031ae496f805f00b601643278d811b1235346c68d610322188c9684d818d724b7c21680b50152017c02c8d810a424b8421e84491b2a4abc7f752e1815210b405a85210c96016402f8d9d085a1edc9578f4ea5a71c243db4d818d724b4c96f92e100be01646c092e59e9e36726c0c33f0a1e10f47f7805900be35ac02e8d77016602a4385833505123602971c15f03ea088a970c4ab0d723fbc96fc05f00b2369c21e8d9ea5bb008c00b84a90ab60fe296dc0b301520ce24cdc99f13360f844d74f278f1e3c9a96cc5dd242d4afe011801707f94a7e2198d869e9f10cc6cc46b9a57e496c4e986b91395) (ReplayFast.packedGroup 6 0x4c9c46842cd87ca17a446c88dd119a221c72882cd09393ac60d78eb10ba51f1e3c087c6a18f431c3a8535390d642e2712c7751c4926ce29d89b2a6a3143c32b534f8a1e1d229a6c50b0e914d2e3c287baa4871274921867aa693011404e534787ca1bc43ba890f11e647cc44388cd093a0b24728526187ae4982660c58f0b42330299cc6ef26714d160738330a68714543a4534180fe0b4a99fc8cd1ca14cf636d869aa6774cec37e86fb15f54cee59686ff18e94ce637986f115ed4cde294854e9f9f3f3c1695335a66a4cdc54b85e5154d4cde2f385ed189d4cd62f485e30bd62a72999c045012d4cc655685ed18a94cbe10d9092a65b0c4c175532b89b2194a994c6f10dde31e2993c89f0aa94c9626c84e50e994c8e82a88fb119622642a4854ca5c31bc4970519ba3361552990ccfb0b16333298fc7910d294c761e884e109014c6e22f804108cd383e1eb80fd202e121a701ce0f0e7a380a986c0ab26194c668279034a62f1e343b752f3815a02bc97953158436085c52453138c0e48ca988c8cd22354c3e24384d909814a7694e8a8ca61b06d40578027090d4c2e10d93098736126a983c01513314c168258384a60702e40a551d78ef6475a980c025004e0afc05d8486937b22b44de52ff81c201ba97ec8db2311143628680bca5f714f401550c5a18a41528c4c6ef23114be60a18586a5ef089405e47af8c0223ec480889911861eba7f9c7910afd27863c787c28eab227c468475393c21d4c3aa86d5216216fa4f0c90913c2411c7f952f58f161a7a979c2bf0052121a978c35f25df083407c81b4a5db163c90f52eb8f161a52974c1b507114b9e2848652a4c7498c24341d1938a0742970c66313c14b7e0738338a5bb16542d58c2ea5af40343b752d580564b4629f876ea59714b44b990490a994b1629f814721154b0e06990da917b411c45e52bf820e1e6295dc41d1ca53b967728190a573198c88b52b391c6236436a52b18436126e24d8a90a55f081c05e49e18f462782956c21b08114aa63768d10a53f0c1c19c529d84322852949c30f0e9d24ee00a893aa51b00544c4528584360732941c77b231d49d612f830d057d49a63e087bf0f163b1a92fc7850f7d491610d8c24a447167c2d0858b187148662ca8a26a41b1bb43778ac8a3e71e8c377866113c1479e47e8818a3bb345c37a8d0ea3af165490f4bbb8bf62eea040c2f9010124563b889149f0707f47c151d5819a49d230bc4c90c2d241e1018906a2fb0bfc8be471189aa1c428b3c20f22cd3cde0718f369ca31bbc7284d77872635da6d2c4411b4947362ee9218a37b07fc934515f8be6491289bc0db2399438626a91f2a07b14ac81e490d8e0e4382150c2ff05412416068890c8c33081430c402d805a2412203c20f080d12be01984aea26b1804958511b8dde479a839c31123ad40d62f191bc934717d44d1502f841644d247fc05311fd3f7e3b88fde858b083c1625023823249327fac20f22bd1b6e36d90349fa70c347e94ff38ec616fa7f7c0ad015e0ae401484809f7713cc3214fad8f9a3f127c5c23b249d3e1e12c827e9eab3eec7dc4f4f80c23d361ee84629e771d6c36a4f3986120a123f2c7e5000200348754f37876e092a79ac25905053cbe8ee86e29e470edc69a440f8786103a772c151224e064a76ec0db01353b1e272830f0dba1cc272cc25724bd394e3c6853b0c5215fa544c629236d29f653e838f07262a2254dc5dd153539461f291e69c7338e472886f70dea31d2728ce391a1a1bec63f4e398dda1bc43778c76953717ac2f48a9a866f0cdc9068edc9bcb17dc2af4d9f81ce038c32c4d91a046110496b4d8f8d861b046204d8b99620f9463e42c581fa0b126c4c25b04dd361e29a85d29b03083c8da4d778bc241ca6b5c76f079e358e334802a9ab3097c8174d578072111433c83e688f31c0c33584790dc1350e1988709067134d60718245049a0cc419c8d338bf64b4a1acc6990d2a0d643c881529a6334c45f7858f182934c62c5859517f126e61848280935b0be4069873d1fe924ae0238094917716442cb859d194921b643689ad0b2a26a2436c5a10b1e26e23f8c92b0b42496c49b4035816a02cc383928c802b00d400a844100b6016421e8d508fbf18040f744a98bfa158a251c5dd0a5a153224fc8bf0c9110268ea8648880f17340da440583ea033c43a43f98a8a1dba19bc1c9037e379213bc86d0e2500569628015087a00d2027c3731381005619b80ed006a0404216805b00b20fe413b8d65031607d400a84c7080e10142668da31262249c09a8da125221fe424f89250fba36641ef8037124612bc2518d34802b0fe402c83370202016c13b818b1aca01746bd8035085a02d4054804f081210cc6cc849f1a66368469a83c7002a0724244891b22de147a204c059066e040402d818b006a10b46d1842f256636644958d430cb509de01a92eb07f209dc01a8337085a12a43ef836f08111f7e01a80a9066e0fe4254842d016a147c3f892830f6d1f6e4618868895303b405880a900b2007c00b86370c9e476c6d3820309a615bc4d88927100208d445d893f0c2a16d40da8d59038a16dc69a8da10946025a1fcc059006a0fe47a74409816a02c4054851f250610221fcc035085a0cdc02c81571aca4bac9578651255e02d405483f884ef0cdc02c82770952)) (q (ReplayFast.packedGroup 6 0x2c141ca8beea6771bac7ed933aa8cf06540f45465a3820e229a3c46d268d47fe2ed859723fe3ee2a13d42711b1518e2798408a8c3168c46c545f89e614bc23686070b2e26f2a28c31b0e7e18f41da44f588d60c6c1ca87730f6620f416a807d09ea23d4467911b0d9a0f74a28873ea8bb47fc9f3545b91c221949f5545982b23a9a9cad3950dda1bcc3778b2ea6e3178c9b854578cc21b42a2ac83d11a5514e2f185db192933be3d287a319dd33963d287a319c9514627684b8a89f09d47945431a8622fb28d9c601024e46caa26d0bf11664d5aa25c17902fa07a2a24c3ef27454b2e2ed92caa88f04c43c1852f0c0e42fc9cbd3970ae1106631884190b0d51162718634a88730241ca8b1a8a1b1394930848689ff13fc286544192e642c4367543f80521512826d04d061e0e1aa00d40127cd4cfe99f88f2a87b04042aa52cb8c0e0e5491948d988da0f9425192cb113a065446d88d9071550ee2ff81270aca0d140269439879e0fea61bc3e5186d50de4508908a86b14bc3c18fd4a6734ce499d543393ee2c0410e86070c8950c65a08a0f17d64e662979398a85f4d4c5294a458bc61dd452253998c0e4e6485f542da10a10aaa15d42b1cbd2916a168a4491a31e8c3ba83e51ca22344467889f11ea15342958b0ea85b2c6c9a98c08a8573b3c0ab8f16a8530c440cc54278b46162c50853578f461bcc9ab45ad8b5a30d2822d045217d5096294852b262e32daa11c77b2321147e05c851ea8270e1ca1082b8916311b43d1839528250cee19d88b0a84302ec187941a916314b4458541f89d618d296eccdd15f6317c5948ca5182a1dd41ca8909208e4f3496e541d8aea1a6aa0dd15d283318d43e054178d361cc2a0ac78b0f79504e19d8752a82314f498b473f86360e5439f540f872a242482393cd27c926f62ed89bd0b7150361b790aea6a70e5410e93530f65502e2718482a81314f43b7540786d20d0aa02d0470b75500e1ca8fd8961f2fec1ca8b0ea80322bc44d84a2a7ff050c9fec04703d928c65b48c8d14624fee297860720614fe612c869aa7ef165485953f589c61202472c8bd11c94fce39185070e914c7e34d931f062209fa9d7c41d08cd3cee12d93ae916311b47e488af1162463c46d8f3aa7e3107497c535ba6b64b82976c77b25d94f863c9841d0d35317e62f93e0a7df18149f6c78d0f7d4fae18d83b492fb1df44be53e98c0a4962569cad30dfe1bc456d4ad396b61bcc569497d92fa128a816d02d20a94f9e29688e4a5bb31c496e8ce11f92340a0a1c1e903da035c04c410d828604329f2c52d1f9133763d287a319b94f8e3c7924b0fc61c8c36d86350aee1dba9f0d3e10bca176c62653e1989e177c6494c6f98de1bc43798af498df31bc37f8b2498671abc61949a38c52268a4c6c01513194f5e9eb9222a7bf16842d285a9143d30ce3628c32a7bb1e943d18c96a7b71df43bc8b66a7af168c2d38c3aa7a7178c2ee8ce0a5bb33842968ca4a447293c510859f146930de2958e24924300544904593986e488c96e85929933326485f8c8ea59717749654c37a7ae30dc9e953d98bb6326a9ebcc87194a16646184c378b1e169461b53d581ca41d29e9cc3b0b1a331a2c9cc910b2630d29e8ca27217e28a29a5c4e309ca4d2a9e7c771243d4f360ca8388a7970e1c1de830701b20cd29e4c9ff0b2e2c5a9e3ca470b2e32fa9e2c02b278706941c453c1871206941c493ab034205329dfc0af0c693e6658f90bf162d3c2e9df8f990c823c2a9dfc63b0c723c1a9deccf10c0e33527cecf091f2e18f47ce51d380f6474a9ddc23103de03540c553b9a0aa1df43bd8b42a76f02ec0578334a607409c24193030b114ed60f481ed01ae09329d9cfc9217e31729d8c7a50f4633c2987c7a50f462e0240dc903103512fe98784bea75f0c1c15c53ad861e1ef25b7c77b0efa2dba9d5c78f27060d8a9d4c3870db61dba9d3c909208e3f2257dcafb0de21bcc3768afc98ff31fc37986ed16714e969d286f10de62bfa9d2cb370dfe32029d1c5ff023615929d0c23707794e7e34d869709d2108a41cc839273b0cec27a53598f4a4d629cdc8e110ca0ed284cd09908c531fe68b86f9166d2cd63c58d6a95f72bec63f86ff16694e6645788a520612bee37b86f915f54e5e45288aea4d349a41c35395a72a1be437a8b2ca72b343437e8b34a727074c0da539182961622942c5e7250929ae56386fd14d54e3e0988dcaa71b4e342ef85db18e14e3667085e518d14e2e3c993898cd21dba9c3c0d901294e169c28ce10bc22b0a9c2c5db0bce2ae29c1cd59070d10f62278449087a3e7a9c0c52720a94dfe2f885350aba464c1e5804b07f54df63c8876ea6f71bbc3798a68a6f34de455185e515854de62f685e718e14dde9bb85e50bce2a7a9bbcc6b0bda2aea9bac5f10a6a01340248562a6e71bc43778c50a6e32d842ed8b62a6df14bc58048578e12215a553d36f0bb61784553536f9926179c5524f558b2a3d529b6c6fd11c14d9e2ee9366a6d714b49b4c52b197d2ace2f58ab2a0eb180483a536787ca4b2a9b2c5dd0bd23182339c6731fa94d8e37d936187ca3892559c5dd0bc62aca9aac4d926a94d7e02683fca6bb06549adc29d07154d662968e24a6af0e544874c5f8bba17a42f18c5ea6ab143c2415327803a421a46ec5150e9d236614e9188919b) (q (ReplayFast.packedGroup 6 0x13d619d925b1346326c2ed8cb309ea1e3442ec3890f7e06543de83870c0a1c3c9d4829d0a52515c85885ba906f4ea43de433b9196217419d8389114a47040d081a50352496c1c39413281a0a746ac802904b6098c2a28345240204040ed81d30eee1e2c3db83bd0dd60c4c4688a2920aa23ec41b88991426153c296942494271ec42ee8b1904d20b3a468ccc71712293c680947320f1232e42e833b114a2d8c6438b05071247040d081a924b60e1ca09940d04b628ac45d813104d23a3242ec389034206940d4885d119616842f18387282600a412d8545068a480408087770f16415447d8899206a153c29686a71975232e42e833b114a0e240d081a50352065492d940d070e504c6ac802904b615141a2920102021e2c4658a41162e2de466885a304d2513a465d035112e411c85f88b18d4e33b2452c78f27820dac9ae485d867613d442e8389034206940d4940d070e504c9e08b41053a508400d802904b615141a083452402074c3bb878b077a415489e88fb11f2235c45088a50e1e515c5188c96914b506c3e080af09ba0cd489683ff08d230ca42ec3890352065492d940d2782511c5b548398ee61e8c99f44f58dfa1bbc585433ba33213d466e877324b6217441c912d18de317c45288b11426408c5b788cb0712065419d858f19862c444688c56867731bc90f8395164a0cec57a4a1398be31bc66e8773278228a45b7918f11e60e546038b24916330445fe8d3117c122966818ce1165230544688c70907321748cc84f519ba4e5445288b11072408c5b78a130bba1acc66f4a1394261b045d24839a4b6466427a885d272a229445893c128ca28a451c85dd196e2dec41c8a42947328a45b78cdd14271dcc509921e945316a42c78a3894270e543598b2691972c6465b8b7b0b1e42ca458c6b3182522969ca885d233213d466e877324b62ca496e8c151a0a4f4c1ca88e111ea219441d93eb042a229408c87df00fa48f2452d25b2782293ca328b8928e60ccca34485da33213d466e877319422fbc6438c930dde14bc42e8ca3225a317c8f98c4e90bb496c27a86b3194920e609883771d6913d68cc877324b613d4896933918be217441c902302320d141338389032a229445885a115e24c3c56b942316ea23645a948b1a76222c4465858b18ba335458b88d1872a4d1a465c8cb18ba236466a48cb8ee6181c85f940111660f94487839515fd22c66788cbf18d2162c46848a598be22942d093b9168623ec3be88cb11322c3c2a4854d07ca2f7ca118bdc914b30346028c2317d234c446c48398ee64f0441c88a50b420e240ca8af1261e2b5ca118b75140651845a948a58ee64ec4458852d1426168c10e8a290c0e191491988c1072a22948188adc94533174a308cd49427289452e8a410b162362458cb1f197e4f1c6348395186d20e641c85a1071206545a188b128462f7446c8c00916316845fd8a1317be14ac7ef83e51a7d21768cc84f5225a317c99c877324b64f7442e9023071206545148ad5162a2c0c58e8595191a2c044588c4a963b42cc548904516012c0e64293f716052c5664d8b0d196622c462a4a2997f22fac5f68bf517b61dec2368f5490bb4f7492d93c110ba2c545148b410712065456a877d16392d062d79218963b41548598901118650ca514cc85160628a45b088bb21652c5651a8c9119362c3410e88bb259521765fc8beb17da283c5a0852f0c0e3f7c81888a111f113d68cc925b272a13d462f937120460e240ca885d163a2c549d8944d28de14b49d993bd27cd2c769e89430962b2c54578c5a10ee61df45878101068a099c99183e5163a1e94a1190b315e12c765798c650f4642ca41ccc0d1846509c5f444f5a72a466492d860110ba4dc48118119068a099c1c4819509ea4f4441c8b15a61e2db241cc5a1068a0e240ca82670bc61dcc41c8b1d28461acc58a4839952223f4859883919dd2c763608b1c89eb178c9d89431289a51bc7cc93e712e642fc9de84f519ad51be3b988b3121e0e5435b8b38a89b1adc67954318d6e30929b8c85d272a466492d93c1071206549b885a128624c3c5a18b6d8b42178c3b98ad728461acc5bb4ad796da2b5c1ca92eca6e306542f1877328de4dc49d885e328ea51dc52e8a41289a27faa3bc52d0bc6168c10e91ad19ae2d1458b51ad8f0604c48d65475948e2c7c679821d168b0e54a2d4b43968a508c5a1546f96962e6c56e8b79289a2e0aa18c77d161e0404a0cc37706854f462d093d128461acc60153d18d66302a9b8c5e3181a286460286070a5a168c64cc78328dd2c3e2f185a120aa23ec44c90350a9e1d842968b0f110921768cc885d02320d141c481a1070e096c15c80bb061e506242ed1990ee6496c9e08389032a50c442e8ad5a6e22d845af8b69289a2b5242ec773272a4f740ca885d1932511a42ec9f714524f441ca885c993306547ef88fb115a1acc64c54479922326c51a88bb288d46b630391aca8e716a42c88cc6a8d32ca46638c151a0a04c4a34547182320ddaa37c131235951b6392903b272f4e8405e51ada72e16ea3aac755223512668d68498a88311b4a2053478f464d1a921c0a7116e1852165c2cb24854e0e20e8698a6bb4e0c1ae51f3921211b482385bf26ba47ca603cb1915ea2c1458889fb0b2223625f0cc0711b22f82a35c08f0fbd51a618d8ea697df) (ReplayFast.packedGroup 6 0x2294826826f004208a25fec5650956194a5fdc02105712fd61f285e926b12fbe20e846485971aec1654be1868a51c41a04bdd8a5a14ac5fd4b0f87ca2c3a5edc3bd0e861ef25b6c62324b10b2e5b682ca96f708ec2fd865a8eab1d542514b6da28e098a465d4051211228e2ee852b0f0604c464c8571032a228c0f4889924691f762fd87b6810f1f7404342cba332232c165925b131b26342ee85df18a9263664d85e918d10b2e465898d05952d4e35b8cb485970b2c2ee8b410f1644b465886a119690b2e244919905962d024c6d19904c64f0c1c48b2116da016402f8b53131a17749464b6d8f0a0752592c1a107112c3e1f18c2c96071c943de48cb84c617ec58188cb04760e241de81a1070e0c1c15c80210f6e1c343a1903b11b318943e048378f0a20da465cb0326724664587878511962dbc5ed91990f0a4ec43c5877316f62c9446c86a718f92c965fc8c5519620e542368af1032a4d6a465c78527622c944658c9b186e32fa587cb0316da1e6c5878bdb961a2cdc46c8afe961f2db4581879b16de1e9499c8b0f16f732cc6118c81072a4d82587cb6d16061e6c5b7933904c61dcc2fd8b0f11b22fa44d393570f6e0e24459870d032a06845bd4b0f96de2fe462a8395161e0e225bdc5bb0c0a219a5b6cb03267246643cd88cb2762326c65f8c3718d1219e2fd88670f752d8e1c3830f0f812d86296936e96871e0c86b4b039686466413193c30bf62c0c8968b6104760e24a0683bb077a0654590838706e220dc183833527962dbc3c58cbd0fbe18140808b630b7622bc44d854f0d4232c25b0cb410f0a2dbc3c58785225a2db41c4819504c61e2c3c28fdb0dd644b43d28773070e0a745b08d17184a4d5c1ca88b311ea16ec46d8605245e515a5b0c7a50ee62d841ca831b11c224244329047076a16ec10a86050f82493c187916896df14b42978c9096db2ce43508b329683098c8cc93c316812d8e65a8b9d14be335c2968c9896c31a8460f4b538a12119a5a1c4892332098c9e18b2516830e245908836964f0ae41c34b258f0a0b2e3c582cb0d4233b20eac1a12332098c8268b25068a404c137801d009a07549a58486964b14042fd81d30cb52c860d0876b0a8a008c1e783d703aa14469d6838683ab17ec28084b903aa022c927862501791406288850101792c763608cf8963742c47e44b1987ba119258ac59519112c3e0ca8af096171dc48eb4b03a0464f0257bd40b26052bd681d83be95e31e8c2ef93a695db1e443b78ad78cce358a56ac70707de43f2522c41d0c0a4be2521d38b0055284e1f685629053225441442639426098a452c8a506ed28e62ca9422946f16542d78a369427049c1a28389035206845094a318a5e46b2509d41311a3096c1c348cd980a0e5458b48cb981a0e5458f48a58bfe275c9e04855a1220e223adc41d08bd1b2e29e866726f913d61f288cd1ca10cee29e91c8858f1bf43778b3684c70b1c19d8263193a13d41c4940d035206841c38a4919b2504c12d8341068a0d94080921d170913d65908cf70f461bcc8cc8cd90bba303c3b886c119f2503c8968c6a84c70cec16384f5071206a40d094530d9616841c394131ab2096c1318341068a0d94080875b113e240482a87770ef61de43be87bf0f7a4ea45c5941d16e11d6e2a790350a5214b498b8cb88d970b1c27a838903523254a2981a1032a0cec1c39413281a096c1318a2d068216bc1b28b650efa3f7c8c888fb191222b43c693170f7e14a442a44f586760b1c36584f50eb521769f485b88eb721741c493ab070e06a40d093e30eb5217659685a115b22a4447d88ad23322c6c2968389032a3f2457b912d0eb71b0459744f586760b1c36585a10bc61dc427a8c192676466467290b3171a408ca1744f58b42178c3b887a30de621741ca88a50f1e0e241c39023032a06a414e921f148a1d6c3ae84f4914b1dc43d186f3072a23d441d93571166227c47990b3114a2df4296854f02020d141338389032a4f945ab912d273a2e3a452c9a325062dc242ec8a507124eac1c381a903424f8c42e48a58b422d1c3be91991812463c4578389032a4f945f1912d10bb1b0460d46d18f9a40d2365c6c10d5e32ac83e8ca686770b1c92d8cad24b633ec2f1833b071250340ca81a903420e1c52b8ce92826168c296825b06820d141b28101172247348d68897199a411c3c691ab27cd0cee92d8b311a1e1bcc3d18cfb0bc61dd460e839526ae23844598865233233a4296833b199a1e341c48387032a0a749f2897327ce13d463c86cb225a5144688433ba79a42fa163c6bb0676268c163878d24b6340c6528ce127a61bbc42e44f5872a4d5c48488b311aa16ec45286d0858f0cec27a89a30f1a232c1634889a08e4f9a163c6bb058d1ad60ca93e6858f268c3c6925b07120e1c0ca82c7166e2c7c37786610d6a2ce489687bd11a22bfa35ac78d1ab21a8435a8b3315da107499e8698858f0e1c14e8389032a496c4d193b10bc61e343b986fd0d6e0b1c6118cf1072a14b448787bf11662152163c6fd0bc6268c3c68773058e0e5448488d51112515a468c70f28810b3631887ba859733cc8968c68858f198437e8c0d184a44b45f4846d07ca4d1c16686d5058e0b2a465c3890f7e06843de83870c62504c9d4830f0db63564010857528da505a27ac6bb09e92296302870f0f85))))) (q (q (q (ReplayFast.packedGroup 6 0x289a6bfc5f520f1312e38090c89867024c6254ad58dde515a559c5fd15a92a9e5598aa697331c0c8af4b818bea30ca5bac5f1234d2da601491e896b71e8c91b461180a618425a7c77325492cf602a908e9087014c4214a7583ee45c225dc053259d12e625d87b50971289e0fa8d7e8063111c018806491e305748ea843b203223c4008800321d5282601f906a86531dcc9b6432386520c8c05e49658bbe23ca3cec5ef256d1ab6356879d12ca196c32c85d90bde17dc2fd86050c462e045b48a7516ea14bc2c881070a9e225c82385bb032a065c1c48b3c8f43085c82746bf8bf23782356ca270a2a2d3c3568b9924b61afa356cb4f24b61ab45cd479d8f4228243ce8373173525463c5872f0f791e763ce8b5b12a12e4e18f8fe0969345ac3e047a18f422e6c3ce8b4916b714545a786ad8d5a41f45c94b498f422e6c4a8c6c117311e7650489510f3a2e6a4a8d14716ea259432d86590bb217bc2fb85fb0bf218145c08b69246a29d45ad852f12a2226445684a30a9e16ec2dc81bf09163c624a8c77b12a12b4e07290a492cb2594513cb99144e1b045cd4a27a5a21e6a4b2d2d10f7e4b4497292d10f7a497c8a38b750ef61dc430f8b81261e193c312862712ca1c942de8229230a090c11f8a75169228241cb85e10b3a487c3758a2725a62b4a968c78517361e2c5c986a3171916f639185bca4bf19342f785f716d217ec53a92dd170225943df87c124be1ddc3c58b9b17264afc504822d047e02f439192d0a5cb1e6c5cd52dd8f7e1f0492f878b0e4a2e6c5c992d18d522e6235fc6bf1735413e2f0852d020e153c8278d76a3df0c2c8f752cb84860ef295bc61f0cad493e10d85e70c8948d65b4858f16e948be9178d170dee3202917c6ed0de2320a725ce4b1b1a056475a522d808201c2915cda525c9488e0a392cca43b1dac07f50fd8056043c0d2853f21f9031606a80988103031404051f38f2a16128ebc68f0edd46b611d916ea3231e4c34d51698bca2c2a8b0c5350a7206ea8a0c207037543f609f80fea1b31e54a04432585de0bc419282bea1af32ec0f7498fa51a00542d0898e86af0d5c3b742cf853e0b3a866d3c916510b0e16183aca1931c5c37150b38f224b42858d0b1194a179462a50b18bc617a463850a7834a044c0f650918bc61922845c0a901660cc283cc113034e07b2619c1a71865413629d92529f3302ec7cc5045860e0ada28fc0ab0a3d3f6e106814c905b02dc4164f99815e0cc27bdc25b05793d4e10680f9029512ae65f84ab19a936867a98da1051e3dea7aac3cb00553cfe0b18e35256e3512728c1351c9f00244624d7f81da04d26bac32b05e1058e6ba8d5102c63a0a6bac15702b23592151c6cd0545358e1eb847e9a7f03bc86c90c922f934c627384248703178c1c042d3853e0b4a61cc5f50a86069c61c8cf7a7ea175a61cc5f51872174c24081a7202d337e5b79369193533760d185d299874c942414c85990a393a65ec0fb0edd1c76373871d056d32ee089802a9973011c8664cb78a7630e2618c3110501287e50f8a1b0b5e30c250fc5a90b42287a650c75d0a9916b69eb92230b5a3292508c39b071e126a112c1a3044a07a22cdc59b142132663ca92d0992f17fc7df802b022a157a649c1ef03da08940dd4c8d812648aa642cebf02b2364a3f2c0570fc931be0a4908a98d703dc3b74c658bfe157a627c23125ed2ff65fe8f3f052635fa625c60122c130e62fa85d0939b1abc4e6497b8d5e25ea2cfc9610d5e25a2277c4ef0b3d30de11480bd01122eea619c5430ba52ff6148829b1ae92fee3b8858f2459167e1ef859f1f452c0604482ec94232c045fc459b8b36163c2cd85a914212f6600b802300b2017c5b1c3ff08c12d062a084809467005c011805900be0ffc23241d583aa098c11d8b25077a0e1c1838bfa941f139c23345a78b3a28ca2cdcbeb0b3a283a2c6c59b0b1a169c2c88c3888eb11d48054b21996a297c2c88cd6960330142c88a1883ab44b40ea4a27897a11d68bd8475201d075635d81d4944316942d88a26906f20dc2c785a913f120de580859d13ed1a8629685dd119512c63c8869687eb47040c541d584c62c940ea862316c6476c5fe41d584c617ec3db919916820fd49ca82cb0ee6075432d8655096218140f581ef032a040408c86a1119a30cc9d88b6f0b3617742dd88af1166226c487855307c60e545ec459b992228d42cd8c348d432c8441b41d587ea2c843508785071207540e98021002e429a350c263046a08545a083f5059623343508cb314ba169c623458d944216345204b45a33e0e1a5a0c2630a120fd416585fb22a6196c10a823524b623343508cb319aa164452e48cd961a2c5c2c889fe8d430fd49ca82cb0f4646643b9925b18661a842ee88cd0b2228645a28a5e919b335c60288cd28b51a8665a86a116821e2c6584b21a3324f0c1318b21071130ce64d8cbf0b22291a616c585228215fa609c4672636421a4a7c015129d304648b8460980f2e6c66a813114b92fee5fd8bfd8bf61404452c6530cb6189411442cb8596098c2fd8127068a229411d81ef008a2346468826e914b0b2c4528bfc9803145423348a584c644b409383430bf637943b5943b0f36278c11a88a497fb0fd416544ab88da31721fac127068a0d0c13185fb0f6e1c342b28bfd07ea12ac312865b046a) (ReplayFast.packedGroup 6 0x366421d8fa28b6310bc21a8da28b5b1e8c5e045ab8b5a287c9ef85b10b5628aaa4bc34106865256024812a9447288c54f8c6118a22f8c3d08baca92716a42d78c9ca9233a0431c8e84a1473c146b081611cf12c1606490a2919b23345824cdd8bea33725e0c7a50f4e2f02249d4911cba124c6e05491892e122c6df548f82ba04e2971c0d100a6057c320844f09f6223c4458891211a23144139089073a4b8a83cc4e920f21a44014842a9b17362c685548d83ea15b409c548b898e190421b84faa913007421254878c4a4532a42c8310541239e02683fe818303044735483891613e43669481911a21f423844f9891613e2956c6bb19a104f609e80fe9e430bfc86d4e37835e0e226f8c397255912ee43a84bb0022102a116c22d0cb134be11686549a5b37c469782911a5937c6149829b1be135ce69d8d699dd20a4c6ad4d3b85320a346ae4d399a7638dc1488d389acf35cc7908d671ae63c846b44d73852e0a641468d729acf0a446b344af891212baa3fc04100dd51f62228fa895e3065c29686f115e151ee299937ca8f317ec11a89e29bd30e3c19e839b1bd13d6614f8f5897f71dec5fd54638bca518a941c64925062302a3bc52b0b1e153a821c391053e0c6c8564e299522410c7de4337866e38a2960c12125814d36383934c9c6f0a4c14d8e36a5c30a7c97051e18df24782a3ad09f1f793c86149829b05323c82a39c5e707261e9c10d939aa8e3300412552ad8bce4ab233ccdaf0cf236eaa37d095081950163c5866528094e263d186f10bda23829b8c78b27114606013854123024dc42e85469955a178c56154658bce178c554545ba8b651861548386a8b700ac0d88388a8af0bbc06c8096a1f718a487d545586820d0c0249424a8a71ed43a442d58dfa0b54a2a867aa8a303b409b539786464e5a8bfc23b0ca912b6232846701aa12b48bf5179818e45dc2479178a89f18c48a6544790da2702a20cc9f0b5e28baa1dc5a10b52292aa19c845121128ee2d48a3a81ab036c06a8466a85f08fc32d44218842161aa14c29f0709509e38286650dc5509615682b504dd508e1038388a83b3fd49d454178e4e1b8aa09c6670edd4cb61c7839b1f7a0eb414e932ca81f0e6ca05c7a7071e3f82a04c3d70b92121a6c0d1811b021742167c391059d50163938694813b010c04e5401a4b6293c83e86c114994fde64c802aa3df13ac8f753eb8f1a18cc3df53e9841e0e229f1c78b0e4e1a5a43fc77315950f9e2f785fb036903161e2847110fe0f9a01dc03b01894676022919c92fb16844be521b8a5e486a625c66518954f762ff85628abb14cc2ae53d799a229642c88cb0a7a311dc1ed53cd8ada289a9e5c1f701a21fba9e4c73109d61efa9e1c30f057d45c63c0827522e142b67de839b21594f062fe856498b7316c32953bd8eea17ac47053bb803a01ba714cdc31c52070471a4d159a2a342635786bb0d82342268acd151a221aac6854d158d4e1adc68a53b98d7a34421dfc33f077d4ece0178064a7630a3c74a5289a51205a40ae8eb49d1b3a340b4815d1d4d3a369d88d4a9a8f351c0b48e8ca763057c6c14d479ade057c6a353ad850a0a041aa907aa7571a6ca1486949cdb07dc73653a785b60cd29cec3c7099a10329c5c0fb02a53e0600c8f80a7030cf41c15371841e06ca9b7c21102a1448651290e998ba04c45ae4f81804e0fea7a3c1f521d204ca547cf4706963e024f8cabd13e208745474f9d81a24482785cf0b1f394db612f830d04fd4da6079806b02954d867c3803f015a421a9aed3b5041207a27edc0f91fb54d6e06e824ca6b333d465385a11a154d5e27083d1085544a621b91288e2b135c38a53558e120baa2e9c5ef0c3e174a0bcc179265703cc0a7461d8c3a4cac2e8534b8be22a228cac60723291f363e68e0a89f3131427c53478bce48ca99fc02b02220d0a57ec5f70a2a194a3c3d33f0f0e2bfc360907d15f91e1e3c3933f95f21abc92d8afe82eb0d9c3c790af25ee4c0c82c804906be05d41dd533d8242158299dcf530b110f663b685d30bae0f649fa532589c611fa4fbc1272325233646689fb0b4227da582cb0d1652168c4ff48cd8b5e16a45824837906e2332991c11927751c6e992871b0dc14c6e23e85d0a61f1a44232530386ca0d0a97cc39311c14bde1b28340a32f0cf42f38393232e0e6c40a909f07054b960268f54996f18a465b504ba09616ea204c7a704320e4c20452dd9a1e4b4637d8c8085670acc1538262a59f081c0d952b78e0e1c2c19952a5a0f60a0a942c48b1aad497e215942d00520d541415237898e15b49355177899a0f1c205440781f2101a88cc203223112be257917711fd48d638c874aa43f1c643714d878be2361a746c15d1d193c4602f805b1d0615bc78851e98fae0192441c6651105475627684668f0b1e144c250eb8bc64a8c8758648a34f017c02d858712b514c607685310ae13eee2f28fbaa30b065c85f517d92ce13cc4ab517b91de211c1a84d378bc616849c049cd8f1a017c02d853b0c5216224e5c05b00b227324cdc9cb133527361498d369397272c4e65171867a0e6c1a649d18e120cac3a549cba4fe274435b89caa2bf170c37048838e0a220a875c3dd219313b423149d38ace21b44da858b13a5423e241870726aa45ea83cc691186141ae1cb92849bc307f48be4a2782ae)) (q (ReplayFast.packedGroup 6 0x52fca46440fa796349c01c8db1085a116c22e8dc31b7a36ec341840f0ad215b4a4d8dc4a9bb00e4a6dc2911b61526e1088da8a79700e4a5b52eb860636e2856c38f2159499e90082bea41352fc6d451f78f6a1d428a1c0cf019644be6d694c51a4d202e6d487c5a98a36b417fc15f1b8500e605580b7007236a43e282ff101609fc00d8c4ba936421a405c03909f11f1601c8da9015602dc0aa87c51a4e421c00d94a504fd1f1601c8da9016e36dca6883531f0d00e601c880b1a4e482417f4251900221ec2084039815602dc13f801b04b200e40aa908729a2349a01cd36d1b6601e405b827f00360a1402980ab05fe53140378dad085a00e4348845b1b8e370c6e08db90602132c39a80d10c82450c9e54039816e09fc00d80ab05fe01bc21694c51b5a4db46d9807903e236f46258dc30ada00e46e080d1098e52d425d4039816e09fc00d80ab1b8615b4142868f00de10b49b68db300f209646d782510cfa014c7f48dbb078600e420788730f8a473c844c20f0f7d312e05b827f04c24bac142480b901602ac13d812d00e636d414b8db71b5e00fc1b39086901702ac05b91fb05020a146d7801b210e0a5c6db8db506d644bc19847f9866a36d217fcd2703e202ac05b94db05320a6c6e28daf1b6e36d47c391fb06a60d241aa8da91b720bfc6d68207076e47dc6d591cf06720b5c8448c4b1b661fe43ff837d1016217c8de819d24ce36fc2da850d1b8d536e108820b1b520bfc6d654c39b8602ac05b81552412349ca628dad210e057c00d8da91b6e530c6d8835304fd530e9048d2702aa02ac843803f2985536645b8876a41347446d6820923bd47460b48dc28fd315bc2084745801a36cc209867d24150bfe69380c91b7207c405b80b10fd2371c72782991b5e36dc12c8f87240a1d141aa83490cfa1a246de876f08820bfc6e2820f1b56473c4899209100240646dd887b0fae472c0328543000e23ac2068dc1099a4742a6bc56b1b85393ea608db48fd3349c3f488f1853636d23f4cd2701921fa46d5820f1b8a135ca698db903e202dc0588051053236bc6db82591f0e0bfc902834906aa36f4345876f01fa472c6dd90cf2412393c3e94745816e1a448fd42ff819207c405580b7088215bc26987e511e20c1417c82ff1b82371c6da8db30e8a535616b83348fd3534c69394d51b7a1354a6b87e8a9ab349ca6a94d784b25342a6ac0f129a6349c3f484cb09a237046df94d107a207c405c80b70162349c7c38349241236ec0268feb08ae3d543458c9908451fa6078807703e202dc3f454d3860a36e2a68c2991b5d533e1a4827ea99b36a4a65c56d1b855326274842aa98f097c9b694a500e54b8e17c83051b6a371c07384df21c929262718dc480e7531406f8309050201cc843818d01be421c18494c7050124be068948d2916225440040739b5253146d6949f01be0c2401f80410cf236dc6dc94c9298e531406f830900e637046d6805d1b86117c320815f0d22106c524892f1b8e02f432c84cb0e6a083c9718daaa99301046dd867d298a36b406f83491b8611240af94c900e6116c6de856d291a406c20754c981be531e1b5907d067153166db90f106893f9e22d93bb1fcd530e1468daea4bb0a446da51fd9b620a3492e8dae8e2719f41868db3061236d41888dc700a60bcc8fe88b90e6e1c4a910c30d1b6601e41848db50622371c02982f301a6132c39c9220a50f0804029834b0016425c850882b001e09e2005c00900164a1a932c2f3061236c46dc8257069609e43fe9264a5871ce496145259b8e02ec05684cb09aa135c2688dc11b7a37146df841f083a530c3328c4b1e5e186c29254c38c52409aa5ac2ff1b71218606f8d2701ce370405584c5098e13242658dbf1b7a37146e3857d26ae52d443050d589924352a60c29b1a4d52fe1a58db89ca3223c445908d1ca152f602c80df0179101e8b78406a9770de40de81b2a97307dc17c88c4832701e417f909682f705ec0c9817d1b6d05ee0bd949b0327349c0c98353296f0a4c6d854b5851636dc1a98db0a3970f3c8e544f99b6e0d4c6d4442f81a610bc447873d09f152ae108814ca90b15a46e1510184be09646e084c700ae0b04a558dad01a244bc17787b503de097c6d9807904a200946dc83870776440417f81b30fce52146d554b38996371a897c25f04b20ba406f8309225d52c6a568daea95f037ca56c2971b6952ae06e840309da52ac22f8073030e36daa55c041200636daa54c0d30e7a13eaa53c4371b85171e18784e50dba3b1c24084830052171c96982b8a20307dc10081fd1b5a36a46d58353220152961a98db6a7eb0a4c14c8db11f0e36ba92ed0f11b6d26b62e6902690c34974346483fa41636ca388c2951b5d09de17d873901a6131c02b843905360a5c6938db71b5e43c46d68db903ee09dc8e283c1001a0f1c3f789ad21b636fc430863d09121c446e286c727e909de13b883f052e36bc14d8d271b6e43c46d682911b6236e40fb873901a60bec19082c1098e015c43c90951172425c38880790d8e35646d9483f85360a5c6938db71b5e43c46d683ab1b7109de33f82fb0e72131c13b883ea94705fca50cd27087e370aa4fc1f71b7152761468daf227236daa4dc17f1b6d526634283c309aa104a9efc08903dd49263839248978302f42de914d143f13743a645b18b62) (q (ReplayFast.packedGroup 6 0x1c9c93644d7854a117407c8dab03fa309c6d8805500ee03ec45a801f001e029c26180bd09ae371436c84c7098a36f46df857d0d1a4d5a36cc2a501f236ac0fe8077116a309c6d8805508ba029c00f800f098602f426b8dc51b82426c07086cd9b6a18661478d268c2f1b643dc876e89af13246ab445d803e003c05f82f7017a137c6e042a581f236ac6138db1003e003c6e382a5017e0bdc05e8dc109b6137426c8dbd1b8a36fc2db948508b91346363926d1b6511768fa94d90c310a966e380f91b5607f46138db100aa01dc45a86cd09a2029c84b88b7212a0a942b3813f08ba36f4a4c90e11b7610b491694a088bb159c07c8dab03fa009c00f800f0afa37146e186190c2e16d42db8dc11b7e454427f8ff0854b03e46d58077116a07f46138db100aa13443f688b9105e11746e28681184e36c407c88b5004a003c38a86c724da36cc72c8349054a054222ec4d1004e452c6de8db7184e36c4342805501f236ac03b88b503fa425c3ea909509ae4dbc0aa817f2946117469344d7984e36c4342805501f236ac03b88b503fa1fb44178019004a0d2472c82791b66094c148926d1b5e36d4a1291ec89a303e426b84d509a237146de8dbf20564d5a366c78b1ca10a9607c8dab03fa309c6d8805500ee22d40758027004a49b46d9825706fa1f9c15082a51b6e0b04366817f1b7e349c41980a7101e0a3c0ce8db50b6a121c1b78f989ca3371c07c8dab03fa309c6d8805500ee03ec45a80eb004e00943b7866524da36cc12b837d0fce0a943668dbf1066029c407819d0b6a403c3e1483381f2009c00f800f0986135c26584d5090237146e08dbd09fe40ac89147e780ee22d407588331062203c3f3819d09aa13442da8dbd204e36fa613d4a5184d1a4e34586930edd355e6e080e71217038472748b5a9a6371c45a872712160bcc698c025050130ae013802520e61a4436c8c992991309e012827e916b22d4a698dc6967b04ec80d917691d703e41c448b585e6009445a82bf296a36ca45ac2f3121600943ec828111531a248eb47d981fa0e2231cc7bb0ed21b82309cd2708a218e4a608db505ee184c9d98daf052648146d8461389920bdc3e987d9116a225427b84891fe216d430943c5899613b46df849310de1b341e2948091171e4c13d8696907f08046dc4011899613546e088f71b79000e100805305ee0574001888b0fa61f5443887f7291e04cc2b3800900221ce46e390791b7a131c47581930cfa20fa445c2f710fb114c03240038402014c17b8001000e000c01781331b5e2004846920510f619f44758dbd0d22371c39cc4cb060a425a1abc87b1b7610b432082f7001e15ec6de8057098e522c1e1923724d644a43998739081a36a42b385690912371c33e8dc5155e3b1c6d98db900f207dc1d594b91042088c0aa814d26de36dc07d83568af710b4320857b1b8a1324a54457b87a210b432082f70e7a52a427e84cb0912371c5578ff10b9215ec34694c88af715ec3b7486f85ee13b46df8493098a13da30ac4e9001e11c618594bc88530c2c852440f819205a403242a386020a8a17dc2fb1b6a03843f58303852e36ba17dc4dd01c2003c872806d1b61082610483d11b7e0f246dd83c105f6370425c8493098a370422282f7298a36b46e18641184e13dc447886f1aae36bc7fc8db50e7a30ac8fb865a85f7082407093ba8413139ca628dad1a62108c2b3857d1b8636a40368db10d22371c05181f1041237020f8c4cb03e1028e00782f305f6028a104c00f01c21fac87294b083e307d402982f70c821cd42278e5109f5028ea5e8db480db0a341488daf1ff236d201cc82f1cb1003e9e58d27001e10b42078dc10156370ca3f84431b75003e6e180391b62103c6e0800f099237146dc82111b520d2c1058dad041e473c1048dbd098a36fc1e884cb1b8e0bdc320815f22b63d1c4008471112a1ccc27e8489263a3fc438b862b2991003e6dc840f1b820bdc03680a3085236b401c8db100aa07c418180a7104e003c6d482111b8a18f486a873308e2530c1114471815602dc1d483ab067236d2007c0391b6201542078dc105ee028c0f88303212e20ac1a58279001e0bfc42140a3881e370417b80391b6201dc0518dab041a083c6d48db91b8a535c9434429807236c48fe82fd8526349a17bc0cd01a244ba036c67d041236f42078dc12796349ca628dad00da11646dd8dc30c8222a41048dbd081e370401c8db100aa07c417b93570ace44e405388c5116e222c27b84891fe216d431586151b890bde2078dc1007236c402a81f1016e36fc24983c509ee223c446888b10de21f4462928508e20bf417b8daf0d8e36cc6da825b05ae0ae2036d4c51b5a08246de80391b6202e405584250852468c00e85671b7e01b403d8155028236a459e8db8a27300e4485d2eb1b6122a603d8dbf27d64d5a22ec065000e1032104c40f1b82131c22e8da9041a36ac03b81f1007236c402a82091b5a03446dc8303014e22dc1088dc51b8615a430b445d88ba370a2d9c6831b6111762078dc1098e00e46d8856d08ba36b48fe82071a4e36ac6dc80cd121511762b6840f1b8210dc26380d10c82057c22e880110f62254454841129161aa42d9440f807236c405593cb1a4e53146d694dd1b6a0a346db8daf0fd644e46e1845b081e36a46de8877203211760af80391b62) (ReplayFast.packedGroup 6 0xd2441f90a080e704dc05380051b7a03e46d480eb004a01cc693843b1a6219f42088877203209fc1a491131b7104de0028dbd01f25332039c0051b7a03e4012827f00e609dc6da40a78016371400680051b7a03e46d4801f001e37043fd84dd1b5a02f40fa80e11a4e0574a65800b1b8a004c6d580051b7a03e46d488b501d621d43f2807b086a36fc6dd85cd1fc9003600f800f017e0bdc05e84dd1b81002e0058db1004a029c00691431b6a0c2409b867d050100366dc819d000a36f407580f91b52029c88c880110f642340058db1040615bc02988b5004a42840c9800d1b66104c186867d050e1e3c1af419d800a36f407580f91b52029c88c880110f642340058db1040615bc02988b5033a42840c98744833b004c6d580fd228636d418493ad0cfa04da053c00b1b6220446da9143069203e46d48203004a0a0c389827e801703e46d494bf052236d40028dbd014e371c342819d01f236a4101856f116a03ac09b800b214106760028dbd01f236a407583071b6636e41a587fd2231029e1488db501f236a410180051b7a15bc45a80eb061611740538063802636ac013802500f201ec6d980631b7d029ea5f90a0814b0bfc43a406389ca1b7415f81b1090d004e03180131b8e02946d880f91b5207ec03b80051b7a22d4075801f001e0c2c22e80a7017a52f407180e71a4e36b46e0815d098e52fc42140a78026371c07c8da903f601dc0028dbd00a622d426184e509d6137c3f78dbf1b8a370443d83c70ade529c205406381f236a40528db1297e36d40319143014a36c405380051b7a007c00784c3098e02f46e080e10c31018e8a180131b8e02946d880f91b5207ec0028dbd01d6009c05d830f1b7236cc1a5837d0542029c0ce84cd0b6a36fc3958486802702946d880f91b52018c6da91430025018e03180051b7a02946d8868501f236a41838db329964992031c0051b7a02946d8868501f236a403194bf026d018e07c8da9014a36c4009d4bf000a36f426a80f91b5207ec45a807700a61fbc43d87ed105e02946d8868501d6210c13c82910026094c6da840d1b5e10b40318ff91a4d04de0028dbd01f236a4075801f001e02fc17b80bd1b82137426c8dc5120e36fa052c025014a04dc8a189b91b6904de0528137004a11cc0534137800a36f400f800f0986135426984c71b8e37146e083112136242c05e40a7800a36f407c8da900ee07ec07588b529964282052cdb9032a00146de80f9003e003c0528311014e130c2638d570179029e07c8005032a0294188845d0cfa36a40fd80771b7a014c45a80eb003e003c3f687ef014e217c43d90190fce44646e284eb017a355c21c840d078e36fc6f083a71b660de436e9274814b487434a876d01fd001600280f91b5204dc0528d27000a0d2401290b511e10296052867d000a0d2407c8da9004a53146d681f51b720d2c6d8820904fe116c9108dc084130d5c07c80270032082403780af0846407429f858286af03e440541f181f236a40078524814b03e46d480eb004e0d5c21584250ace07c46e0845b1a4e477c26b80a5014204d4841845689af07c46e08357000a03e46d4800f09ae36d4292c0e71b7243941a58db089af009c1ab842503e2370422d8d2701f236a48a1883f09ad07c607c8da9107e009c1ab842b01f207c469391df05ee159c6d488b501d6135c8e98dbf10fa52da0f8c02706ae10ac6e18425085a159c07c8da9116a03aca6284590f8a36b46dd81f50c8207c409a8dc71002185444a8db50af621ba26bc02706ae1094216842b0ace03e46d488b501d6135c09a8875203200048f444d781f2477a1abc005069203e46d4802501760a1c09bd4bf1b61001607c8da9116a03ac00284c309ce138426d8dc51b7e3704101807b05ee535c850400580320d5c0028dc1026e4bfc693413791e200146e0802706ae1094211801f001e135c07388f70852439c2924005804e0d5c212867d084603e46d488b505ee20d46e28dc31172349c14d813723be11446da87ff203220cc41787d71b620194002827891735314104815f1b5920d617b802706ae109433e84230a7e159c07c8da9116a03ac10184c92142002c3498db086af0d5c69388351b6220cc478445788ae477c8678dba90fb03e426584c91b8e371461589ad281203fa419c025001e135c1848832906b0bf41abc8351002225421694c508b611646d68dc11b76370c320886f06ae36d426b8615296520d641a8db8826f03e46d480eb0ace477c09b483581f236a4075820102661f148ef8d2689af03e46d48053116a03ac013883506160c241838dc71b6236e46d9820100f2135c84b82f71b8221f43408e59105e116c3ff8d2723be456a43ec423084a159c33e91130ffb1ff472c483581f236a445a80eb003e003c05e88f7297a02fc0718dc11a4e36b40ae81f50266210c80c80010fae21f2419c0111b8e1a44140481186121f9e01294ce89af4234415813b221e3962268d0a108e70d2414142a19022217c41a825706960a8418b910881f303e42398db5061236c4a4e82fc88e7530407c80ad0032312a152c66527c503e66dc8c271b62015407c8dab00ee22d4075802503fa0a9422e84d7101e1f9c26184e909d613943f78dbd1b8a36fc44085b7237a0f1c1be84d108e51f9e61387d59b621c560078291052636d4a5e8d268db3)))) (q (q (ReplayFast.packedGroup 6 0x174a5b4039801a349c002800f01420a4c14c8db11b5e36dc872830911d209641aa8353098600e48e58dbb014a36f48b6815500e63c8c6d640a589ce1f0a050c00f061602f4396806d801a349c14982991b6248146d740559b7636bc020c25923950036007805900aa371c006867d014e01b46da830b00821c8405e406d814e01546e38059001e02846e084df00d90286053800d0cfa02846de80551b8e016400784c70872536c18880bd09ca02946df888f078e51ba053c00d0cfa02846de80551b8e016400280df01c236d46e084c70872029c6d8868f052e36bc01f8259005622a48e583c107ae36ec2068dbf212a10ba051c2f91b7100360518db1001a029e05680af0e2900360508dbd014636c434180551b8e53146d68059001e029ca6d8db5001a0c2c07c8dc1017a36fc263843909d60f1c6e2840d1fee2412053c0a11b7a028c6d886830e664974020c0a11b7a01546e394c51b5a0164007800d061603e419c8dc1017a36fc1d482f7098e10e427583c71b8a10340fc863d10ee4254413888f044613dc0aa91e50082421a051c0a11b7a01546e394c51b5a01640078311241630c48fd949f1b66006c6d794af017a421c03784df02aa10b46e0910101461ccc39e87f8814753146d680551b8e137c6e084eb1b8a18f417b84c300f202846de805709f6435444882f5104e36d411183a91f31028602a8dc70c2a36d418180a300aa371c30a8db5014202b48fd94da814701546e386151b6a1a44a6d40a180aa371c30a8db509d20164007806d817a0c44a6d405580b2001402a867d0d0219fc6d88dbd241636cc0368dc105ee132c39a80a31b5e00fc12c91fb005602b41e083c907a202846dd8dbf085a520a051d4af00aa19f433f8dbd00da37043408db1241636cca628dad001e028421684591b76370c32083c509c24394a5640a180de470ca44406d81c23f9a02ac06d1b8201546de84d51fd236ec21983c3081a21e441780a1014636c405382911b6a527490440a781c201640078e5905220a346d98db51b5e439c18382d70a0e0cd2051c0a7039e01546de84d500da37047f48dbb08660f0c206887b00ae53146d6920b1b660c04a4f87ef228636d490280a2814f01546de84d500da37047f48dbb08660f0c206909500ae1c3ca628dad00b200140078699014e00fc12c802b0cce1a541ac87931b5223a49b681f51b6a36cc6dc91430325029e38780550d3236bc05194c72959028e0368dc11fd236bc05080551b7a13546dd843307861034439883101c2003c6d994b104aa439418484d90a0e36fc19a82c1054502860368dc100aa36f47f48dbb0866370c26a83c3081a21dc45b94c51b5a0bec6e281f90ad2453a036cdc300da073c02a8dbd08721cd417b84d500ae53146d6948b111e225484a840d08220f1c2b385690ada36fc6e28da9014e138c05187ee80db01546de82771b6a037c21c873505ee135438794c51b5a003c34c90e51b86522c4479095081a10441e38569149236fa02ac055015e136c2708dc11b7e01b46da80a108363fe4a3f8dbb0972479433c84451851028602a84db1b821cd4a628dad09ce371431e80a10cb233fa050c70f00aa136c6e0806d298a36b42738dc50c7a1384050813b0f6a1c24383870103de2c8c67a8c6d19fa2af41cc82690cc2124c16a413b8e1e1d22050d4530cad01b602a8313015e02ec14882971b6236bc050841b0fd5015602c800500aa36d414882971b6236bc6db803f04b200ac1e983d50d261dbc141879524bd015605194c51b5a016400780df21ce43946d98db100f2095ca4e8db900aa01b46d481f708b60d2c6e0827905ee20ac39c41378872131c1118829295103e62728470814f36b400781f903e637146d584e3080e173431a40a5a98a36b426384eb1b8a529c31e94a8814336d414082590605027e00784e711e2018c872407382ba13e2031cf3901c636b40738dc1000736dc1a483531b52000c6dc402f805e103c6d6829501c636d201cd1431b6a0bdc6e0800f00c2018c47b8dbd1b52532c8a18db505ee3704007806100c600e46e2909b09ba01743ea4039a3be36a48a18db505ee3704007806100c623dc6de84410142027c03980390fd201742d9407390ee406409c834927e9018e69391431b6a0c24a5b4039801e02fc17b8dc1228636d42148dc711ee02f46de84d900720f1c6df403988824712009c1f923e1003607384288017002c02e8db10166130c38a400b801e393c185909a800b009c0028dbd002636ac07e800b0986135426984cd1b8e37146df85cd0c2e121a005c0a71b8e01cc6d8800b1b8a007c0068dad298a47bc366400d8072029c6e3806300163714006813701f236a445a80eb03ea0292053c0390016371409b80f91b5201cc6d8800d116a00140538dbc807304dc0398db1000a36f407c8da9116a00e40ce80a71b8d00e605d813700e636c40028dbd01f236a4075809f05ee450c6e08db503e20c2c183813b1b8e36cc3ff86850071067609b80731b6203e46d488b501d60c3c6dc8db304020d2c87640a78d0a4a1c6dc407380e6029c1848db5228603e46d48db904021c4a053c0f91b5200146de94cb00e60c246da914301f236a46dc8201061a36cc03c88b501d600942684073801637140098dab01fa03e46d488b501d60094006813700e6371c4548063050e) (ReplayFast.packedGroup 6 0x149e2938e0a8a6318b48a6410b8a561dec2d085e320aa34dc47d88f91202226445088c328ee4a8c2b885310c8600dc0fa8157021603443fa91048ecf01a404480e88eaf11a488884668e8b14d482d411f823e0fcc2b04739843a168c953472184f6099238ac33d20a11c4e3ba89628e234e2c893855e8dbb1e3c97883888d9b17840cb88ca8b7714b490b85bb0202519a350c3dd287908263ba82088d0b10743c885330afd1a0e2fd917e8d030e5c5c946798bd6041c7d694768c7b17e49a8417b82f63ea231cc53526ea4472290cc5b0a42194a315c65b1fd2062a30cc7910b09185e1b3933f023a0d0a11cc0bd0c5a1ca411c87b50c7118563158cdc8c271c9c8b986e90e0a3f4a2dac78f06b916ce3328669057d15ee23d8d810a8604ac0258043173115e62bc8599144115e62bc859d0b5230ba2bcca1b0b1e2872292c58501e630b227dd36d070d13e60cb8393042e0e6c6bb8d21270113a62ab87b689cf0c7ca3944e588da2c6c36744e1832e4e0224ac52f091a12542dc90492545136645988ad121e22fc0e5864489af418c1a644d1888e1efa264c6291365130e3d3833d11dd0146029805102e112662ca8e0a8927162c04f44738e861eda238c1651f3911be32f877f0ecd11769f585bc88b71e2c31284578e5a1eea223c3bb077247bc3de44418882298c1c78a6088830e541c88a7888770e641c98ae4886b1dd48cd442f833a21b449b4429836606e410785d08827375c761440fa10a108a206c01b004a04aa205c12302262b5a203c4c71f050fb63d392f887ab328482a43d1898217cc24384b887930dbc1a043c78f161efa1e2cff11fc611821e1c049008a07b21e0c0f725f50ec68e48a42874f0e4c4e28d7686b303d40da435781ea081c0da432981ae010c04b430f8c0e08648ff4309a10a109a181c71922b90c061cd8fbd0fa20ec217fc70325690bf617e82ff1abe0a2c77742ff852a0a246ae42fd9dd6356c1478ee885f71c2492442f7804a00641374071807e01c216ac7a707264f3a151c3e70f6d0a663838fca851b0a346b482990c7a35b214ccf2b052635c2146cd3b05320a346be863d1af10a860918254850f1e243cf42798e121d5a13bc367068109ce024803f031d09c613d8c992395095e97b836526060d7402490f484ab09b41a242098bd60822129c6270f7d0826083896283e318cc637419d917606742d485af190d0746a1d9440833b22ec0ce8cc6839f14247ff419d9176168c64841998332293c51a858b1481066e107944482c3392c0b08e1902ce35320b0c16102b634f20ccc199145228aa0ccc5a12431064e19583b882f716c42238d9c82d3086c6928df082bb346c68e81d08277177c378846d0932486a07cc05d0081037e94490a2818f0e6437f807f0bda3f3a053c3ef278102960d2838b05ba079a051c58f013f14ac1f285e90a99020e1ca832880db0064089814280c704a49ba834480ab09b40948344807351a42f585e7194900c60158fbf07da4f72017c0a927aa039497284bc80274f4c9ec8ca48023081c1a180f52725003e3d287750d4100363858c8c801739ac0e08dd2800f1324063848f0b6e066c409880f11021f8423780070105001625c870b204e000e2f984c0800300e405780ad0faa00146d68001001a349c0078db905f24b8c6da8dc10006004a002c0010072038c0518db48003002c6da800d1a4e0a3c6d8800b1b6a00040068d27000a1c42005c001007202bc05680e71b821f540058dbd001a349c26484cb1b8a371c348809e8017003426384d509a637046e3800b1b89001612c8039015a0034693828111e200e4056800f01ce00446e08dc7098e1a446de4001801a349ca5b80051b6a0004009c00d1a4e23a4a684005800200346938295051e00146d782591b610026056827e800b00e4056800d1a4e0a3c13f8db0800336e401c80a9001a349c00280df1b6200c403c807b1b6636fc12f80011b764b946d780131b82039c0044013800a01e46d9825f00f636fc01c80a925ca36bc0068d27005e002614a8db4800300c400480010692004c6d48201007202fc0068d27014a36d407380e31b8236b4223815d240e0192018c349002636a41008039017e00346938051118a425c410908d006200bc4784031802636a41008039017e00346938051000a003c6e091d901ce36b46da8913075629d46d594bb160900be01c800d1a4e038c036401380720034693813b01c636b48e880f9294a04ec0538039001a349c0098db100c61e440184013807204ec0718dad014e01546de857d1b8a07e40738dc10992370c320800d1a4e11446cf802f017e0144009817b083a2d344c8816882f72e1c0e7816984e22312009c0390276038c6d680e71b82029c02a8dbd1b8615f46e2802f0ace02fc0068d2700a219f43098dbf04e6004a02ac02f10e200e409d80e71b82029c2b3800d1a4e10ec2638683082100c60178871007204ec0738dc1014e159c056800d1a4e018c474867d1b5e06642bc8dbd10c242ea017cdc3014e00e40068d270276037c6d880630f221f4c0718dad01ce370405f80a9000a11440b4802f0062015209dc00d1c9d03e66d880df801a0bf2053c005001e05340bd8152807300e4052c00d298100e601c8db481430c1ca6a4073860e49ea036c0031b5900e601c867d00d900e601c800d1a4e)) (q (ReplayFast.packedGroup 6 0x33c34780c303f6020447f81571bc64234412821f01e227b409c8f9707563df209cc1f70ada0eac7ba40f18f264b34138408183f603b476d8f191e1e3bf46f68f07038a056c2b68081219627b459e8ef706f2186429d8f1524e64bca061ce711da23a946ed8e8103e6059406183ab1d79033e886910703ce4d841a48fe904b200fc02c8e271c6600040e080cf1c3e282472440cf83e6395c730812d01e215b40af8b3d13da397430c853f1ea901e622c8fe9085a1a3c0c68e1f1cc2395c2b681390cfa01e4886902926c238cc1a48861100221ec8bb84111cba13542868e6280f310b47f4818d0d1e387c22c8e571cc215b412c8155249a4db4474827f1c7a390c17983111c9a01e4731820109aa12ec0678e3321e2392209cc259007e3cd41408c31069202b47268e63210e080433f84d502aa094409c41f79d7a15b47c9418d831a1a3c22c8fe904b201640fb924d11d209fc79a8fc1062243cc3a7834320c243c47408f191e1e22dc2b68ccb0d76335a0fbcfe9007e0164886902926c2421c8838e811e323c3c6f68efd06920d0c05680bf00a6056c2b6807506aa47eca288f070082423410082f901fa425c45484d51e350636418868f1fd200fc02c82c1031a2874190924d210e441c05691fb0f2607dc344822283ef0d24160874f03ee1cdc70191751da50c861a48fe91d4a45d46ff924d220d088e3b780fd008107de1a482c1249a4c0c8839407114621d20c6c2150d1e11647f4842d04b201649b688e904fe4d8479a8fc1070e02dc179831102aa063433e86190e9e509c513822303ee3af4076882284473b4c7b28fb51f5603b403c856d080a134c2668fb71f5e0f2c21b41f7875607dc067815505821cdc19088410f92209c10f8223037a06dc8c9836f12fe260c6018bf70fda162c26a8fa8944f3a947be8f751efe4f342b68a2690eb306c35d8c2490473af47b78f931f363d847cb81f5019e135403c856d10e91a3e5048342818706fc07780c30066208a286c03f00b209647aa845918620c4434786891f0e471c2a1850d24e628a650d90f4944f13541284a218ada094250ed24d2051286e8fd8793007e096402c924d220e0bb41e788a90e163efc1ff4a1382ee03cc035814c941305fc1a993608417196c1058652940715648064a0193c6145460849c5a29611820fecba51a0a335c2c58cb483f707f40fd81f504023b620fec9c503e607f473d49c59cda39923f4cf6d0fd23dca2d3c58f0b4d23ae9b6920b0f2649cc93a848511d626ce0d880ff8a8603fa4d6c6070a5e42fc8ca8571032a08540968212801300240374991a66217ac2f48aa292c740f466b492b9256258c505858f1405258e2c885a916f124ae5008b5f0b3a2daa489c4cb2585242e3de91ef0f7d231e080834281ef1dbc1a180f723950bd603c82f5212d111e9258365088d12f62fc850f0ea212f406c88c6920f15a42b58eb8918f12f449584b6897f024c38584be909f213c63c86ff1661213e37e86fb15fd0b1e1638b310de6343a272c52f032e139240fc6f7121120563c7893284cb0aac13244d789ae0eba38bc2190e2d1cee0cb83828e2f168c827460b832e22e21d3c8b9242245c21c1c39b109e22e2066ca9515822a7455f87172699014610c85af0f4e1dc40cb8d77074e206440a881f11fa2014823909f118e4154028817320ee19243ae875f0e76114c066860b0c1216fc1c1838500f6123479048bd8b424b62336c72722e50d3e9f388bd249d0886015866d24a907e61cd833d1522126c1a788fb1206055c0fc80ed144e2144435908d1f7a4e041d6882500f20bd40df8cd3019e1014304822091e31db40a380fe8b6f17ac0cb852d099f412c9c0407780ee16dc2679242810b123c262808491df316c122865491db179c99748c581fe2b5a45dcbc70bce2a1245cc39b270122de45b8efd0e6e3c6a45bc73d0e6a3c0245ac21b268d22ce68285a31969228e1d58e0522ea3af244ac50f0ea1160e29d862915121e348b185829123306c3778c2090fb21f452a86ef14b5220631493ec90fb1bd43768a5290f334149228ad090ef1c9c79748739f623ecc7088da710e3123c06044298852175a437c5fd226104ee30384f30275184e332861290db17e497347d1a27e1f423f4c4d30fd121860af948c908711dc8c042cf8de60b3a41fc5df243520e610591488c3b17bc30e471b8e021c6a3f5c0250fd50db605b9420810307f4040428786da0a1a41ac70b20a520ce16e9066906300fc87a482f8bfa284a415c32b26a920a60bb936890431c0490f481b8e1235d2369c5f10da50ca60ef832886af074c1ab48138f1a513a408c20d2101203e2c888a29017016450447fd8eea4bb23fdc77511d91d4e3d287528e3b1c0438e43258e120c923fcc6fb10711fd63b8881a8e7f1be439f47ef819e29d23f5c019187116c60fe8d3e89eb17a427a458d946e4f1a2bcc5790b1911462fc9230844b17d4112444b8c5e3ac2221c5cf1c1d066e2e6819a887f17e432d44378b9a403a218c76b06c105ee0bd85b1087e10dc2188d9682f705ec228844b0886366a228cf9f08a236520bdc17b1f410496092811515ad1f9e35d8ca88fcb17f47fe47e18c5217c4729931d0da51f5e38491548fab0e6c38a47d19fba098a3e2c773063e4e6a3cfc76b0f7e172c1c44795a13e4e023c4d16306c5) (q (ReplayFast.packedGroup 6 0x544c59021260e016c1d58eb50b3a415c49043ab8642017c02e8a8f069615b47a5432180b60c84756856d1f090e9681093070046005c2a383fd1f12263c1b4c2f306d10e862f5947686d30da42d2859913510da64c5858f13110c8602f805d00b60c821aac99f0d722622190ca8f1d710c4602d805d0862017c3119186860b50941c342f980be01642d084670a2a266a17ac5f70ca50a1e14389850f0a1e6a143c287130249fc4bd42f38c46476a143c6b712f109fe02f805d0cca1c9c97a42718b1e4a8a12cc2951af509460909192843f0fbc25441fb8bee278a0fbc04b27f907d629a8fc283e71dec3be895a839f0e441c98a6c8383070468586bd1885070635886a71881067602c805b031d06662f5810728ed05de22e915c819b033435d8d8f0d8a30fa066c0cd27723122066c6b71b1d01be0f3826303750026219947c800f001c01f806f015a47ec12c800900e20d9c0668177068506363b781658b92138c6b1415f8ade2cf20adcd0d1996339c41f8c76827334346738cab27ca31da09bc46d26cd04ce18b831f167103de3b98775195903c638490ee81d717dc2b240d3a1b24fda068c19d0331033e2b6856b1ef102060678f6a800f001c040800701a23cd43c790d081a30964003818d019b1e4c86840c38a5e2fb2043c76f010b150c2a0802a80f72e74612839b17ad01de1eb91c880831aec63b4007807e421c05691fb01c2001c020807680f343bc3da865680ef00fc84380ad23f64d843c987bc80af1db446240538c6a1f0a019cdd7082600cc6ec40418d22117a019c4971d99002e38581ce800f10b401f80591fd21164069910d20524d848439107015a02fc8fd87930082014c00380f318d603d434492cd21ea0cfc3a782c1022e401487c84891d6600cc31b8e791d3e1cf427e8dd30016021c446403380663aac753873503f900ce39e81fd1d69001e01f80d3210e02b48fd868f00f2014c9b0879300b2096422c9029008203ac33e80bf015e02ac1a49107221a3fa421680f100f600cc0038077115203f42a18635280a41f492d865b24da17e41de80850186372c7098e7d1cca39d402b84c7038a3e0a061c0c30e7a0eac50b8c2117ce166c605846d2855030e6e881391d4239a470b8e990392101a042ce1b1cf63ae475f8ddf02ca034203bc0f101ee43d487c82df2016152c31a4033807e034c84380ad23f61a3c9b0879300b2096422c9029079e02bc883850d04a203da003c0071d82386c73d8eb91d7e3aec6ea8907006607248bc400781d60d2404288a901fa07ec0f98077019a030c19b8e731bba3b3c0038ed4819b37447548ea31cd2070470b40c38c820eac0618e231d96059409b40c387560be448283a5112501de73b8e7d1d0639fc7428e6505f2015ca48856900ed02163c987c280f7016401f80d3210e02b48fd93610f2609647df807591521ef2029c0d326c200fc84380ad23f61e4c02c825908b240a402080eb079e19f405f80af01560d24883910d1fd210b4096805300ea01e403d876d0d124b3487a83430e9e0da498180f704a216cc16f80c3278a516c0668de50c6a3c2c04288b71e1238b40ad8a4c810b07d4042873d10ea2b0410b8a4c819b43e4244900b0c6a3c2c27b888f212a1fa439e81fd10ea2b0452682171e1101ee21680d3221a40a49b09107007e421c05680ab015e01648fd879308b2010402980750d2a3264286876f0a7203f42a1807a810b3dc47b681f71c7d01ee0f391fb1fd2096401f90f514360d0c87c836905be1224805926d1bbe18d43638f0b019a1b045614075a6c200fc84380ad23f61e4c883902900b2010463580f521ea045c87c870b05da0e242d94053825a00fc0699361210e02b48fd879306be0cfc02c803f04b211640699087015a02bc8fd93610f260f3c0998251008203ac05f9107205244342168079043e014c3b680fd0db21a52029c0530cfa0d248e388a90b6643d41bc82c100f6021403a827122ea1fbc7238e450e6a057c49742718402014c138856d03ee2cf4718427180ea3c7477f8f17060a123c4894085840200040428def03ef056c0fb40858402055c47f81f70ffe380442f83a080f7014c0428deb1bfa382403d87ee810b080402982711df638bc78682f900660212138c07500a61fbc8ba8e4084a349cc6ac926d0886499ca2d8486843f00fc0699087015a47ec03c813326c21e4c02c83cf008208041a491072052443422c84cb098e087c28688eb1e2638342578e5a843f13142638e551c123e9478681c908e242dc47f413381a64d8401f9087015a47ec3c98059008211648149107025a03dc3448c6b007e28a207bc7930d2a0d7c02090f50eda0cfc912855f05da1c2c87c40d384b203dc79a82871fd230c44dc874f1a2903460fd8057098e04cc0689095273a39bc70e8ebb0b623a6a068c82501a603447ce821f1d4e0eac75f4133826607dc400887b273a3d8c7ca8ee70b62397a069ce771cea034c17a4223952e2a8c54c8a9b0ff907de510813283e71cf4734873d1d52385c73b8dd11d4607060df800681ef016422c81c103e61a243c9825906ce03da0f9c79304b21a543338616838309640c6c95104fd04e602980571d41033e7b3856d1d3d030e26384cb098a3e9a040c1770d1d01e603c84591fd210b401f8059221a40a49b09087220e0d243c980bf03ce) (ReplayFast.packedGroup 6 0x2cc054833900b2017c005810508ce016c084818b205e161c09ac6c1137d042602e8059030649f2082c00b016602a402e805b00b208540c5833f01930ce46b34065819e0c842c7806505f24b6c02e805b1e863a9c1a58f7080cb033c17c8321050e016c02c84970bd610cc4cd8065042a062c08080c90b1e4304a3b40658642033c14382f9092e10cc4cd80650b1e032602f805b091e3d02032c287072e002c3be8155002a017c02e805b00b2126c1cf849f030612bc71d8f511af63a540848105019201943e987f7136204d47ab82710c9e3d32257c05b00b20d2c1478d50893f017402d8ef306963a0a219c287072e017402d86370b42086c1278ef308663a0a24bc31f1291104618f8286819f0be4143836913d60c7c17c800b016602a402e80590672033c19f8d66819f02cc054833908220da4058805d00b601640c5824b05e627040678d4b05263a42067c0b301520ce402f8059019e11c632784668823151c02f805908ce119427683dd0822142451944118016016c02c899b049e178c0c581010aaa0dcc44c92c9093d0be61b48411092e1044257832105f217ac54888fb1132017c02c84710d421192238c0b10152017c02d8059098d104619084c5082211c2263d47103151046143805d075614544cd824f0b42086c208447186d211c402f8059134e142c23344c586d2252c3518942895f49fc4a24497a4fe2792238c4890a8e28ca208c2751de50eae02f805908cd09c62c787cd04e10c86190836912d20e841d2c6c112cd09c62f582708743017c02c8c0086d30dcc0054355846a41c2190c32100b601640c5810106aa25641adc05900b604840c5435586b6266c005858b206a227c4808e0b06a90d6e19082871336016c02c91a70c0a062c92d810112d204844ac85e30b42251c927811912710c864cd805f00b60854190895b234e4b346aa860512b2496c4b48d370ef225dc4b043218016060c10a899b06420d561b989688643017c02c84990b2a23ec4808899118646544ae919321d62562188c6731c49062602f805b23e5002e810800b031224dc49686a3126249fc3598934831f0e3c45c4189831202c4054841106d106260ce8121031e06244d4831108e1063e02c805b032208d40ce812103120a1c05980a924ee256419083ab0736063c24b896c831f017c02d8eaf1d6a15a475b418980160d54810828700be016c02c8189126e0d6c0c7819d0322040408c821512960e5c2f583a10a5a14ac4e489c10c36161a1d0c3af00be016443288991632154a0c7d0210312002c49b805b00b20e8408c818e874340840c4800b126e093c1b4435b8162017402d835b12d20e6c4ba834306820e241c38101023206541ac894b139a27041d0899b263241aa1d0c0b3016202a400f82a322ce0b7c3e086d7233d0626005835503120e841d28547003e005c257812b068512be4cd82f3124e163c70588fb115a22642fd84af0cae145425dc6c1126912be2fd86050c3e24a42ee85ba874b002c1d0818913360a1c05880a9042a091425783a505e6249a1d2c8c7074912be02e805b06b624741cd8855123d0e860c4899b050e017402d8059033a06440808119042a49dc238858f1c160e9475a8f4b11f60d2c44c83a1127111c61aa819d0232016c14380b100be007c23884af0b0e469c1cd896f0f7e1f041e38389070e21b43b583e706b2171c2e844af850e02cc054914712b60e6c4b78497a2ce0e22247c6230b0d11c602e80591e8a0a4c6c243a58b1e382c47d8903113221ac8369476831349dc2d08637074a0624238848f03e642bc143805d00b2093c49f8ef11ac20e5c14790c4891f16842f1805f00b6161c0ce86050202489a238c1890b4218dc143800b016202a402e805b00b2093448e8e791de23584548834b120621ac14783b283130e942d082870016085410d818906d2247454888fb1132231c00592d9139a24a20c4c05b00b2249c49f811903110e962d085e30016016c02c8e0b0a5623ec44c854f02020e9410a8189123a110e1d58eb4874b178c2d08e0b11f6226495183dd1202230c1aa805f00b2432432440cb83e634da064c0c901964312005c00b07ad077e4e689c8801705541aa90210152017c02c800b03be27048ed883908cd077e81083a5001626d40ef813124ee25a20efc59100b63ad2005c0b101520554122844303a6040410a83a5050e002c0ef845d07121df482a8901100e05b40988a1112dd077e05880a902aa0bcc126400b816202a40aa824d05e602c40548155048a110c0ef8101049a08541d2835520420a1c93b800a88bb16a42ce89a8801707cc4ad89591256415429588fb1206226443594770aa217a41ee895700160a644a687f312cd110e02d805902c10e960aa80b10152016c02c83d7048a049c0b0435586aa0e92219c34b09350f5e02d805901bd0e9602d805907ad0da602d805903210d561d29021260e0a1c05880a906d22484126824506aa104e093834286ab085400a928d0b5249dc4aa8a91120621ac1aa894f0fe610cc4cb85e90532261a1aac3dd06aa1c2c328913486d3016c02e835b080a4a348109307002a25542098235127617ac1b48433802a2a4447d8899228e0d0c4c5810128ed104e05880a90823092c203c11903391016090819c874b49dc1d243d78322037c49043a5802a0e949468d5512aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c00b812b001602cc054915d0f6e0ef4239833505c60d12065c0b1003e273497440358102266c0ab8215019600d479393ed12b225a43028d370ef2258483e83a4806b00d404080b501620722065c035010202d405880cb039307248cc8634839302d405983870f6e1f041e3835b0dae1cc2065c00b02ae08cc10a80811336032c49b89250efa0722065c03502ae0854040899b01961df47ef85af1202230c17e81c9a7de34da065c215136a178c2d1878d139a1efc4e483890c0a0654a2e40358016055c1198081133600d449b89b50b46032c93b896903920e7c4e041c9801608cc49b85e30b4608543c689cd139207243df86050c8a22fc44c91cd02020a2c1a340cb806a02044cd89b50bc6002c0ab8233126e168c10a80b50162017c02c801f002e0edc065878d139a1efc4e481bb0c0a191445f889903be47341ee81010f6e07b489b8462819726d44cd89370b46270479382f9050d00d6005815704660854040899b016a02a417983b706aa0eac79387b706b6032c30283c70f8200d40eb43ab933616842f180b50162017c02c801f002e1e344e687bf0376181469b86450eba22fc4a38899020215340f683dd08c644dc3db435586aa3c9c4ac4355933624942d78a911202230c17e89a902620a1a17ec78d07550bce0058233042a266c93b82f3124a25642d78a911202230c17e8355075727344d585db074346ac3224355873e26a217ed27700ba1e2c9478f4a85e7266c2d09277042a017c02e805b05e61ddc3c6878b1a6e3e347a58eb50ade26ea179c34103920a2e3db80b301520b8c3de84730669055e005815706de101a0abc0b30152017c02c8023002e1edc0ab893705160bcc19a87470e0e2d8a179c00b065612ea145c3bd0015055e0408f2702ae266c1eb828b136a168c032428b81020f5c7938157133616bc03241678d82271a032c34b00c9055e4cd805b00b225a448e89590b5e055c4ad81630da212620abc00b0f6e02cc05880a9003e1e344e6815703762f6c1de93a7070d055e05482fb074904d602e80590ec61d942a7835102ae05646ae4081874202040b392770103020409a41c980ba01645fe416786ca002a09ac9670d8225a2040c00b01020dbc14581c902ce04d4179845d138104d60e481352522345209ac1351381059e0b3808100be01641a5847100cb017402d80591e7e0cfc17e8e8d00ca351a1a5c00b00b601641db92951e7e0cfc94c8d510696364a0e4c0810016017402d805902620eac2ce89eb0d6e277a0b3c3490102002c02f805b00b21a0c8ed83b3138204c41aa85f70caa0edc14381671aa615a46a7416780ba016c0b38411067e12cc0e48569051e3a5a208c9cb1a910a1e02d8059050e35421d9d1db0016017402d8059026a167409883ab9aa23a541439299076e0cfc79f4369820e3852145c4bb126d0206145808106d212ea1cfc05b0885020614583690016016c02c801f002e058406f8081047604ac09a85f7016602c402f805908e2333a145c3690016016c02c801f002e24dc0b080df047604ac95e80818016005c02d805902c2007c1b480df047604ac2fb87b700be017401081311d263534145828f1d160204171826e86e714ac3fd43698016016c02c82410321077e4da83690946077c4e0436993a64a8a1adc70714650d564a589690ace26d41aa89370b220c821aac00b01620164120836f1dc90c8602d801f002e055409881070256388217cc13112d10b0e2f791a4852b17c48c54289a8b23912143c05d00b64ec475341c980ba016c744828b1d2100b693e81c91a59002e016800b00ba016c92d8377049f1e3c1b1424b833224e2084c39507360b0c7de406580ba016414a82891af500b6005836700160054016806506e62662032c015005a0194357927f1329033e35d899280cb00b400a86c1132d013e3d28964805b013c016800b002e0084137837300ca26d44ef835b019e1adc4f540cf816202a438480ce80cb005c010804f04de00b4032810903c71aec4d741098e1202c4054835b019f46ec8aa824a8193165429340658d82033a027c04f016602a402e80590191013e143804f005a019449e805d00b20e844cd824f043635ca032c1210689013e08c8344805b0194016947900ca0464190804f0efa016c02c899b0bc6168482a89011186062c10a8108805b013c0168411019f1aec4ed404f805a013c06741d78a462f62082c0930e160bc2067c00b050e0dcc18f89ea809f151c02f80590046005c23384650a160ffa016c04f06d20194190805b00b204640eb818b020a06f42a38155002a02cc054805d00b208d44e980cf2116350c160927f13ca078c13a8df5005a35ea0ebc04f06d20c8403281050232017c02d80591382161ca3c818b1336178c4cd82150c0a017c02c81d710d2230c8ea864683af085414383b321720e6c4a989750e121edc0eb8388820b1df40828215046a266c2f185a120aa240446181098c9213b41d541058232016c02c818a809f013c0328321016602a419c80cf8232002c1b98547050e017c02e805b00b2062c10a82351336274c7bb8f431d4e15bc1a592a70fb60eca027c05f00b6033c02792cd06d204144bb89e4820b033c1b486ab13d5013e027800a819f0c8403281350efa017c02d80590b0e0d54302805b00b2266c69b8119258d019617c80cf00ca) (ReplayFast.packedGroup 6 0x313a263c00b1ea9131600590d68977002c64b44b38016219a257c00b0a0112860058c36893f002ca36449b801613fa24bc00b15e9123e0058b34891b002c6b5448b8016439a238c00b16d1117600589188453002c11444478016460a221c00b231910ce00590f68863002c81d442f8016244205ec00b0179104600585048057002c015440780163efa202c00b1f810f5e1a282df070d0f56335941087670e247ed835e875717cc54443a58c0e149a1d0c77b0b1e463a1cfc00b11490dfe7fe913f03a90dc630f85d3168217521b5c6fb11d90d6e38c819b05fd0d56808869e86974c7472943478bea4692190c6290f7d0c4618886710cee1fea17ec61f0ca50be62f7861f126614843b5861c85e71c1c82942e38c0e0d3a151c27509ad0a4e19787508517096c41042878efa4f3a13fd3c30f7909c638c8707033a12843a44257812a0074807424b8e06505a0e3c08b037603d48d641c38c0e071c96c9069112e070c44441c7838e13649f34233a1ea16d20f9c39b11d9078e0cb879483bf1e3c12b41d78e16024c17741cb867a2d6a0c8d25b032241f40e586bb0381072e83e8c4103931abc61e409f8cc211b429683e50bbe04dc04f87fb113a0dfc97e419d8e021c64370819b8ed246820c8d25b01990626005878f088d059e012943e82c750141528ff10c25058636b87b6826b30d45878c4082171e2c39387bc81bf002c042931b0055033e005910281971c9c44140c58c3e1eea05ac6c1188d02ce8d0830321fe1da41c4819b0dc102c6380923481531efc3b583c70f820e1c1c481b1035e17bc2e882a324d21c1c2e340818e06414a032c61f0ca9017e837864880bb1c9c92b405ba28207ba02cc3970bc2232a01ac00b024632ea011c0e3253d0086079814c802b32f40a6400b801600541b890210029007e2958712802f0dbc5cf4015802e4c1c00b8015019d005e040899b0042176401a8017003e16543bd849911f6240445688c3004601642fe85ff0be2248c48d89290f4a181c51c8fb9232a40b40e1848d22d1016601a8023003e005c040899b093223ec44c85950042176402f8059124a2c649514023803e005c040899b1e4e00d424c8901118623ec44c85950042008c02e805b12ba25642fa824a80b7016c0988eb506960a1a02ec99b016202a42ff85f1048e250410c8f1120ed008e24c8901118623e4450859500160ea4303852f20ee40c408589390bfe256200fc0170ace3c9c01a80210102266c05a80b100b624dc4b485970262007c4e486352429007e4cd89370b2e17c42fa89b50642252a00bc017138200d449b8081133635544e689b51392007c4a580cb0e2e25d200fc017138235544da89cd139214b401a89370102266c2d1878d0042176430089a7003e225c44c9047117e008c9f785b908da46844f44023934e266c4f593ef1f75007e00b89a7006a24dc040899b138235544da85a3004217640ef83e513bd005e79380350042020400b8927123a35544e6892512521fc454888fb1132128c00f860112460f94496401f9aaa24944e689291336226445e842d0fe2128c01b88ad10a214b448e877d0ee2176448d86030196122448f833d07260b540cb84c30cea4f9c1c289730c121b240624017806a00842ec8081133602c4054805b00b2007c00b85af00ca008c2fe85ff1aaa025c12381b5136e24fc1c4821912de01440cb8d2902b23992011c081133616bc0328f270042176400580b500ba016c02c80230166180423f80df12b607cc4db899d13523f7c3cc88fb120204040b188991186058410a84a3076e19242458da081bf008405986010102266c2d78f270bb2037c4ac895702ce4fbc09a4167917e230444c88fd07aa0f944af41358b5e190c8be927f0b3d037e2d78fdf1202230c06f878d0bb208541d040df83c6037c35789c324fe059a06fcfdf11f622b444c88f90efa16bc3b8852d0946037c9f683890c0a1ad206fc845113218042ec80df098625ac1f2897081bf197409a827501be0f944bb89d481bf268413f91e3134902ce040899b0b5e00d405880a900b6016400f8017048e04ac79f40659e4e00d40108081016202a44e685f512b602cc1238064816702c4054805b00b217d412380de806b002c1b78405080e020402f805b00b206440ce8215020202cc11985870c0a00d44da894b1336273406589c912ea065c6bb88ab27cd00d6040800b06de101405982330312016c0ce810100b2064410a8407133616844ac893d139a032c4d5896d1aee479c01a40b380160dbc02e80591e960a4c6c64035952216840f14021806a020405a80a900be017402c846508ce0fbc29180210e8e359a010c01700424b4c1374035810202c402e8035016608cc0e581c905360a4c0eb8f371e85075e02e8f4a839302040598233006a017c02d8059003e005c0e4812b1e7e24dc48d8925124e2c6413841cb810202cc119828b010202cc01a81cb03ad0a2e02c800b06de3632119c9d3288d075e05880a900b2091c2178d64839702cc01a80811336016c02c801f002e08540eb812b085e1edc79f8d191a8a1bac49b891b124a249c2f381cb0ff9075e10a81c98016016c02c836f03210626005805d00b60dac2188188816700d4040800b01660dbc3c6800b00ba01641e4828b17f902ce05880a9048e02ca0abc3930b6d01461c980508167)) (q (ReplayFast.packedGroup 6 0xe366cf851b23ee316a1a7c517210d040e35d8102869310442b680bc8677116c4a8861f0a8d0c5687a835c862303d40dc41738bd614ac188416382c633142ce8a4c82c716bc2ca8a3e8207040c8a387971a2a06243608ccb02c629542ce87930ef605cc56481030ee2306c1cb87bf0f7a181430f872719ce339468685e10a5e3f649e786bf18ed05d608b802a82c705d43cb80cd0206254422d81730d822b2460d83970f26332c10f89330bb217dc2fc8ce7195631dc3d287fd0dfe38e459780cb02c5082629582088537492c1b186271fb605341c6802524d9087e39e84110d9107362ce858f145905ce3cb8d1502061e5c066845b12a208a42fd85690caa189c208410382062c720b8c389022b3f6c1b141038f2e345436081030f2e03340b88115195605cc2f18797019a10748118a550ee2501419d821f05360d140e6826b04da0e3c069802b179a0694478429b8246102c3ed827b2321073668687a3204629541a281cd0eba09ac13680d3005623c49628195034e181467388e50e71087e68687a3165e4e549a941cd843a178c2d78d37279e18149ca92c50d1d05c63608103204629542d78ccb043e12645e689011206201c461886b02e205ce0c48c1a82e3408c52a838f043a46541da90b919ce0a6c597817302e204040968345039a03fe0d380fe822b17fc299855d13ae0fcc08a848e843f0e240d4c195035228e467341cd84da09ac39b4103963a0d3c3cb86c11592033468487ed06ca0d9c60d8a550b5e208c65583870712065408181cd02020d1412d8315284a101c10f8e38862b015403193950b6e4fa402e41cd84360e5c8358819103a2014434817305360ed2081c389032a0e1c2d7821b072e179c4ee83790ee20d2448a87f5039a21ac404810102060ed41d790b9068a0c5418e829b165e096c136817108f6101c0968d0d076226cc3d18ce70c224d1a411c5af0bce041c4a387f78d7a41da3f8d05319cd1fb61a0834300921e4c1c4838706be03d412d92ef0a4e021a39bc08507611aa68429190869f2c743f88797019a1cdc36087ed1c720d3c895884d0d510d3e39b8797019a1fb49ca8189069d1fb63cb80cd1a121fc43608bcd07261e9c2f3877107da2c2c4328ccb083a062460d821b21722cbc1a7805528f6488c29342e3832e0b8a39bc7970fc61c9c68a473584361cda354cbcd19961cd4673447b80aa3424152940504f6101c349434f8fde19e423d8705069d11ee3548679069e34243f8866d054a5014393942700ee10743498801198209243f6847b0d8231da3f6c545201a03f41a282dd066d19e6a3285eb15750d3e3f687f70f2e34243f886c1179a21d433c8cf9069e339a33cc5f31086200443e86792576332a400d24d06ce1ffe2178340869f086c2d08717032e0e9452a834f148a332a3f6ce390fed1aa63b8848926ee1fb471c87f719562aa453e8bf11766327435484f304361e9c653946320be45a4a49860519124fc451647f7963a1fc43608bcd15061e9c4428101020e493452a47f18d822b223f7c6c119551fb62448d090cda0a94a02869302ca01723f4c39727791f6e1e0937c8fa714f429047cd81ea04aa3e4c707112919d6287843e8b030dbc1a1441f9ea6161c2c0841f2345011e02380930ce90d561aa91728b7f0a7c2df479b8c0e40fa3ccd20105791e5610d815d80fe0572059c7190e0202ca3c2c6070a5e40fa3b2d1b10e320c0c87f8fd710ad1d8e14f92b28e2b065c29787148b7f11b42978197260a16fa39ec6271a5d032630280c88e6f16541d24735832e28e238acb1b241d1b6622185688daf065c51846d1a7921ef216dc389070e17dc3db80a905b60b7c1de835706891b26a1780bc8d8f14cc29046bd8c0a0f1a35cc1971f911ad63c585270edd158e2b186ab868a1a8629c85370d1f09b4135802a8d1302b47fd4683815e02e4122467d8c6202f233ac5ff2326157c29c805a8ce71cac38646718c4e194e39887c088af094c0dd41f78f1a18c422b405b80b607b2023c5ff2326157c2b285390a6e0fec0fb804700b5191e9f581ba8c131ca430440318bfe024c0f681a505420d1413580308c8b44741a2464187360874938871483ef07dc1fd463785761f0a30ec7270575186e0498c928c330a7c85646179fb64d72101c1272831057e00a836281db080c076815e8c13151c11480bd01b645ba2e4c6270b3e4b2c26a45bd87120e1c2de832f065610c426a85b70b8f18b43e045bd877a02c412380e5015a09e48cf82b90b7710341a2459f865e167a2dbc1b506b216c617b83448b4b1c248d8865104f1167e21884d511b116663df941f0f7908e61b782390adf1e3426842738f3e49a42e8423983120e1c1c4836f079247041dc83bb06860b5c139825b060e08ac11e811106ae00ac15c847d047115b6121865a8ad7090c05e40a98c3e02a22b4c5fb073d002e00592ae810f002c04340858016021202bc00b00ad034e00580d28443002c11045678016242a11cc00b0471049600581248a97002c30b44d1801613421e0c00b0781151e0058a068a4f002c56b452180162bb2205c00b08150ec600583b082ef002c0bb450d8016472a282c00b25c900c600580308a03002c5e044ff80164e5a27ec00b28b513de00592d48647002c19144d980162b4a26ac00b0b79134e00593c4899b002c87e44cb8016) (q (ReplayFast.packedGroup 6 0x18444bc87a712ee03243b893cf0d7651cc3be8a7284571c1c9f9890d0a160cbc0bb897b06de08aa4bfc6bb28c9251e3bc894692f71d5c99388c492f31aec3578bc892d31e5c4b444c18e0e142c89585fd07de2acc26093572131184635d86108d7314b435c488f8d761e5c4474827848e209a4bbc6bb10a925d62ff905d12e71e4420e85330a4a275a4b8c6150a762e049c8496f87ca1fea4b6c291059d25ae01a834292af0e541c7895692d31aec4b490250bda2aa24b4c5eb0bd22a7a310c22f0c411bce3798ad90dde2b6a379c6f30dfa2e324b3c6bb158d22ae35d88aa92ab25543e4829f129925961a0834305ee52524b0c6bb1569257e9bd8a6a92bb0e4435d8a6892b7032435d8a7292b302dc59349578d762b822b5c51513c6082c2b544bda7f2101212bc707097a08bc84782570c79255606486bb1675254e06486bb16ad253e20d86348cf3519433c8c9c929b032435d8ad8929714cc08f90f3027e1482452cedd11491f2606486bb17191d8e19e87628a1f086c85c447588f61c943e4850f20820cc431e879d08e925263d387a317a1251e3bd877d16e5000603f8000928b31ec4a28b588bcb177c2f28cda928b2be45f28921175d250e28982ea923f247c0e449418bc64f3a49fc359071124f649d8aa10bbe2ada49dc5ed0bc2319a49cc78b07121efca0e87bc926f0d141a0812106ed036e06d9332926b0a7c03f8df8835717b42f08b54827b06ac09e4931956a177c54f492f8bc23182496c791228900060838000925724cc22b492996f632e48d64927867a16fa492c0b71689248e1c7839515c1248614f8e28923f1e5c83e80cc892f089c8d843bb847a125a115c3b9077608ac218491da6b600ec0f7491b8e5211fa48cc78f070e482c0b8491598d604aa489c045009207ba488d4bd0ead242e8fd83628aef15dc3df48bf8d5e22fa483c8fd120b2abc87d48ff8e4a1f8a47ec62922c9043e08780fe91d7128c2a685e918cd230624d88c108c523a60798362817702b405d85228c43188432b48e58b42163c62b48d985720c1c94948c591b2304a1b2c8c50d5e0d92462c8c50bd21abc63648d9a9921d22465c14706c523163578c9e91834d5c25c48bf93e2085c10d8a4a8a274ccc17645038a26140c05e429b8f1e0e1c6ac829a91734ce459583951992341c6398ca70f462fea45bd03918d5094e3c78252839b073451d8c8891570e541cb8a68914b48ec01d8468914717a49e74887910e322c2ce8a2e910f16a42c78a3c8afb14ac9b1456d800e1192264cae707222e8224ec80511290d962f185e518a5087e57483911745064e85e8d06821b1c643f14103a0723262064c1930ada040c3b881c9019214543c7924b2342451c58194870c0a189c30f8895017a11d435d861110f6219c3578d0719c62cac2979402819303242b681c90326040c3b8810d11261e3c92587e323422c0c30284eb27d2201444a82630d760d9442a8611043a1abc6838b2b158a1e8c3798397268d0436064856d0392040c3c7924b0fc62c0c27593e9100a1354034846908ce44442be85751a3e4eb408640c98ada07240c981030fc6032428a821f0e321c8c39286bb06ca1abc60b8bc91a0e0e3c3d3829910ce1bc424e8ac50bf608a48a981fb19922fec653449d893a1dec8a3887a893b17b49e791470b3a21ea10fc0c90fc615b40e4819302061dc4a3c82990e321c8c392878f1266087c2fb86bb10ce1abc60b8bc9158a341c6718ca7071e2bc2064c7e3032615b408187710192224c38c87230f1e1aec1b288550d5e305c5e48d07043a0e3c3d3849d10ce179437888a2893b064c2b686af182e087408181c90ee2243418990c50ef621ec9f5912b08ba329c59585e30de64d4a064c1930fc61c3c2b681c902061dc438c87230e4a1aec42a86af182e2f24683838f0f4e032443385e50de245a4484890f10f6235444393eb0992201426a8ce300d23f442368469053a0a7c1ee8b2b093a1c24196807d05d903260c9856d0d5e305c3c78103121a0c4c45287ad0de62cac7ee845d158a4fac10d87bf01923322452cbc90ee251cc8118ac4914746ac91948958e1211743a848938d760d942d78854911f1abc9ac46118d5e305a220c4410c220e4c1cc8ade911b00a400e826e9113482c8fd82ea910b09044f148838d7621ec42a937716150d963578a508327040c1b2819290f71abc66441938326077a436c6af165521a66c384e31085219e3578c7290c31aec9bb485f8f2e1a8c95648558d5e33d2362c2270bea068c92346158a7618520e8c6af03a1072635d86c50391210e29a85f1108310a407a85d6907f02bc8434831880e1dba12bc70704ae12f2413c4310779209611783ba8427052410948238bbe2a9203cc431017a090c03c481d846e07a2274c4e90edd07d61c4826303e9206620391c690130fcc234803d0ac92016283851901791ff60c284ac8ecf132c05e845d0ecd1fd620b85450d251e4e3c986bb0fdb2c5464e47938d763302192c01b06491ce617b8544864b09b41a28043064917562a0854309024b3c2ea4471803a11c2364cfdb07111afe6c881908c971ed432587488d1f110c05e90e30e9d05d60948174824b17fc3b681250abd18461cb84408adb41f408144758e0e1f2406c84748ad300d40f744998eda1a2c2c4447b8e0e4d3a1d8d3730fcd) (ReplayFast.packedGroup 6 0x1cc028850b226a0fc41f4800d04f2024c30080c90f2e2f8413584c712d613146bf9003204e119a06ec07300a2247c83e83ad04f2184406e8979045e0e3c1d88d3306ca223c3ae40dd8e124fcc06e43ad80e6014448f85190a0e0c4c48f851520fa0d944478611075a25e4117838f0eba0ec635d88670de21abc68343ad923e0144283851900e62c9411341a187120e1c0d082b30179037659288948107107404180dc8627125c11342fb871e1bca16ac77d0ef22e2a039c051123e01cc05580af0a322252149c46708d2105c1ff407380a21c2448f93f300e5095e3848513105501ce064817700a2089c48f87970526095c28a80f10c4e08b41bb864905aa0e1c039834085ab014483e861112f20e3c117891f01e20c4c28a80c9128e41548628903042a21ac3ce863d075a1aec51189690eba0e6c37886ac84af0144384907d0c2207340648947123e1e4c4bb90550f6e23ec47c8901115a228446182571c6e4fa430189ad121a2584189821b072e431212bd0551202230c4bf80510e12247c4bc822f071e4f3c12b8313121a1d4435d83b109da219c84886f10436259a12bc38f20aa240c43583ad218a0e6c12b4293a0fa0734195827901e2243427691b10f2625dc4b4821525050a1e16b838684af086c4ad423d8d5e2e2a113c70908ba13543a5420f84da04741a241d18ffe0d0a0a0c76d080a1a6c135936d068a0d043fe82ee81bb1e449f48387055210142c48f530711020e20e814127d2161a03cc5070e461d3a028c07920fa247c06487970106014413185ff045e25e44bb81d10c22255c107933901ba41743c685330aba275c44983770f3214947af8feb12aa3e44143863f2611083e383850b07de243486390750661074683e891f00f2020c0288263024e104c0e89155041e1c1c2ff80af0a0e1c8c3a783b705f607bc8b0920327b907468aa820f024e10c40e893a109aa506a107c0ab044e083c17d41d18a6a319206ec1cd12ee1aec8b4886680a3247c83e807900a2020e28a914705ea07ec2de87570c4e037448b84d51bca1d3c3b5856680a301e483e891f12ee01444498595039a1e34299811f02421912028c05120fa1844064879701060ddc12488bf1e09020e028907d0c2222ac48f807909824ce406487970106094449b824105ee0e2444193eb0369020e430861111564ce40648771045e020c4bc88f50efa1de412888db12a61f244a68b7f241e2e2a028c07920fa247c0288515228e07ec2fb85bd0ad62024801875680a3247c83e8079098225dc0288595112622940e681770a3208f419780e980d203a20e6c85f10f5014648f907d00f213040e687b500a20e2482c838703a216dca11820f841e0ef43a187c083a3074439185c683a31ed42258535104e074428c8fef0e9e1b4c3dc93a880a34ce4117897920b225ec4bb88610192220c9e789d70fc21df43bc810112b628140288b7e83a31d0c218862f0f81073683e891f00f2130443093f3039a05dc0e883891a560e1c1b680bd00160ae410783bd00521f048b59059118909063d287a319ca1a8c67541d1819241f448f81cd02ee251c03c84c1267208bc4bc93cf05aa25720e6c51905250606331846d0ec501e683e891f00f2074428a9479228e090412b8181233211d40e6936518a2177c64a41cda0fa247c03c81d128f2451c28a824104ae060423a84c9233203244a38ce5039a4ce40649055279e23ec47c944311ae228433f83950f0e2b644fe8b2d16262d842fc467f942a2fc45ff8b4717c630645ee85f98262198c23685730cfe1b3a264c8b9182d11d635188870595060606489470992073423a905511f621442fc81810bd21e1c5ab8be3124231d22fccbb30bd22eb223ac4c9039a08bc99c847489934ce406486a3110e251426485e90bf1132611784758192251c041425788ea09067c585c90c4e189410fc4310e9d074683e821f00f2098c117912d26721aec0e880c912f20d94379839110d9087e83e888f04ae0902041d05511f64f3c04189230991020e351821f071e020c57145f9976a32bc5b38bf312422c22120d07d0481095ea068078848301e4131822f12f218441c7912d26720d943ae422f8f4e1e8c5e58948845733043f6418196ca32a4583837517e101e6064879700f206040c9c37712c9060603c891f045616f428a907d228e1d5c03385f90f6a278c80181810685026e6c4834480f3247c11585bd0a2a026c3da81930e9e1c942e48079045e195a0c9c4310e86189c3e0409ba0fa247c115851504821f9c1c389790b7a095c3db87510bde0cbc241809b0d76219c3578ac51656341c0c989348fcf23643acc25b0b750e36311838d02ed192635d81cc8bf31d44863882d297916f631287230f8115ae2de87b507720c9c2b545bd8a2a1d4441284308483145444282410f6a19642e4934284af145438385f908ea24349f9832f0862188412b422ba0fa25dc447897f04564ce44c089790b7a1844455875d0eb21d843d1905512ce1f9c47d89010436226446186490a9e13b41c3810111b2096c1a245bd847216f44ac89250b7526063d3875d12f70e4c4ae475d81921bce9e7875d0efa1de49ed895326c62e2a115d07d123e1c1c48686f3045620b43db85f312bf16dc1c446f3923e2434189907d12ee25fc44780c912f208ac220861112f6257c98586f292f7)))) (q (q (ReplayFast.packedGroup 6 0x1b043e58067123e1e5c68a8875072a0e5c1c784750bf6058c08c823503d206540d485a12382062c5f08007024a0e742c783a120aa22bc47d8899039a4a0409c82cb014646fc0204139965e46fc09c41cd8d762f32092d05b274604943b584590d3506a68a3808282c71e5c03980670d8221d41cb84750192020c3e587b104aa0ddc262839d0b52415447d889902c61684463947682c7032404180730d821f2c0338797123e21d41cb847504aa0e7426285a920aa23ec1ca8d15075a07340b182cb165d058e5f0826b0542089c0b1408380e6020c36083ac810701cc3cb8d150d761b040398cf90106019c3d8891f0192095c5e681d11592046413182a1068a09ac1208227076a16840d4838b106607b40f385f5042a0e9467341d18f6203241cc8397165e306c107905906de0ed41ce834303a22a44080811107a623ec290889928ee168212bc38f0726306ca068ac88483101c82d4227883a1e4426684052825056e0ad8a81072e2e82041c0730f2e345403986c1098a020c35d8073063a3f7c47c88a10b424fec48088c30b5e019c6738227179a1fdc8cc8474844f1e5c1c78391072621d459784750f160f1c4a887bd09d618bc27f4083923e01cc03386c1098a0c742d78fdf11f607340648797044e020c23a4227898a3f7c48088c30b5e1fda0e6c6bb0f221074064877d0ee22f341c88393165e11d44ba8cab044e073467342278f22226496c852d0202130c1a2865d04d64c7a041c2630542020c0b1879103ee144427f416386ee2f841a1826b02c50736314897082df4cdc3b7416388161f6a0adc38f07262a32033c6c100cd05062fb89728237199c20b83e90a824f4204bc0ab0d89019e03983ad0282019c04b8073123e1e5c18e8d1504ae1e8c08d86eb0f5a38e49ca86bb2892024c65583b515221ebc295852d0b424aec673411b863a1df40ad811b20ba029c2d091690081056e18e83b512820e720a0c77d00ce025c039891f0ee20bd40a0812104a2029c677893d1c72238447d905512960902033d147123e025c064879702c6056c08c82350bf645bc0f491c12646062c0338be102de4e8ca24905b080e09ac901416f82b6247c04b823500e616841ce84510b4d056e04b891f00e61e5c3b8825708ea34543d181cd0242094425b80a71bca24ec3b58909208e46ac03986bb02b5058e82c80730f2e0dbc4e781cd1a29025e039891f0192089c0b78403076e25d404b816288071df40b1c22702de17fc039891f024e058c71c939507de158a0b1c91f00e6089c0b784030bfe049c4eb81630b42095c18e87a3279e45a42ed804107de0a542c3440382de089c064879704ab17fc0938203235e03ac11d91ad12521edc9ef84b482df089c0398797073a34541d68257098a1df43d185a902de0c742f18fdf08064f3c37593950d76024c3d785290a5614b42d08ce70f2235fc3b78521081609520b7c0730f2e34540b7892d0b41100e12b87a300e60eb43be8e39114601020b7c073098a16a41d6891f044e2a44480880711f2228447d88990efa1e5c064852b026215c42b986050806169c2848f8b06ee0d0c08085511e9e05ba2d3c2570f4601cc71c8bfb0081161e35d8ce687a700a41e98404844f01cc2628475044e161c03984c504ae1e5c68a891f01921dc42fb89730b423f1447d938900821576284855c8b431aec665458780e60eb412b87a30efa0c742f385af279e38e43f29394896f17dc3758e390a120fbc42684b708bd15ae0138480844f01cc1138475073a13142d48073075a1df4083807315224afc47d88990a9e15543b093cf0dd638e433b87f0844f01cc11344c58d7629520e6c6c100e60734113c4750bd60e720e6c073044e13148a380730f9615ac0e693ce8ad701cc3758fcb1c71089e3608141844e01cc1d6877d04ae1e8c1da93cf04ae01cc0a0920c876b0c742d0839d8d7632aa18ec6bb19f1095e03986bb1a19050603983ad0efa089c48f80c90dd64e5435d87ef19f2095c2d08a910f221074480814111863fcc8798605205a493c2768891275e0dbc414834284af01cc1d686bb19f21fbc71c8489044e247c2168ba519962a4447d890112062264461886b206a040412b85811121095e4ec89dd19f2095c10d924f075e0ed4307860d073a0c7486d45679fea1dba2aec3ef014e11a448b843e8a4b24c42f6892e896f409c25b4513848613264a880bc898b12ec67744c18b4e323c2d48a3e89771e2c49944978f46007a23ac6bb1591112e314933b236d088e54d82230bda1784626422780e6089c3598678876f03245c786a31729088e3d487b11536208c11143b196920ef21d6c0c90d762e3a1b2c3c70c4e254420841cd8d760732120c6bb04810bd60398d0884af33e47648ac8848333e42ca8cca844f089c55585e71945089e2f185eb15810736655858f1995025e3bd877d16ed01ce48f805100e6025c2ff81270ac60fcc1f5834501bb09ac25d409780a241f4039870901921e5c43791bb1a56025c13c87510c220cb40bb83b10482220c1c78979050e24da04bc07300a221bc384891f27e6146411380dd0656274412b91b128464f0c00d826b012e206a06ec0c920fa247c03980510e1203744a384ed0f6e17644378d2b237618441d88977048207344418595072e40b43038960845f189c17a40dd8a3205da039c0dd123e) (ReplayFast.packedGroup 6 0x1acc54147e19fc2502c1cb8a848f2732143c947db87d605d2260c4c116411f4e68891e118391f2e18d90ac8f43295c6568ce9179e2b2c3d08c1c8d671acc0ad477b8ef6297a37bcc23072e2b3a362c6c516721bd459844ef89de0f7c7d14395872a1bda32dc5f90511091628b865a8417082c122865a82c704a40b147c9979e0a7c59846958d2a2ec23d8d085202e50b23d7c05b01321eb605581ba872b0e441ca8ba68f5332d400f8cd68f4b32d42ee8cf282c30e241c381db02c11bde572838f15d51a565f48b5d15fe0dd464045bd996616f45db43db8cce0f6c34a4549984a0e3c5eb43e18dee0f84688443591ea10d471288cf0a910b2e33382ca8f330e3c9b1471d85de07943db443d872e29b2116d3e90459002621e800888731c7437d86fd15dd00260048fa308723e823cbc197232d1e4e7038f971f2a21c46c943e18dea1bec64142eba8ae0baa1efc3e107be32b238ecb070dfe31422f0c8f326220f8a2d4c5a919361784556457d8ed21c721f1ccb3190215f466a43df87be0f8c63c43e187c20f8c62a479199ae32d41048ad08f0f14243818ffe87330e641ca8a928efb086410b8c148def1bdc37a8c7882c7101c0b1477b973a04c466b477995462ec45ae8c6909f22fa238ec7010e3a1b823b8ca5d13ea29045238a0d14ae289438a89fe8ecf2ab45db8b0d18aa326c2ef807f032e37223b0d36b0e251b063608d0519ae165c52f475d88fa210a3adc42b08c10b363c687290599055e0ab8cac8e9f1e943d38bc28e8732d452f8ad119e6413c5eb46f9996a2e744b18ad08de732d467987551a2115b620b83cf0ada1a6a378ca591962168c68046df9166297a369c3e519691b3e22c863e8d9b148c14946c795a232d46798bd714be1c5c68246c58df21bf468846c195a2335c52f8b9d17ae341436b8cf28b0b42142c2469d868209ac4b5443b8b4e0d7a0e7c1cf08762a121b0c9150b4e0d8233fcaf7004e121233ec327032119e633b8190894f04a43634455894e0bb436f9300889f097498b44499b22447c193c32708aa11242278d968cef48ac6d2869c805b00b469c463fa1661f4c015444d8cca51ea222d2a10c7e0332193c327088a11346d1463fa0fa18fa0fac92503e919761c4895906b119460ba8344806700cc5518bb115fe31a414f81971ccd192684e90a88c834e144ff8b1f15ba2b945948b170dae29b231fd2a1038113c608b814087b71dac1ed42c99d0e3a3c1648dce89df13c46418cb509de341231ec7190e9918866c484528c1f27cc4f786b313e9114e06786e2864f3e8c2298d98851f0c9c593425984b24a6c6b7828f1e6109667a182591e510a2602583fc82b30564147828882b338ec0ac8e948c1b194486140b5816a31122fcc027003a04aa0b7c10102dd17ae05680b7048d108e211817a881f421480b840e897b1db43b584bc8bd31c349c384b88bcf05d41a145e5999a295c2f1c1311721177e648813116d5176e9b787be8baf293c0988b888b7b0a7c58645a98bd6177455c415795962f3c5c8815719d116861b785a089a30dbc26845898b124a8468b86b71a1d169e1a08343009240021b0c68b06c1144e22d83650cb6082c289430b86161cc22d0c78b09a115be1b7856e8b1f17ac3d383930e25162692d8c228b0f3cd41a0457b8bca318c2ed8c6c8ae715cc2f685df14cd15ce53285e115e515c62b885ed0bbe29fa2b8cbab0bc229ea077c0ef17be178454340c58f1e0312290ca8d032e30220ffc5350a420f2c2eb41ab835629bc2ef8a7080cb17bc03240ef8bda177c54540378a5a4b6425193e508da16e401b80ef03fe20322aac8050ecd00ee11a85fb023245bc01d81e884471eb411143f5a3521f02075c0570f16106c396869e807700ec1fa404799b2178455d40318242029c018804681072f74041407381d601cc2a8c26b0689148629a8cf71b0d13ae2f792d2898f01246c444c58d1a1622011c1050046075a25bc2751de112d689a84c7001912662fe92d2892b40e498b448f916e04aa23ac6330cf905460a781512382009405b926c85eb0bd498a929d181d08be28a822e88df17bc3104031824e00c222cc76909310e9e1c7864086ff0e3c1d341c98c020dfa0e0c1c90381112e334888a883f0f34501440981ca20e2202c0270fd503de3b880f6880714dc41743b78f4e1b32017c08b005d0ed63b8887e875b179c20443a58bbe12521d0c5f30af50c061c78300873b1dcc237434f910e4f5a18ec5e90ff10bd654689ef043a2aea16dc41d08c5030e2f9853b0c52030c47e841f15110b2e1ed876b0d35095e4218481017246d44344227879e074602583fe82831e2c0a041cd80aa50e20ccc791033106a61f99241068a15642474199883a14cc616416380e646e20a0c527106104e629d8520824b176c2f38ab481871e2c20e853b0895028e9f483c68107030c5f5407387e60fac0ba8067880e3792020c6c10f2e01cc1d68083008203243e580670f62247c00b84c5014617ec12a839d0b52415447d88f9113222840d485a1026214aca3b8571020218148d68f8b068a1424173919c814713143d8847507260e640e680a30b423f1447d889903320e7435d82db165d028e26280c90f2e34543e5841d0f2205041ce81070b52415447d88990a9e155429483dd185a1d6c5f78019069d0106064808300e6)) (q (ReplayFast.packedGroup 6 0x2a4c1c98ba683c7056c0f1459b8ef228922bccb310bc21f4a284c7cf0f4a17745c18bc30faa303221fc7b30ec221ac2bc88370b362c843f98509042a10fa3fdcbe9110a28922f6ccb50ae71b4c19e87830ae314ac33087fa85e314d48c9937102e906ae3d18871072a0f8407782f110ea1dcc1ef81ab0ae615c482185ec901320245e24841a3ba1bbc95446f98df2297a2ebc5d7198d20be1c4835901724fa432947e7802603444878761114e2dac51a8c91194a4fec64d45df8bbe28d232ac33d21a5174e300861f0ba619523eacb1f208633c23e7cbb716d62fe45868cb50b7a1f2a1c0cbd7167201ec68283811a2d0e763e7839c8ef72ce43bd8d17053e3a723d0c74f00261d821d3cbf9074e28d23cac5f9081a20ba392c0f7007222cc163844103221a963528725183d1d0e16380f70f4600e45db8b6b17f216f444947418e9e03dc60e8bcf1a1632b45c888a11a1e4dac3c0833d25711c963a787730f66216445f45e1916e30720abcce9199a055c3038cfa8b272b2c6748ccd230a33ea270cad117ae01ec5ce84e119e5055e60e88b702ad154e9b58552842702f423a8212842f30945688b2114be085c3a1454f94ae21fc3d0439994320e643ca437186e22baa2a3d1a105750f7e22087f90fce242442088450fa90e665498a19020e2fe20c0ca0f0ead05767e3862310261c943a0854681074e944c6808303024dac2a7889d112e233c84f88a111561a5206fc5f50c52037a09ac39915a2320c0ae8b38818f213c07b8135132211042c985e1018d04d61ef81348ddb4e9422089910f462424376909f0d2a0c743f548c587be11044c880ef114606049b58553112e427c45fc6a50c1516fe2df8bd291732f4c5668cd119da2e5c63e89271665124e6688cb118fa124c680481f999a32b481a8cfa8c172f4c5668ced0c162e5a369c6d31905078e3a78c79183a2f3c6888acb172233a445b81e3103d22de5e7839b1721031e3d18c7915962cc43e480c68ea74ce42208c791a1e2f3c5658ce90f92065c2368752916730746878bcf172237a459847c98f92343a455c3e50cf522864508b90914731e46878bcf15962e446748b31124e33322dfcacd19a233b463e85bf166522866878bcf06ea2cc2277ccd11962162c68043f787ee06442c9851d09dd1e5e63c8bcf15962e4467d8ce9166201fc3cb484384ae498442145d1849217421afc78f06be2256a5587be91270e5ca3a89088dcf114c48d86e68b23333452b87a10b2232b2448d31d12e1017e63c8a57172233ec5e78d1109e621fc1cd821d071e017a445cc830a9232d436f8bf519e5220e52b8ce9179e32b443f852d1105217e206865c8b471d3c8588c1d14322d2c60f8be917f22e9c6068c1507ca197c3c0833d0a5a168c3fd44258322109433b44958a7e12523fcc3952126217c03d4001800228621cfc5fb073e0e1a341c68314150e9e5b58c91176e0e9c65245d38c3e074c2e987be8fe32cfc5c88add1706483c5cd4683941a0cf434141818e9e2dac64d8c91196232b45db87f116de0cf442c839c81071d3c5758b4b183e2fa45fc8ba70106303461187810eea06023f8cb6b19662c341ba8bb68f2b30149098bf88cf719ec88d865f1a251a0e5058a2514b2290451a87810cbe14ac4b7456b84922bac5498b4b0ad62fa22eac7f715622b0c55c8597262517463ca8a188ad730143f6807f271d0dc656e87f116510b0e16180650c3e17bc34185d506e217442b592ce833b06748d087f90ed22082443ca7715622a141d38ac2910b31c45d88b5d074e3172077c39915d62a4c5a58be9180a2e9c0778c0d124e308a3eac2170fa900065758a9317d200045fc4795a6f227fc51289f50f2a293a0aec87902b9178e2f18ccc8fab29dc55887d515090bc668b8c83173a335c59c8ad1127a33cc4938bd683cb4b4c38481e505e1220e1c78712873f2c941538411073d174e3b585d290ff32b42d18cfa8f471e9c3d18bd485770aec3de48759596085c39dcce915962f3c39d8b9090e3283452f89ff141628648218a5c8fdf1fbc60e486d978e0e6c5c44397872e0e3c54247e7a3c21f9c849486999f633a46668a5727322e42430cbd714be30945ce8cd7074e341236dc6db0f79217e3d9909310d61fcc572839b15b921465758ae513fe2b7453684f9163d1fbe3f78cfa8f7300743b487b90f82007400d872b0e520adc23f86e6909b42240db4841941a0e6c50547e78fce27fa41cc62f19b91d6e057875a89b7136c29143f9879e0fe23dcc7b9264a1b82418c4650cf120be33792d69057170c3dd457d8e021c642be8829a3421d343b490451041066e0cd8820904f18d487f457da3423f8c2be4825a64a1f023aec75d02e91b7636e83890362525a411c76b22b2174a406c4f31be120261cd8b848fff2f14540924f17411ff629a85f1024e21023fcc7010e3202c43a4904500523f8a2c1c5f10b050bee3d382fa8fef087410b8ac28fe32b944ff83a7162d1fbe52b8b91179e0e9c666477d8efa1fb410e8ac2887b4ca4968420b8a2a17dc105439987322bac1cc843c8fdb28643be8a928bdb2b3c2f68c808d470e3c47087b310ca2164996457b8d4615ea37bcc23071e2f52376c9910dee0f8a104cd0f1a22295c6568ccd159630743768591072e08223f5ccb3161a2edc5b5837517f11f9e10b8a6c8d67) (q (ReplayFast.packedGroup 6 0xb242be8add16662b945368b1713fe0cf413a821902620d440b68807109515f613485530cc2156c14f86d51e3e237c41e896c8ab72f4c59f8a0d0e4a2ef22a9cacf19aa2e6c52e8c8100fe04c46e642c996522e2468085d70591151e6858ccd1722295c3e4827502623a3a29bc22306220bcc222804109c71c0469585f9081a074427185070a3210ac88a84648623088c2228101062221bc383850b081a03dc27185ad0082073c16387e68a4b21a46748bcf032e2b2a271c71910510c4618885f9081a03442be86408623088c222833f248204a427183110ee2149432081250b2e1ee2271c12904460cfc92084450622010223ec47d0b5e16544fc447d93f6167458843118e021c648d280cf0dc21b8c2ad836d056e00a423f83c5227a1c6a142d01f200e1f02122cf3903360a12111c377030a04841118d150e0e1edc2f9850f0a6d088e1118d15048a070468a8223266a0c442a3847d03a2442a237ccfb1596086c60e431181ee22cc3768742848b170c020422389c6345204fc033067e05e40808675088a0f2468a829908de027418882450bf21034111857d267216b43ca877700821dc429287670aa62274467882715ca2c5c41b8b3715fe027c58f4553a426154c1f28c5c904f09a4413867a848b19d42228515025217dc57e8245030121b655c807f18d114960e7852511451006200920e904f1a9c6c54245922e0914843467582020ddc0c181850242019468a8675033a010446281910a2a060432c477b8ef62f5a3cbc1cf11711c9609882c984ea0b22019c03306851bb602087a3058e186437681f28a6f010429b872485c70b8c5c141878b162e22019c1871a2a0bcc01947438d4e307a376c3170ebe51cc17ec6a717a500ce019818705fa0dbc128933501ee1e5c02082c70f461d0c45981f304d21bb407b804111661d7c2c587b98d4e33420f9c44115ba2b945368aeb03e62ca23cbc1871a2a170e2a391a50b8643fa2a3c7190e0244ec37087690a8d186653683170c311dae5c48d0106fe2f1a3adc317215917be02087a318fe1fe443c821b10da1a0217ecd1505fa14540e042fd8bde0bf20c3c03306de34540c386b189c6143c35885378a161c1c29b890c8d63010422081910eb61ac460f475b858e195c18b86190eb61d7ca39821b0ee61cea3afcd010d4e33ea3adc6b117a5143e0588f99105a209a271c44108f601042d682c701de4e143cb86570ee6049418b87b30c3221ac287447b8e021c648d0876910421b8487f84e3264a18d401480b7056d061e68a829900660dbc68a847b00820b1c22080ef0cae061c07b85a90e8216fc35f86a71171061e019836f030d11ee38c847b01371c048d087690f72026c4104619950a29dc30c8ace8e2b2f0c5de8bc70c0e22d235fcbd50d7e2e6a36bc6bf17a916fe3a78ab915462ac45428acd14ee2b3c5b7846d0efe16fa35fccf100f2344a29bd0c727e620b448841879bca17dc3b585370aca1cf43df87110c4a452c3158187205e1d5c35f4671955a2a1453b8775281d195e56e8b3315ca29b403c8b1e8c43326c5b58cb1176e01e60cb837e806700cc1a1405185ee1882019c033068a3454179805106ee111444688e7221640a401f8079210e10ac252c51908bd11be30f85ef0a2a195c237824309aa1f021b4d1eb23da066a185c7c1299207fc05784df182507fe398830b033717ac1de405186ee11142f88535052a34ac44683ef05ee10a468a91a5255607fc05c81b280670d0c1a2837704ce3cd422280511a2a19c42d482f7111a053c2a280330ce6034414591310a1612941b4819b0dae1c541ee875b0ebd1b5e06886d714691d7e383875e8e2b128c3aa8593912e2f3c82385928daf32945db8b6b19221b5c556419b8336291a1b4cd030e2a2972145c88d05161902019c2f70372053c07b888d0b521d3c0e78f35053214549a4884f0516239c7bd88a30ee212140cd8b6f0d060da4019866121d21a9c2368bd3172e1d8c59946838d4e344a338c377088a0bdc44685450d0619cc3389131094a01023afc3d109721c8c27187c08eb7441c022875b01291296285882122761da49ab84a510161182341c2990ce30a2c02045bf8cc61d8a255c68314ad0da60e7875f0b7e1dfc3c08b78869302dc05c86708337326c5c18ced197e2ae413a813106d101461a18377088a0d1479a83490336345443782f7111a15ec0dc84850c8201440e78771114604942c6859719a22de45588bbd095609d43f9c1971dbd04960928b288c8315ec02881cf0c821dc445181250d4e4ab45e98acd172e1b5c676471597aa33545cd8acf0dae33c2092ccc7178e33846818ac30e2a31c2023c125008d066e1a2834306ee11141a48673033634523eac74f198e338429787d48af74de42bd93768fab2e246808bc719f61e043e9c33d1d8919ce1b691ea869317dc8dd8de50aba1dac3df86250c4e0d243de85c90ce5188e203855e851746842be8769051513163c58fc70c4613123e5c4af09711e96842926105951de62368f028ec3004c3a7888318391ab66888b310f9230745e787cb17210c6e920819886032b2c6888b310f9233ec60e8bcf1722086c18d830087bf1e8c5ce8cd71a2e32d4270833d0a561e0c3309116873312ec2d487a3072a243c44f83990f4616a41ef821689f32f543568a5d159e13e467845dd872e) (ReplayFast.packedGroup 6 0x1e2c02c85f708b605cc0d581210e7a1c442b2862b047e13220d5c93303561574066422b95d6308c18c8f58830f0a7c0cb8ee082e7016402040799a56464c3fe870d08ee0bc202cc10b0065011e2898444806700cc023805900f2111468a92d3065617640b9836b0f46061c068827106a2243404f82a3067a1a0c33086a719a232c46c58372830f00cc03c85a51a2905ce1b783b880f3016402380330082345496985d900f205cc5b58b79167e2e2453b8b4b030e08ac41a82e2845701045b58b790a56061c3d185dd16ba4d8c5c841738066011c02c8d1500f201043d185dd02e620d4111815b0416055c377839d067a08aa1cec7750bba2a145de8ba70b161c520b9c0410bba09c40b9839b0e861782138c3ad17a501e602087a31f9a13ac1118cdf04160dfc15186610eea027c2ee807905fa0cf413888e3183e214c3054271867a1dd433184c311c6211c4579171181a1ae4549407997622a8c63e8be900f231a20b6c16d06850166023803306d63454969870910de46ec2f8805920b209c4292870f087a0bf434186a70cc22b346688c7d09ca33b202cc0331a2a4b4c2f8870923760dac02c837f873a2f3a1b5c047008109c6384844510ae14648d88fed0f81011e0198705008e345413892d285632e44151c6a7172d05ce04f80f7067a0a8c0b986a709dd05ce3d3809f067a0ac43538acd02e63342158cc55194a2ab41b58bf88547342c23782a3183909c638c91a121fe1da48af41c38d5e329a0dfd3211959011e0238d14830f061c5bc41578562055c29281010b01003e3a780f7154e2a145e18bbd179e2f1c5db8bd70c0e162c37a81c30f422d3c0df800e808f0dfc023803325a609c43014351813e32b45658d0b199a2e4452b8275067a48e42f18897108a0d421e5c39b0d01088e1118bf8875b1a9c5e7437f808e00cc68a81c10e32205c38285150e9a46843b488210dc20b5c9ab8825068a0d041e585f9030a1182115c09f270a08ac1bf809f032e0eb41b48c04875b065c3b9852f0c0e40fc267865f0736307a1cecce91596342c5c880791839056e0ad8bc6808f00cc02385f107074b4c68a4131868209ac2f3404780661c148dd8047026203bc02c42bda1ba4fea024cab9148e16340248c6880b31dcc3a7803305fa056c15e8b7917062d2c53b852f0c0e065c02c86fb0dea2d7424c8b9c857b056c2ee809f0e9e0cf411582bd06ff2a4c5588acd0a5e0e748b842bd813e17740ad822b0ee6065c1b48c1f057a30121b4c21b07050d3610d87ec857b197c3c2422b867a33b455c8c0d04ea0e6c10d84d682b730546708ac3032e1daa098cce9179e2b2c6858b910a4a065c82c837f1839011e35d80330e0a46ec02380ef8eca3452023c94701de011c098833d12f1011e0238b4704562e12098c15b10aa04c42ca887a8263415447c8845069a09d460b92b1158903be023894701de04c45a3822b94e62df439a8b70826304c42ca82bc8263415447c8845026208ac15ecbff07362ee2115c901118623ec4568607217e1ffc1cd85208263338c5df9171181103be4048c0e813f027c5bc877f172d027e3c0878319a1012627983ac806700cc080809f01de08ac222834104ce01243248d15026221bc89882f30bb219cc07b888d04de097441085ad0082073c16382b1202a142c383867b07ba4fcc1e842b18b26207a098cd15013e00cc1a0804901de040409893351b1209bc12e8821267201040e787a304ad0a2e58685bd2682315212bc0f7121e227c40f86a7092504c668a822b013e00cc1a08649009203bc82c8369111a09bc12e882104ae121415887710a4a049414590cd0b2e31745de8cd5053e04c2145c09f04560d0401980491a2a2234077905906d209bc12e882104ae0a2a158c22b01de027c1a0905906d23454019804904de09744108040845f3354681858b196508ae0778033020208bc15880f71a2a08ac01c83c9057a0d6c21c42bd856200cc080809f01de08bc68a822b079200e407b82bd08731bb445943c98e86307215ec84f0e021c6415e811d00a20d02188cca5155a2edc586831728e508ae020835b0c224cd44a3822b111e0bec4bc422b88720c4411586fb11c90c4682a88fb113251dc18886bb16250c4637e86ff18b107ce02087a3161a1dd40f942c980721f3c30c87750bdd0ac6077809f0066048468a82b10fde0dc437e886f057b0dc4124932b0882040404e87fb0ba215ac44387f700fe379a158c033045e1ff468a8129022e01041ad87190e0243fc3ae80cf10424dfc31782b1100a1d22117c0ef0d623452105c0411736308c36b8ace81df027c07784451a2a082c00b896484172bf4117862508620ee2077c03301de05b60328823126503be019816d023a048407b82bd1b1209bc12e8d150532208402093390e82264407786570b7e1afc353879682db027c0198101057a22344b291bb1a2a0a64380809d008212140e0859b10a203bc105822f03f613e418b80ad1a6a05b215ec09f0681088e3108aac82f3195c57541319bee04c47ae416d9ed237ec098c46d10d9027e019833f013e088c22283c9048a345418882f309c614dc09880d116ea0fac12b4131813a0cfc1e481790262103415e854702da08663538b3282db09a42ad8f2d053e154a098d339013a0cfc1e4817902021ff412b884308d600a43bb82bd0a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc0f181cf00e605cc32f8219104e09a446488d311aa20f40fb80791546483c56740798b5a0a2c03c852d067a1f1a0fbccf110da0b4a0f1c01701aa003c0bb832f088a14640ad804080ff010403f415b8e0218f206ac0c3001e0ddc06b85ad008217742d48223228e09240ad80d500e6161c1bf81e3157229dc567852d067a1e043778ec483c709241bb834d096e01e206ac377174e283454280d50436041c141840d1c5507163ac827e83572ec45e98b3f17862f5413a846d1e91035e00b8303001d030e0078583002e41f400b800f0f1a213429992a50186111489591a10cfe066406b804100fe06ac56686a7159506ae15881c503c62bfc59b8b3303562c7a0f1c683053e1a9c63e8ced032e3b8a0e2cc791a1633a468787c904ea11b479e407f97622f4c59f8a8517862f545e7807f15c906ae13a846d0fe5035e0bb832f25a6489406b83bc80ff01fc236827504d237cc9a48f248187005c43780c281ab2e9c5e98b3f150a086c25b40c3801e451c12483770a661e3400b884d060601042d6867f0bba056c1bf8773087a03540cc80c315722b3453b8a931546013e8b88849009d0666900827e81ab2e9c5d88a8517862f5410d8778818709241a68ed71dea348c0cb837d11da303200bc00f002e15bc0078017088a345420e914701aa44ac0618157a80a01040cc407980f22e2206ac017088a003c68a80d5228e15bc0ab92bb03331b1c0b186b702e705cc565418783a2239c1a2417399f633a4656871714ad055e00b8445001e345420e94050081035600780171a2a07dc222841d0f1a4164342844d12e6066418d86330f6a009417b827f06460bb406a894280f32e0c38b8a0a80e733b452c8cb1159a1c5c68040498a5a1d8a00bc01700922a0c0078033173a2f5c5688c25228e34141b48195032e0eac67940178092345400b80b51849005e0248a831a2a003c08580410f4648bc03d8b9d17ae2b4400b8d0511da0da43ba8195032e32d49a58cf2809300cc09880730066003c68a810b10821e8c2ee80170092055c07b803900f1055e89580cc80e700cc03981318d6e307203cc31f0ce20f2c35b8b9080e7003c019914711021774039877308de1cea039d3790d6e078a023c31915d500ce05a8d14802f451c007c03320fa05cc007816307262b4435b8aca801f05cc00b80790072003c02380330f1604c441a81570f46058c039818703fa34445ce85ed19ad061e35b83e1037e134400f407380e6343a0abc78b0e0a1c9c0e2866c826305cc00b80790072011c01980f700b21e8c42080490f6621ac0988c2500f621e41d741318f4603dc01c813102ae2fe460e8b4b030e30120abc0f700720c7c3389473171230546528775079503a635b8ad080f3011c019805900f2003a024ca85178e22ec5eb8bcf174e086c3e2400f802e05cc024800f01d20e4c56886b702ad03a60198173002e01240078cdf01ee055c085884101d2198435b8cf3173a2b4466b8d050f061e6a074cacf19aa33c40748d0280e708bc1f14049802e05cc9c280470066016442080730f560e5c2ee90590fca162436081ab072601245618ab11546517c4fa41ab950a2ef45e38bc3141a2ec4236830e80e705cc019804700b2210400b938502c601cc0d5905904a106ae3b9874f270a06aa024c04919c104c66118acf07962e6a039c52519f62b2c5c88ce920b2065c1b48c1c802f00cc25d807302e60aec16485dd02c6005c167813085930aec0398033021603dc0b9816302620b2400b82cf8d6e1302164c6b707bd0aee01980471f9a042c039817302c604c435b8cf315a232d468b8c83032e04da0b1cbd70d6e2f3a098c0330f162134023810b08b63f34241807301ee05cc4c881e31a1e2b2c6748c79002e065c23685db14ae178c73740738066011c2fb80cd0a2601cc090816306ee00a409841f38ee6308c60686611faa14bc60241c590561eda084cb750fb6464a03cc7e50f16210c8c940598cca1c1439386e326da0a92023c03320fa01e4023803302121684068804700b204240b981cf18fe00cc3c587a30576007c35b85db0ef5007e01c8cad1596333452b8107003d061e330833d16850426019807902e6005c02383c70c0a1be435b8cad15962e44666903d14ad01e6019907d008e00cc03c80b500b204241648c24821331fc3d18039088207cc3e782c906321dd45498b4b174e30146118c150f660cf414f852b0b1620f442c838505a207142c740e98c0e0eda05ac10b008101e602380330f1624cc03c810b066602d4020878b0576213411f85a918fe1e8c3e7877502125054397870f00821e2c15d884d047e31fc3d1845b0632061c3fc873f078e0854276862708a2229407480bc816b0ccc08580410f160aec42680b5047f2ce45eb8ad11a2e3094679829f032e0c5c77040b580821f3c3ba85a918fe1e8c05a810995d62b74572831f07361f8205ac0410f9e1dd42d48c7f0f460ccc2208319030e19c43f488f512121b0c432883b213e02d45a88ba902120b3a0c3ca93174e308c0c38c0c80f3042c0208c7f0f9e1dd41cc4047806641f40b980590066011c11f905900f214949c282518d6e1b0211fc04700b205cc11f825106660ddc124886106e221c418c877d1df108fe023805902e631fc3d181cf270a0c043b981ab9212427c35b84e0808f00cc2fb80470066) (ReplayFast.packedGroup 6 0x33a463c8cad1a1e14b435e8fd88133003c00e8033006e111402787b500f2468438c87690dc21b8c1b682b7003600a40c3847f107e0f12027d1a500f100de09385ff006e016c02780ab03762072027c04f013100ce00e8445001e0374019895108b60d9425086271f1500ce00e800f0fba1c14699823b00650376007801d088a02d4313862501ba172421888dc81bb003c3ee80790e19030e52b8ce9195a203c66640b584763e2c1b285170a2a0ec485587c10e560cd202fc00f00be180486f80408137003c00e91b3088901fe22381c70179017e05a805e80fb111409385ff22aa042c386856303520fcc1f580dc80bf007468480410eca067202cc143009f01148d7403785ee4902019c34917760b948554031a0b2095200ec00f006244b400e92d30e121f5c2ec8033008241f41e4815d0b5a03dc138838f006e013c63e8b5d11c2211c8b8404f871e013c3538b971a261a8c133831c809f0e3c5b58c9b009e32c201bc38f286605ca019c031003a4b4c2ec800f0fae34cc896810b00660c0c1e4809f19be1d3c07b8271006e016463e8b5d0cbe19548b84059871e027c66f874f0df6016437d874f0faa4d8c353858b255901665b587d3196100de1c780f719f633a463c8cad02e606fc66688471096181c47088c3074a190a019c10b0c22003c00e8031225a042c3eb92d30bb234cc4bc8033001e00c4896810b006e1aec4334037801e00c400e8d330fae4b4c2ec810b12f21bec16a81c3047a1bec1c786af10aa338c9ac897d0a5a41548c7849111f622bc2dc8fb9113207e445e4033911e0bea00ec03120fa003c018912d006e010400e938d072a00cc60f8c0d174e2fa460e8aeb184611b402c4033a71a00cc3b98bcf17221f243ad8b3080670e549d285ad1166238447a8909108e236c84f805f0d2a1fc417e8375006501663b992e0803b003c018801d28f2070201bc00f006244b400e8119013500ce599917115b900c6007801d023200cc68a878b010600dc3008059012646fc018861b03da0854009802701fa20441a2876f04ce199442084bf07ba4d7c879813b0262004c07b874f063e01fc9cd838f0dee2f1c5e18bcf177a162c3aa4059806e003c00e8d150f16020c019874f0d8a0e5402c80f700f2004c4598909213e1fac03dc6b717ae2e7419e838080b3046430092c12892100c1a282f700b6023c87a8527273d00de007801d1a2a1e2c0418033006e042c02c81311849016607b938d07c201646418bd70a9201ec65a8d111a2e0c7414b940a80b30f8402c838f02c5016607b938d0e9e01f201bc0370066003c00e8d150f16020c9c683e1023241742ff80590ac60f7409d80c3026104ee3a78bd7173a33cc2a48d111a2e335c19e87730cc250d2061d38d0e9e030c03e877319f633a463c8ccd0276343a061c38f0dee2ec45e38bc302762ef203ec31f0d6e17847f040378066003c00e8d150f16020c9c6807d01ee01e4459943100661d3c007801d1a2a1e2c041938d072a0f8403e80f711ea236c03c8909213e1a543f887eb121e227c82388e110ca05540de87f9006e0cf41cd8863070101f60198395001e007468a878b01064e341f0874f20ba01f45d38b4b183a301419e810b0f0607ca03ec00f0bfe007401983951a2a1e2c041938d07c21d3c08c810b0d5a1dcc47a89090ff220ec46d909f042a1a540f781e90fe201f40ca923d031e2b92041c1190bf608d48b781e912560d1417382f6806f1dd45e38bc317aa14b47ec863b006d017e0bb8bd4803b017c83e801d001e010402f912d02ba020c1bb84130b5a161c2d1815b1026120c0d5838f01ee263447088f3108e226c0b982a322e21bc48b880c31962362c2514177973645c46894173972245c4685415da6524b720adc5a3131a16b41d3827101a21fec3f78cdf0f31047e9d280f701a20dc43af93530955020e007805f0fba057483e801d001e01041bb805f082644b469987410682099c1a1810101061a9c1a7405f803a16b4007804106ee345410180f700be004c06b811f0d961a7208fc84110e222cc08f9431043a1fe208fc6b71a09035e020811e80bf003c00e805f04063f348a380410a121f3c42085ad072a03dc1bb88c7087d017e0078d1504061e2c00e80410b5a0ddc917898d01ee035c06a83410d3a3dec19985791116017c1158ba680bf1adc02f411f90c21adc3f740d7803a345400787dd0e1a1e2c1bb869d01ab199c1e9876e80ff2edca078b6a802f034400b401d803a0c0c03c401d86ee003c03c912d234a1c0438c85fb08f61a74013801d17c2114c16b80b080f3042c68a401790c20ddc199837106323daa007c00f002e01e406a888100fd0356409817706de02ac1dd407f802e41f400b800f00f20e3406b8041270a17742d6807f2582088c3ba820b06fe1bbc06a8ab9150a2b3453b852d039503569c285dd05fa0a8c377833d0eea0fb44848847213e030c296819716b6063c60f40c3981a45c4676407f802e003c1c680d700824e142ee85ad00fe088c301877525a64e940bc837f202a209a03fc00f00f204844f38533002e0e3406b804106fe10f403f8191023e0fac1a28495089e00aa03fc041270a17743524079801e1e34190801720fa03542228017001e05dc197890d002e03540078177065e111428c815b018603dc8a382451026120c30192d32672)) (q (ReplayFast.packedGroup 6 0x1a6a033c05509e1014e004907d001e002400b80cb00820d14136826b09f60d0c1bb878b00ce027c07883f700d2105c20d802b021e1a5c3b6813d00a5043e3ec868c80d301041fb83770f1612f434d86990a4e1cbc396813d017a01a423240f18f16116c0518511017a033420880690525019e1a2826d04d6101c2b0834504d609b42038141027a019c3c581cd01bf035c06ec72d0c6a0f1a06bc699129e495a061c0f7183a31e46888acb19f606fc406409fa1f2061c1e6848c802f0024007801701370e1c2638099801e0e1c9b6878b068224dc1bb8111023a149c3b7900d005242146a0865c802f00241a2800f09f60e1c12d82a5012d00260078017001202640908d1525a6180c0e08515045a24fa04cc00f002e0024107834504d6345496980990c06101c99e834504d6083c9698603080e1c2404d83eb050e00ac3a58751027a146426a409b9f020a1c38487510a3e4ba204cc00f001234541a281c1050e03c2041c339128501eea6486e48013005c0078d1501320e1c090936d00f6180c8d280830cba01041a08029030606140e88d67105a3e643a38635085600241468757187501ee00b80990242003c1c38d1500f61974014825b0682060c0c281d1013606442138676813714544e2865880f7003c1c38d150e021c64058882d1f3201ec2454083a34a020c1c34099801e345404c882d12bd02660588387068a020e1c4825b0105025e1c4808392b216da03dc51b0e91013e0bd84630321005e00783770682161c1c3801705ae00761c4837706860d640358bfc802f003c1bb834100270d0c2638386801f004c440800f003a44b400980970f16005c08c940d009e02648df802304da149c043404f809e003c0098017012e1e2c00e912d0136020c31c80f700821f3c03d86ac802f003c00e80130bea3ff404b800f003a004c00b80c305ee111408d89510f16027c41c90131016126c2868468813f25443c5809e8187003c0098097002e00743c58951068a102c3b7809f8f7a1cb43df862f0b96111a04dcbe1001d025e0078049003901f68099156802f013c007801d225a004c02083770406005c2e98342803b01f4009800f196e0d2c009800f00fa18a45c0801d0a761e3408c82250bea030c80980df122608c402f87c280fb003c00e940d002617d403e92d3012e026404d8041013e0fdc68a878b018609ac13680850056149c20b93aa8187003c00e940d17c1027e007801d281a046400985f5046a45bc1738be08137003c009801d281a00cc03e40998bea009c0d3869d2896043a03ec07d009e025c04c907d008242c407b88b3072a1e8c9d283c904e2243c48482a3113e21148b884928133010485880f7116601ec5a940978026003c3a2801c80ff0f0c0a1404f801e004c2fa804e80fb003c00e8119002608d43ce916f233a2f82036c5f5034e01b202fc72b0e5202f200ec013001e007402f807d003a017c00780130bea101404d84450132025c068809f0f4642c4969816300fe1e2c0a787bd0e5a03bc06b86b70bca030a06bcd171a222e742b98cd681871adc52b8cfb18f213cc76891f90a463a9c11b80e1052e4f7c1df9296813f007402f8040810f09ac13680868137025c0078013003a017c2fa92d301ad0266093856307e60fac2a8802a812f004c25d807f801e004c2fa83830039017e007801300671c1493c401d8026003c00e80330c52017403e4033803a004c007803300be12ec068807f06ee01041d387ef0ff60dc41f282691f123ccc44688e680ff1e2c2fa84450f6e025c4a8870d100a1c7c298821e80bf004c4fb800e8067042c00ec00f002617d400e805f0f6e025c375803300fe10143d1807d0296026485880d104e212ac09d82b1013e0cf404d8d0b1b1633442b88cb081371a9c13a866301ee32b466685e30a5645ea04cc5f5024e0a549ff83dd032a46bc1338f351ef6151c33d88c9213e04ec3538bd3172e2ccc19e8391285101fe0078013068e345203ec78d196e18a4448405f803a003c00985f506ee104c01990b11a2a469444087a3023e0f22019c00f002617d402091a51a290076009800f0c3e007405a8444803b004c1bb816c8027003c00e940d00be1d3c00e8445001e00cc89686011fba437c63f807d00fe026c00980f70132337c0b180dd289a055433086b714be34145ce80c319ad037652b8cfb172233a45988ccd072250dc9fd40c3867a037204cc9510f16026423a87be813340cc11b808b0c8e044c3ef407f92a202d422d862700fd01f60078033009344b468a403781862e42019c09920fa003c00e8033006e017c024809900fa1d3c0b180ef0262055409b86b7190504dea26852d271a0f9423686b70dbe23ac09b889d11b646241bd936282ab1adc68b413181de295c67d8ce918f2343c688887f09e614b423686bd137903be5a98cac81bb1e0c15e407d8fae01f204cc00f003a00dc2228d1504f2146428383128093042c00e80ef006f017c019938d003a003c01b809900922bfc5868b1f166e2334598852d08da0f942a686b70d4e225c59c8b33208e2172024c099001e0074019803700be037483e93a50e9e09c409d8155009231f43538c78809303dc23681311722342c65686630f0201220aac8b119d104ee3418d0e8263100441340dd9a2a058c06e8d170dbe344436982690de503761c880f70d6e) (q (ReplayFast.packedGroup 6 0x126c1e381ff017e4c3401387330f2610ac042806b10e6030410283a31c01018e11c838700c621bc14c82f301660db442f919f0689018e49c8239071211140318067068a1f342fc83f1007a442a033c23907120e1c12d8067012e02048cf8f3b0335020604085b6812f02aca1180a10779019e40b80a9012d018e49c823907120e1c222928b0aba0fbc89985fd00c604a403380b7035e20ba033c35904e6173403383bd060e10cc2f44067a0fe245c2f588c080c711141f7834503ea12a2004c00f000a0e1c11c800900c609b416f82d707720ef4a1190f10c1a09e403340859b06354410083a280d736840ac8d451b3a360c6a88da701da04bc1d140678472508c30687b7070e0a9c156838900ce01ac301901f0f3e06c42e286b50ca501aea1187b7071211141f3864d004e43e41e387c129921182033d423237634ac80f82850b321e2c3984063801200141a2806323620ca440d4063801e0d14002838700120aa4156838926da08e42228013015238dc08487cd01a217e401e80630c5a0c8c12c4063878e0c2a009c387054e0ab41c48359014620ba004c00f070e00242638009000a003c49c83870472111400990291e76018c05993b723f21d5a031c00f000a0e1c00480131e76018c87f93e90b3d018e05483870712028405585b68027003c1a18009000a24e42228239077a508c8788013203e02141234013a84624e422282430026193c0c0401380ce017c3e04009801e001411c8387088a0d1400480130166018c2dd828f03360ae2031c00f000a004c2228239068a002449c838900c638dc2f8806b077a407c2f5891700160216072875680d710c423985c680cb29b41348aca80c7111411c8009016624e41c4835906ae025c05c93e900d600a421583b108cd004e00789391a2900261c480a906b20d5c05b80ab27d20ef43e083350e322bf442f4005801e00148cc801320fa002400992d3001e001471b838701360a9c391849d0381004e009800f001209b4002826b010a345435a802709f9007680482ef011a0ce2009c00f06820ddc1a2811d0222001400484fd0a821ad41c3936d030a38dc68a92d301361c8c22e8d668013003c002801d00c6064c0098005001e018c0c98341068a01942f991310011018e007800500c624da03dc80508d1019600e806500f6003c0028193002738dc17b815300260cfc04c8387233e3624344803f0315026630f806680f7003c002806500c7018c4684065801e0d041a28377023a044404c80650f16496438f85270ede3fd41c5936d0d2d019600784fb003a01041638345126e00141a083770306019407b8185038235cc6b3846f1f321a9c3ab8acd183e3404277807a81370e242e287c08133007402082c7068a040449b8991000a0d041bb818300ca03dc08e809d030a04d41fb8d150d6e0a4c5658cfb183a06fc03dc4ed02d1007603d8701003901ee00780050b8202cc00ec01d001d019e1fa838680a72cdc58b84971619011e099803b184900260c284fb001100ee099804680130ccc6b34005801e00145928be104ce002401d80530082019c89687090fae026c16b807b19860ddc0a880d11f1e0d0c75a80990202448460384f50bbd026e002803b00ce1c24969800f17c20e2c0ee828705d9026663c8ce908da343a03dc70905660b5c03d81c124b21c7c50f863480f71c2440285550e461d32033c005001e2f8401d826b0542002459280670c02024c85384b5070e0acc24d80cc80cf00140078be10076014c020800904ce2c9403381010232049c893833f01a23ad48908c070bbe13d42f24067800a003c5f0803b00a60104004826b054213ec1a1837700ce0fdc68a878b00f60e2c0d2802b0a4e105c34d407b964a0acc03d80a5034a132c0be80ea80f71e2c0158527082e037434f406784d60a841204053801e0a84182403b8012003c002803b0a1e098a01dc009001e0014131801d89f60a9468a4009801e00145f080091a660074007800517c20d0c1bb823522de20cc1c34009801e00143ee8be1164a00247ee81c9102e4adc17b804102a62cc468883190076046419f8a570bc63a7a01dc34306ee08d422880cc8013003c00285fb17c20024150826b05ce429c0158d150f160352004c00f000a2f84004801d82462342004c005068600ec1bb400580ce41f400e800f0012019c1c3807b01325184029936d06820ddc0c28111023a00ac6b382d90382142c1f4800508c10266004800f00ce21bc00e838700f61c1c9b6809710be00a4157825b068202640c28d671f320cc407380d907a21d5c144407b801e1c6415a945508f20ddc034c111023a00aa033c00f003a0e1c9b680091a2a1e2c03d870b28c23f2c0338069067e0b5c04d8111085e14343d2409b81a23d2c1488f6a80d3003c68a807b003a51843c5806880f73454007809b003b007483e801d001e13ec004807b0e163f2c06680a301bd027e05380cc80f71e2c007834509f60e1c17b888d04b6025c38186650e4e1dbc1aa80a70a8900760078387003a34541a2800900a70b5c48681c0803b00240078d1505320d141c3825b0a1e025a00bd35700f5002600780090f16005c029946100ce089c1c3936d013e00743d2842e803b003c1c38017013e0b5c9b6801c813f003c00480170f16014ca308069870e4db41a08377022204740158527210a) (ReplayFast.packedGroup 6 0x21c301401788c20702007c00500020d14008876d00121e3c40a800f002e3454a438709285a02140e0851508c1003e3558010800300443b68009000a4c0c3c780a9016601cc2a08d15104201043d1800104ce239c00780c68003001498180a901660344008876d001234544109339008209240e088a50002019452b86a714b1019607b87f7062238d4776810700c901ce05480b3000a4c0c008876d0012345441080410b2209c43538072816702a4002930300221db400485350a72345441085ad26720d149a4857b016a02cc02087710ea61dcc092859726a6301205ad3390b5a06e41248441066e0ed402087710baa2a4a007d10b007e003a059c47d219902a600280110f1e02a447f876d04a6005448583448153001440a8011015202c61a2888d0e7102a6002878f00221db4129801500124c0c2fb88ef02ca02a4057c70d237502a63c786e9068a1cac48540a580ba0594914409b866603249bc87530d6e08fa00bd0f907f100460028011002e1c7c3f1401780120d1404d80170e16021400280110f1e1dbc05280cd08ca1a1c3f140a5868a005c892800500221e3c3b7866526e24724033930304ce0f7406880f7019203bc2ee803910821e8c21a8208814305141b1409b80224dc41a282f704de00fc026907d000a1e3c3b780cd08ca1a4c34387c3010752ac1b14067902a094c4a8845b1f9a121c1378045009a1f2a008c017000a1e3c3b7800926060d14809801104da1c2c0428d15234240e403e87b1079e0704285846080232234137866f007e01140268011005a3452008c7870021018e0688258805b0d6c2874017802e41f40028009002e0d14033878f0ede19949818063010200b48838007205248943c483d8805b00149818017068a00240338063010209b404180d1019a00b43da829301b60282016c005260609248e488e70f1e1dbc33283d90136458c0d68f3f0c1e11941498693017623dc06d802c80c7001400b8009068a019c04193032392239c9b8826f066600fc06684650d26018a04dc3d9085206cc05c84808107001400b83450012019c98188150106020496992590e3e192a041c01708b600144a8825323920d14004806711ce4dc4137803f017a020c28d8469012f108c0c84083800a005c1a2800900ce4c0c40a808080cf47249b893030ac2157c02683fb0f6a09bc3f180850e5e1a3438f84ad08ce020c07382ec803701e41988500802f00143c7876f0012026c1a29013002e025c68a92d30e12180c0428531285a019c00d84650381019e38c882b2275005e002878f068a404c04d876f00124c0c8c985610abe0f3c02683fb0f6a19bc1378017010a019c2568467014301d41764085a20e021200dc3cf07fe006c337409b800a1e3c3b78009260620541298de5068a404c04b809b2072053405088ff0e12521c22e888906c502860408004813709b4335870511ce005c002878f001e02662328010812f223413788e7007e442c0084085a0520bb2040c0c9042e1adc2c8407981564efa03ac0bb25bd019e3358719104a44ea031c249019249f417a86b710f100de4548c30801f01c484380af01c250b422f4009800a1e3c1a2825b001224641c486c906c6001c0078ff501fa278428686911061003e3c7836300ea2462004c005068a096c3c7827f021600241a282d701623452004c0050f1e002448c83891fb60d8c6ac800b8cca159c02e40099fa600143c780090eda0d148f580b702bd00263c78036800b003c1c380050012002c00790af228e08e45f08b250f1a096c159806305420ab426686cb0a7a42141e785850afe05fc31887bd0e62155433c40638012003c002800b228e0acc11c8be104b604643c680630eda14f429f84f70a1a00fc2bb818b0462132c23a841908420042031c78d006f1b6c3b7400b801e0e1c01b8009001e00143c6800b02460aa41e08035210a044c616403780160024002800f228e098c0b0915c80170014007800913462c943c68343068a0ddc2229147070e0e249f6836d0fa2096c0d2915d0c6211d428684ff093e4e849d491f9297a15d42304009800a1e34190800f070e0024007800527d624fa004c00f00160a9c15482ad001200143c6834504da0b7401b806727d6204c969926300f20f3c286853f027e1254879806307f901e64f3860300d7140c25c40678016003c1a2826d0552001468a86cb0c7e00ac3b6813f21e60332031d2c1039a279a01bc00b001e0d0c156800506ee11141c493eb1ea606d47e190f3092900c62ba92f48027199439384b08023064433b91510cf9002e002878d001e0e249f6941d22b900268a38005801e0014222838700122c9400582a1054e0aa427f84d3015e1054008823918261112008c4df09ba1f02005c00f000a00248cc8239088a002c300913f0fa20754018823b016a181402080368017003c002800923322c941c3844500160acc2cc82630f1602cc00883bd276e47e44884011a3322c942cc838904c61e2c222823703a600440d0805f068a1f0487884dd0301002e007800500122c943ee90ab0b3e1c34007800500122c94855859f00f100260078005071247041c3936d0472002403188351f9a1f94068800b00260d5c8d8400b9f9a0e1c1538835055a0b042448445085a08e41c483a906f20d0c1a282dd05ae0ef4a1190f1203e0a14803800b036a)))) (q (q (ReplayFast.packedGroup 6 0xd842d3876d258a13143148156803b09ec00e40178026003c0008005002e41343458e52802f0014000800f002600840ef8fd30d96005c8a38028804300140098003001e09ec000801d8d9605d2001c005001e004c13d800100060d0c1a2835304da1b3c314827b0d9e034c02b8633036d000e0018013001e0004002801d209a18a44b2835308b100760108003000200dc00740178cca0b3443b4003800a003c009827b00024954299868b068a07c4001826d06860d4c36780570c5206da009c0050002003c00b801304da09ac365801c8027003c83e80170002003c001800503be008400d8013005301042a786b70d8d000e002878f0a6644740948002802f003c00080050052005c01c93eb11fe204c5b692590e3e4b4c31480310c0616cc22e90088073003c00080cd083a394c0148001001e451c01bc0370199005e014800f00020d1400b871f2706001400092f716da23fc0c885ab24a2196c193934504b1005e00080050f1e0c84000800f068a00a400292f70042005c01bc41d02ad00c6018925280530014000800f24aa19a43658650801f003c01491fb000a23fc68a4029800a00a4007878f068a103461887bc8053003c00080050f1e49542998261006e1ef2007c0050f1e003c004800f007210342fc801f000a0004337802924a500e600f8d15001e0004002878f0a6604a40cc80390e121f941754039800a1e3c1b18001228e160c68a924b10b604b4007801f10de4ce404e92f7088216b447f93eb020201049bc85d10ea61df43b981c1100a119c030816b11c2200a00fc005021a345200bc33324a2359a007c001000a1e3c00b801f068a09b413580211a2a4fac47f881325a600e400d860324c600741e7800f00d500e61ea801c805b01c433c401d803a00aa00fc00500021e3c68a8345111a007c03e80298f1e15dc1b14021a28e000200fc10d0009006e3c78320802f005c002801b000100763c788ca80370d1402a85330b0649543c789e7079e01f442688f10441005e000800524aa0d1412e826f000701344f34001800a1e3c0008003123211c41c48fdb06c609ec07a802b009600f483e80cd261e27847fa869308c9000e00080050f1e000c19f843b067e045c1af4003800a007447f8001003e1034001907d0501000e00e907d003e0004002801d0f1e000c00b8835021a1e5200bc0050f1e468438481c5064a0baa001c0210002007c00292f7003a1e3c00b87070036142c016848f0f2a012c021800280371c1c00292f7049223fc000878f24a20c24031882d0662039c89885f30036364414680c91875005e002878f003e008400e91a1000217e40e8800525ee23fc3c7848f0f2a00f42988063285a0cc4073801680430074002878f290e094c01080290f6a23fc38f868f24b100a638f92590c961eda010c00525ee007400f80010f1e0a6416191a10f29007e00e886f003a41f400080050f1e007400f8843022e4bdc47f8039050200a483d85570ab20084925835f00f2452c88a8098804323fc3c78253290e0084477942d0886280404b4039800a000408b80668043245c0fd9250803f04a408b8701019e13a200ec001000a1e3c03980811a2a01cc00080050f1e4bdc02e802104fa019493a801f0e16007200fc0050f1e00040398d1500ba019497b8101011a00e406893950666110402087a300a6007c3d4826900763cc2046c005102a00040398d15004217e404f40658bf219941d092d6804301740028d15000201cc206878f054a0194010870b05de0244474812a804300143c7800100e64bdc199802100c6284c1b14039808200e202ec00525ee345400080730bf204043c7809500ba38e405280d1266a023402087a301861adc3d4405d8cca184c0c6805c814b205404fd00d1152505204dc665014a1dba04ac00500021e3c1b180f311290086002878f0002094c0108362811b1acc2ee4081867e10ea032c2bf00ca0d8a039c0050002345409481170a4e206413d80678f1e22541b14065816e008200ad107227a0ba2008c33f0629002619f835c800300241c3800500221db41a28001002a41f447f878f1215003e38582e1011a1402000c0052606003c000870b1f9609241a2826b04da0024042834300221db43c7840701a203dc68a824b00ca3cfca00860f10fa01045068a1909ce297a032c76d01f60d4c34d90850055003e007907d000a00443b6800f11fe0d148fd824f002b1e3c00a82112495003e00080110eda002400293030f1e003c68a824b013e01942a1834500ce01cc8b182c50f860d8c348800701f21194066407381a24e541248441066e03243d180e9003d019e1a280050f1e00443b68045012a43d4055815e80cb0044000809f0161003e00080110eda00240028815001e092c0328167068a22340334065813e0002007c005102a00440588001014e0702000c00120fa0014007834500221db4981878f00ca021c0404065801e0044000834504d609b429c8140801f000483e800900220004052800526061e3c0078065049203441a29349111a0bdc47380cd00e60cdc8b181b3015602e42918363000e11a2039c4410c1e010406893390f46007c35b879080cb003c0088005102a02c2007c005260600240088001014a14d429c81b9013600240088001014a02ba000c0110eda00143c78001068a003c3508d1525a6) (ReplayFast.packedGroup 6 0x4811878f002a09ac00e800f0816089c0138034801f00240028001003a002c00a826d00061e3c01490f9019a003c01680070f8620c4149807909b500b601880d6801f0d0c135826d0312408c396872f0e4e4f0c00780ab210e1b32007d0f904da02f4044800f0f6a489404280750525003e9da93df01fa43c4007402980020014005826b04da000c811878f0a4e00ac2868027a10a15b4016401d80160054135826d0002049c2ff8622802b001400580030002408c3c78341235e0d14089812308161ad41fc81670a8a42143de872727860054418400b800641f40054011800200148268905196d002e0008005004e002c091833f0465002e002800120461e3c00580110012009c0ef85f5111a239c066807f034624740148913003a0932014c0050002002c001806d0052112c39b40298e4e1c3493c4027800a0004005800300da0d14091840b0e6e1c8430e844a802318e48d7400b8006004400c907d0015006600280010f1e0064089853f0c89002e002800300221b2c000800b003f102c009c03504f6004a005c0050fc6000c0088001068a1b2c323800b11ce1cbc00f804503ce4fac26c803f00060b6c06640258d1a013a00fc003002200141a2852721ea004e9f080cc8023000c83e80010016000c00881130246102c35a852902ce1514002878f210a000c03b80010016044c1fc83db020200140ef833300120004005902301a2317c0018727278616b457d8041072a011c38985bd1eb500462d8800500020d143c7800b000622344738545019a202c3f1800f8d1a1192005c1270bfe46bc17b80128013000c002800120461e3c3ee895100120e241c39147282a04540d2872704be1a4414d82a107ae3f340a0822710620e7c9284009800200246998fcd0006116c002895104a608a4250879d08220be2004c00308b600144a882530002002400782f7001606ec257833a801f001440a80050002094c1a281130f1e000c004845b12a2115c005d037017900263ee85fb0f1e0024008888d05ee002c386925916da187c2a2845707864472004c7dd235e002483e870c801325443c786650e4e005c3b78fc7018a059c15b4003800a0004811878f0006007c0048389164a0e1c48c81a52416096c8a3835d0a1a098c159833f05420f5c16b802b210a003c3a888050059003e3c786d08013002402480008013000c002878f1a2a23fc8fd8009000a0004001801f1a2a23fc8fd90230f1e003c012802702060bdc018827f0fae1c2404290f903822014230914b229a10aa007c0050002000c00f8d1511fe47ec811878f001e1ed4014826b04fe019c9f5881308ba2c0405e40298002003c2ff85f5000a4c0c001801f1a2a00a447f90230f1e223403e81870a8a4fac409803300f61092019d10726b601ba007c00526060004001801f1a2a00a4811878f25a601fc009888d034614c431c807d030e247429d800e80631e3c050402991fe47ec3c782531a66223417b807d00520cfc2da40298bf601fc00985cb096500860dd93b4803b0394234401b8c021c0c981801120461e3c00d91bf0126016c0f6819f01fa09343b793d501c6039422a800c80371804381878f05ee016c045804521ea014402f8363041a4d72009c07f00b601143d740118f1e1f7440b870505ee004c09180108027094c2fd878f00fe115c30f80c50e561822005c2f70bf6049c31c805b08ae0162001c0050002408c1a2800307120e1c48c81db03a607648a3800b04c64b4c002878f00020d14001838903a6076c0ec8387204624648a3800b05661b42005c2b507aa15a2001c001000a0d148d7878f0006002c68a88ff03ca4b4c384871d065a17d40ed81e104fe06640b388130425002e00080030066000400283450226048c00180cf0e0a004c1ea80d30556075c3734003800200141a28101235e4bdc811878f0016007c68a88ff225a006c113801d0eda000c2fa85311072241c05e942d094a0702001d0b1274a1e8c1ca80030ec100760008d15225a00141a291af0016006c858801f274a1e8c97b8395020200748268256803b3454002878f0ede00048968345235e089c47f81c100264fac40287bf0aea117a00dc01f0081004e0028001235e0d1408983410f1e1dbc1fc854503824214232845f01c24452005c001000a1e3c68a88ff04a61b642594003a67203dc47a88cf104e0862000c00320fa001400188ff00020d9c3c7800b23f60d72001c0050002345400186cb1002004a001cd15000a0004005800300264934135826d02221cda009c00b1a2a0014000801304f622342a540178cca092c04d4013800a1e3c000836706b9000e0058d15000a00043c78003249a09ac13681210222004c003801701f220c200bc7f5081d004e002924d022209b4135878f0a4e1aa403440038002002c0098003023a43d2009c00b1a2a0004002878f0006048408e911d201a107c03b90850595003ea1688308017001413b8000800700149268001800600141c48001001603d400984a70dba003c1a980a3036a41343148458801f000c002838900021e3c0074013870e0e243c7920b001f003c1b1400b800a000c0008389070e1e3c1a2825b00260d8c905830d0d96002c15c826d09ee00ac345922280270e24007c01b25dd000e007907d00260014000800f002e00e41368003067e1e3c00e89150256)) (q (ReplayFast.packedGroup 4 0x4811878f0022004c089812308161cdc35a827b06ba0cfc937861d05fe020c31b4013800a002c0009023068a004c883910d0fbd004e00280012046002c896878f002200240c483450006180430b80ff111a03340098fd321ea03e498787c3002e0f0c047946b086e102425c4013800a0004811800b0f1e00240c486010c2e0d8a008c00100060044089812702461ad40b3826f000a000c0008011024e044c09186b5201a01dc3c7840b07f2002c81183410026441c88a80e10971004e00080110226048c0938003000a1ad43c7840b201a42141fc8830802300140c480010016180400490230f1e0d1430b82f700b60114007d0f506c5002e0078011000a000c000800b001e004c08981230e6e102c135827b04ca17d4969878f024e38e4390829d0d6a150434e8529020200240c4902301a20054883900303d6172c3dd870f01921e8c858816301de05bc389889d0dee0e3c46d8ad518390056002800120460024005800f0026049c0018113024617d496980d1019a1cdc135827b03120a4c03a82588027001400180010f1e0d14043826d0a4e1994202400f800641f400780030002005420580050d96004a00ac0050002000c005800f20ca1b2c0049023068a09b4135802b0a7e051c879807103221474224400f800641f40058003000a) (q (ReplayFast.packedGroup 3 0x408c1d99199068a445403c924a801b042c131400b8002002c300912d000600143c78189001e024c008811302461ad40098023020a075c00681eb060e0ce409c87ac8027044c13580350a1a01dc619400d81261804011810503ae07ac18392df226a00342e7841e8023002c000800f01261c2c00281890c020024811878f068a46fc0f6826b040e0934056802f01c635fc07e923f0036499a007c001001644b4002800300221b2c00f80110032000c00286cb0312000400586010012408c3c78345001e14ec65b86290c2a04e49b8880b0a0a51ac12687c301ca0092007c78f00b600840228149001d00460058003000a) (ReplayFast.packedGroup 1 0x92d80050f1e000481180030012002c1c48387034a003415082a909a6149c31f9085079e05c441880070f1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34245 : (runProg 6 (evenMask 217) (s34245,get4 s34245 0) p34245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h69 h84 h89 h90 h94 h95 h108 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34245 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z4803,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1764 u114 114),Z5621,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u126 Z2394 126),(R Z6988 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z268,Z3670,Z268,Z268⟩,⟨(R Z966 u84 84),(R Z4973 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u69 69),Z5748,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u52 Z2620 52),Z7197,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z440,Z3863,Z440,Z440⟩,⟨(R u7 Z1145 7),Z5268,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,Z5845,Z2058,Z2058⟩,⟨(R u126 Z2800 126),Z7443,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z583,Z4458,Z583,Z583⟩,⟨Z1469,Z5484,Z1469,Z1469⟩,⟨(R Z2237 u108 108),Z6832,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3033 57),(R (R Z7734 u28 28) u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z780,Z4847,Z780,Z780⟩,⟨Z1808,Z5647,Z1808,Z1808⟩,⟨Z2431,(R Z7049 u108 108),Z2431,Z2431⟩⟩,⟨⟨(R u7 Z306 7),Z3716,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,Z5009,Z1044,Z1044⟩,⟨Z1952,Z5770,Z1952,Z1952⟩,⟨(R u52 Z2667 52),Z7241,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u90 Z482 90),Z4002,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1206,(R Z5292 u114 114),Z1206,Z1206⟩,⟨Z2079,Z6271,Z2079,Z2079⟩,⟨Z2857,Z7490,Z2857,Z2857⟩⟩,⟨⟨Z628,Z4534,Z628,Z628⟩,⟨Z1574,(R Z5515 u114 114),Z1574,Z1574⟩,⟨Z2254,(R Z6870 u108 108),Z2254,Z2254⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z7799 u108 108),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3548,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z803,Z4874,Z803,Z803⟩,⟨(R u52 Z1828 52),(R Z5696 u114 114),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2472,Z7121,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z335 7),Z3760,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z5039,Z1076,Z1076⟩,⟨Z1976,(R Z5796 u114 114),Z1976,Z1976⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z7262 u95 95),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨Z526,Z4090,Z526,Z526⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5433,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),Z6741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2907,Z7581,Z2907,Z2907⟩⟩,⟨⟨Z654,Z4614,Z654,Z654⟩,⟨Z1659,Z5562,Z1659,Z1659⟩,⟨Z2321,Z6896,Z2321,Z2321⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨(R u65 Z853 65),Z4923,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1866 u108 108),(R Z5726 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2512 57),(R Z7163 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z367 71),Z3818,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,(R Z5229 u114 114),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z5821,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2766 u125 125),Z7332,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z555,Z4350,Z555,Z555⟩,⟨(R Z1391 u89 89),Z5465,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6783 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z2943 57),(R Z7655 u95 95),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z691,Z4695,Z691,Z691⟩,⟨Z1724,Z5601,Z1724,Z1724⟩,⟨(R u62 Z2358 62),Z6926,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3439,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z736 71),Z4809,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R Z5626 u114 114),Z1773,Z1773⟩,⟨Z2403,Z7016,Z2403,Z2403⟩⟩,⟨⟨Z287,Z3679,Z287,Z287⟩,⟨(R u20 Z971 20),Z4981,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1924,(R Z5755 u114 114),Z1924,Z1924⟩,⟨Z2652,Z7204,Z2652,Z2652⟩⟩,⟨⟨Z458,Z3873,Z458,Z458⟩,⟨(R u71 Z1161 71),Z5272,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,(R Z5854 u114 114),Z2067,Z2067⟩,⟨(R u126 Z2813 126),(R (R Z7457 u95 95) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z593,Z4474,Z593,Z593⟩,⟨(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z5492,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125)⟩,⟨Z2241,(R Z6841 u28 28),Z2241,Z2241⟩,⟨(R u121 Z3048 121),(R (R Z7744 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3475,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z788,Z4860,Z788,Z788⟩,⟨Z1816,(R Z5657 u114 114),Z1816,Z1816⟩,⟨(R u127 Z2439 127),(R Z7064 u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3732,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1054,(R Z5015 u114 114),Z1054,Z1054⟩,⟨Z1961,(R Z5775 u114 114),Z1961,Z1961⟩,⟨(R u52 Z2671 52),Z7245,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u90 Z486 90),Z4018,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1222,Z5296,Z1222,Z1222⟩,⟨Z2083,Z6715,Z2083,Z2083⟩,⟨(R u127 Z2865 127),(R Z7497 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z635,Z4554,Z635,Z635⟩,⟨Z1606,Z5530,Z1606,Z1606⟩,⟨Z2258,Z6884,Z2258,Z2258⟩,⟨(R u62 Z3182 62),(R Z7823 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z807,(R Z4883 u114 114),Z807,Z807⟩,⟨(R u52 Z1832 52),Z5705,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2480 u64 64),(R Z7132 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z3775,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R Z5044 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z5802 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2726,(R Z7274 u108 108),Z2726,Z2726⟩⟩,⟨⟨Z538,Z4110,Z538,Z538⟩,⟨Z1341,Z5439,Z1341,Z1341⟩,⟨Z2145,Z6751,Z2145,Z2145⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7591 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z663,Z4642,Z663,Z663⟩,⟨(R u65 Z1689 65),(R Z5572 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2332,Z6901,Z2332,Z2332⟩,Z3326⟩⟩,⟨⟨⟨Z185,Z3618,Z185,Z185⟩,⟨(R u20 Z877 20),(R Z4931 u114 114),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5730,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2548 121),Z7177,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z386,Z3829,Z386,Z386⟩,⟨(R Z1123 u94 94),Z5242,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5826 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2771 u125 125),Z7398,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z564,Z4362,Z564,Z564⟩,⟨(R u90 Z1424 90),Z5469,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2194,Z6795,Z2194,Z2194⟩,⟨(R u121 Z2955 121),(R Z7691 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4714,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1739,Z5606,Z1739,Z1739⟩,⟨(R u62 Z2365 62),(R Z6937 u95 95),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3447,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),Z4829,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,Z5634,Z1790,Z1790⟩,⟨Z2412,(R Z7031 u108 108),Z2412,Z2412⟩⟩,⟨⟨Z292,Z3692,Z292,Z292⟩,⟨(R u52 (R u20 Z977 20) 52),Z4988,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1930,Z5759,Z1930,Z1930⟩,⟨Z2658,Z7216,Z2658,Z2658⟩⟩,⟨⟨(R u90 Z469 90),Z3877,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u71 Z1174 71),Z5278,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,(R Z5860 u114 114),Z2071,Z2071⟩,⟨Z2848,(R Z7470 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R Z597 u108 108),Z4487,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u62 Z1509 62),(R Z5497 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2246,(R Z6849 u95 95),Z2246,Z2246⟩,⟨(R u121 Z3058 121),(R (R Z7759 u28 28) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z795,Z4864,Z795,Z795⟩,⟨Z1820,Z5665,Z1820,Z1820⟩,⟨(R u127 Z2444 127),Z7076,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3738,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1062,Z5027,Z1062,Z1062⟩,⟨Z1966,Z5781,Z1966,Z1966⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z7251 u28 28),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,⟨(R Z1229 u84 84),(R Z5301 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2099 57),(R Z6721 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2874,(R Z7518 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z644,Z4570,Z644,Z644⟩,⟨(R Z1630 u64 64),Z5540,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2262,Z6888,Z2262,Z2262⟩,⟨(R u62 Z3193 62),(R Z7837 u108 108),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3591,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z811,(R Z4889 u114 114),Z811,Z811⟩,⟨Z1836,(R Z5711 u114 114),Z1836,Z1836⟩,⟨Z2495,Z7145,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z343 7),Z3782,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1100,Z5054,Z1100,Z1100⟩,⟨(R u7 Z1993 7),Z5809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2741,(R Z7283 u108 108),Z2741,Z2741⟩⟩,⟨⟨Z544,Z4235,Z544,Z544⟩,⟨(R Z1365 u28 28),Z5452,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2160,(R Z6760 u108 108),Z2160,Z2160⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7614 u108 108),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z678,Z4662,Z678,Z678⟩,⟨(R u65 Z1698 65),Z5577,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2342 u125 125),Z6906,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3341⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3642,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z922 20),Z4958,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1894,Z5736,Z1894,Z1894⟩,⟨(R u52 Z2561 52),Z7183,(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨(R u1 Z398 1),Z3837,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),Z5259,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2042,Z5833,Z2042,Z2042⟩,⟨(R u62 Z2780 62),(R Z7413 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4398 u114 114),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u90 Z1433 90),(R Z5475 u114 114),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2212,Z6803,Z2212,Z2212⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7701 u95 95) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z705,Z4746,Z705,Z705⟩,⟨Z1751,(R Z5611 u114 114),Z1751,Z1751⟩,⟨(R u126 Z2380 126),Z6960,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,Z4836,Z771,Z771⟩,⟨Z1796,(R Z5639 u114 114),Z1796,Z1796⟩,⟨(R Z2427 u63 63),(R Z7043 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R Z296 u69 69),Z3708,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5003,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1945,Z5765,Z1945,Z1945⟩,⟨(R Z2662 u116 116),Z7227,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u90 Z478 90),Z3955,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u20 Z1195 20),Z5285,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2075,(R Z6015 u108 108),Z2075,Z2075⟩,⟨(R u127 Z2853 127),(R Z7479 u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z620,Z4506,Z620,Z620⟩,⟨(R u62 Z1520 62),Z5503,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2250,(R Z6859 u108 108),Z2250,Z2250⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7788 u95 95),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3530,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z799,Z4869,Z799,Z799⟩,⟨(R u52 Z1824 52),Z5678,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2459,Z7100,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z331 71),Z3756,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1072 u69 69),Z5034,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1972,(R Z5790 u114 114),Z1972,Z1972⟩,⟨(R u52 Z2680 52),(R Z7258 u95 95),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z518,Z4062,Z518,Z518⟩,⟨(R Z1233 u84 84),Z5310,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2119 121),Z6735,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2888,(R Z7548 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R Z650 u69 69),Z4594,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5553 u114 114),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2316,(R Z6892 u95 95),Z2316,Z2316⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3596,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z840 65),Z4896,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,(R Z5719 u114 114),Z1848,Z1848⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7154 u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z3805,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,(R Z5216 u114 114),Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z5817 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2757,(R Z7298 u95 95),Z2757,Z2757⟩⟩,⟨⟨Z548,Z4330,Z548,Z548⟩,⟨Z1387,Z5459,Z1387,Z1387⟩,⟨Z2171,(R Z6775 u108 108),Z2171,Z2171⟩,⟨(R u57 Z2938 57),(R Z7633 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z683,(R Z4681 u114 114),Z683,Z683⟩,⟨(R u65 Z1704 65),Z5596,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2348,Z6911,Z2348,Z2348⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3649,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z4966,Z943,Z943⟩,⟨Z1903,(R Z5741 u114 114),Z1903,Z1903⟩,⟨(R u52 Z2576 52),(R Z7192 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u65 Z424 65),Z3858,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z5263,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,(R Z5840 u114 114),Z2053,Z2053⟩,⟨(R u62 Z2787 62),(R Z7434 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z575,(R Z4446 u114 114),Z575,Z575⟩,⟨Z1447,Z5479,Z1447,Z1447⟩,⟨Z2230,Z6813,Z2230,Z2230⟩,⟨(R u57 Z3020 57),Z7715,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4775,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1760,Z5615,Z1760,Z1760⟩,⟨(R u126 Z2388 126),Z6976,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z4804,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z5622,Z1765,Z1765⟩,⟨Z2396,Z6991,Z2396,Z2396⟩⟩,⟨⟨Z269,Z3672,Z269,Z269⟩,⟨(R Z967 u84 84),Z4976,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1921 u69 69),Z5750,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u52 Z2623 52),(R Z7198 u108 108),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z441,Z3864,Z441,Z441⟩,⟨(R u7 Z1146 7),Z5269,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,Z5848,Z2059,Z2059⟩,⟨(R u126 Z2806 126),(R Z7447 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z584,Z4459,Z584,Z584⟩,⟨Z1470,Z5486,Z1470,Z1470⟩,⟨(R Z2238 u108 108),(R Z6835 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3034 57),(R (R Z7735 u28 28) u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z783,(R Z4853 u114 114),Z783,Z783⟩,⟨Z1813,Z5648,Z1813,Z1813⟩,⟨(R u127 Z2433 127),Z7050,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3718,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1046,Z5010,Z1046,Z1046⟩,⟨Z1954,Z5771,Z1954,Z1954⟩,⟨(R u52 Z2668 52),Z7242,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u90 Z483 90),Z4006,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1210,Z5293,Z1210,Z1210⟩,⟨Z2080,(R Z6309 u28 28),Z2080,Z2080⟩,⟨(R u127 Z2859 127),Z7494,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z629,Z4535,Z629,Z629⟩,⟨(R Z1577 u63 63),Z5516,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2255,(R Z6874 u108 108),Z2255,Z2255⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7808 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z804,Z4876,Z804,Z804⟩,⟨Z1829,Z5700,Z1829,Z1829⟩,⟨(R Z2475 u64 64),Z7123,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z3762,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z5040,Z1077,Z1077⟩,⟨Z1977,Z5798,Z1977,Z1977⟩,⟨(R u52 (R u20 Z2685 20) 52),Z7266,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨Z529,(R Z4098 u114 114),Z529,Z529⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5434,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2128 121),Z6743,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2908,(R Z7584 u108 108),Z2908,Z2908⟩⟩,⟨⟨Z655,Z4630,Z655,Z655⟩,⟨(R u1 Z1663 1),Z5564,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2323,(R Z6897 u108 108),Z2323,Z2323⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3614,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u65 Z856 65),Z4924,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1867 u116 116),Z5727,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2518 57),Z7166,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z368 71),Z3823,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1115,Z5230,Z1115,Z1115⟩,⟨(R u71 Z2018 71),(R Z5823 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2767 u125 125),Z7337,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z557,Z4351,Z557,Z557⟩,⟨(R (R Z1393 u89 89) u95 95),Z5466,(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,⟨(R Z2187 u122 122),Z6786,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2945 57),(R Z7674 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z693,Z4699,Z693,Z693⟩,⟨Z1726,(R Z5602 u114 114),Z1726,Z1726⟩,⟨(R u62 Z2360 62),Z6927,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3443,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z740 71),Z4811,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1787,Z5629,Z1787,Z1787⟩,⟨Z2405,(R Z7018 u108 108),Z2405,Z2405⟩⟩,⟨⟨Z288,Z3689,Z288,Z288⟩,⟨(R u20 Z973 20),Z4983,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1925,Z5756,Z1925,Z1925⟩,⟨Z2655,(R Z7205 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R Z461 u26 26),Z3874,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u71 Z1165 71),Z5273,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2068,(R Z5855 u114 114),Z2068,Z2068⟩,⟨(R u126 Z2818 126),(R Z7458 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4478,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5494 u114 114),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2243,(R Z6843 u28 28),Z2243,Z2243⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7749 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3501,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z790,Z4861,Z790,Z790⟩,⟨Z1817,Z5660,Z1817,Z1817⟩,⟨Z2440,(R Z7072 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z320 71),Z3733,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1056,Z5018,Z1056,Z1056⟩,⟨Z1962,(R Z5776 u114 114),Z1962,Z1962⟩,⟨(R u52 (R u20 Z2673 20) 52),Z7247,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨Z488,Z4022,Z488,Z488⟩,⟨Z1223,(R Z5298 u114 114),Z1223,Z1223⟩,⟨(R u57 Z2086 57),Z6716,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z2866 127),Z7498,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z637,Z4558,Z637,Z637⟩,⟨Z1614,Z5534,Z1614,Z1614⟩,⟨Z2259,Z6885,Z2259,Z2259⟩,⟨(R u62 Z3190 62),Z7826,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z808,Z4884,Z808,Z808⟩,⟨Z1833,Z5708,Z1833,Z1833⟩,⟨Z2482,(R (R Z7133 u28 28) u108 108),Z2482,Z2482⟩⟩,⟨⟨(R u7 Z340 7),Z3776,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1084,(R Z5045 u114 114),Z1084,Z1084⟩,⟨(R u7 Z1987 7),(R Z5804 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2731,Z7275,Z2731,Z2731⟩⟩,⟨⟨Z540,Z4114,Z540,Z540⟩,⟨Z1358,Z5441,Z1358,Z1358⟩,⟨Z2151,Z6753,Z2151,Z2151⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7593 u28 28) u108 108),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z664,(R Z4650 u114 114),Z664,Z664⟩,⟨(R u65 Z1692 65),(R Z5573 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2334,Z6902,Z2334,Z2334⟩,Z3335⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3619,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u90 Z895 90),Z4933,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,(R Z5732 u114 114),Z1871,Z1871⟩,⟨(R u121 Z2550 121),(R Z7178 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z387,Z3830,Z387,Z387⟩,⟨(R Z1124 u94 94),Z5245,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),Z5828,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2772,Z7400,Z2772,Z2772⟩⟩,⟨⟨(R Z567 u28 28),Z4378,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1426,Z5471,Z1426,Z1426⟩,⟨Z2196,Z6799,Z2196,Z2196⟩,⟨(R u121 Z2956 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4722,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1740,Z5608,Z1740,Z1740⟩,⟨(R u62 Z2367 62),Z6939,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3449,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z754 u95 95),Z4830,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1791,Z5635,Z1791,Z1791⟩,⟨(R Z2422 u63 63),Z7038,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨Z293,Z3694,Z293,Z293⟩,⟨(R u52 (R u20 Z980 20) 52),Z4989,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1931,Z5761,Z1931,Z1931⟩,⟨Z2659,(R Z7217 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u90 Z472 90),Z3878,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1182,(R Z5279 u114 114),Z1182,Z1182⟩,⟨Z2072,Z5864,Z2072,Z2072⟩,⟨(R Z2850 u63 63),Z7473,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4490 u114 114),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u62 Z1510 62),Z5499,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2247,(R (R Z6852 u95 95) u108 108),Z2247,Z2247⟩,⟨(R u121 Z3059 121),(R Z7777 u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z796,Z4865,Z796,Z796⟩,⟨(R u52 Z1821 52),Z5667,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u127 Z2446 127),Z7077,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3739,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1064,Z5029,Z1064,Z1064⟩,⟨Z1968,Z5784,Z1968,Z1968⟩,⟨(R u52 Z2677 52),(R Z7252 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z514,Z4031,Z514,Z514⟩,⟨(R Z1230 u84 84),Z5305,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2112 121),Z6724,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2878,(R (R Z7527 u28 28) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R Z646 u69 69),Z4571,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5545 u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2267,Z6889,Z2267,Z2267⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7843 u108 108),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3593,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z814 1),(R Z4890 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1837 52),Z5712,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7148 u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z3783,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1101,Z5211,Z1101,Z1101⟩,⟨(R u7 Z1995 7),Z5811,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2743,Z7286,Z2743,Z2743⟩⟩,⟨⟨Z545,Z4246,Z545,Z545⟩,⟨Z1375,Z5455,Z1375,Z1375⟩,⟨Z2161,Z6761,Z2161,Z2161⟩,⟨(R u57 Z2935 57),(R Z7619 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z679,Z4666,Z679,Z679⟩,⟨(R u65 Z1700 65),Z5579,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2344 u125 125),(R Z6907 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3351⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3644,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z924 20),(R Z4960 u114 114),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1897,(R Z5738 u114 114),Z1897,Z1897⟩,⟨(R u52 Z2563 52),(R Z7184 u108 108),(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u65 Z415 65),Z3840,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,Z5260,Z1129,Z1129⟩,⟨Z2044,Z5835,Z2044,Z2044⟩,⟨(R u62 Z2781 62),(R Z7419 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z572 u28 28),Z4403,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u90 Z1436 90),Z5476,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2213,Z6807,Z2213,Z2213⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7702 u95 95),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4748,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,Z5612,Z1753,Z1753⟩,⟨(R u126 Z2382 126),Z6965,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z774,Z4839,Z774,Z774⟩,⟨Z1797,(R Z5640 u114 114),Z1797,Z1797⟩,⟨Z2428,(R Z7044 u95 95),Z2428,Z2428⟩⟩,⟨⟨(R Z297 u69 69),Z3710,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5004,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1948,Z5766,Z1948,Z1948⟩,⟨(R Z2663 u116 116),Z7232,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z479,Z3974,Z479,Z479⟩,⟨Z1197,(R Z5286 u114 114),Z1197,Z1197⟩,⟨Z2076,Z6041,Z2076,Z2076⟩,⟨Z2854,Z7482,Z2854,Z2854⟩⟩,⟨⟨Z621,Z4514,Z621,Z621⟩,⟨Z1554,Z5504,Z1554,Z1554⟩,⟨Z2251,Z6864,Z2251,Z2251⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z7790 u95 95),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z800,(R Z4870 u114 114),Z800,Z800⟩,⟨Z1825,Z5691,Z1825,Z1825⟩,⟨Z2461,(R Z7103 u108 108),Z2461,Z2461⟩⟩,⟨⟨(R u71 Z332 71),Z3757,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1073 u69 69),(R Z5036 u114 114),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1973,Z5791,Z1973,Z1973⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z7259 u95 95),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,⟨(R Z1234 u84 84),(R Z5425 u114 114),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2121 121),Z6737,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u52 Z2890 52),(R Z7557 u108 108),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R Z651 u69 69),Z4602,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5556,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2318,Z6893,Z2318,Z2318⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3606,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z843 65),Z4898,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,Z5722,Z1851,Z1851⟩,⟨(R (R Z2506 u108 108) u128 128),Z7157,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z3806,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1106,Z5218,Z1106,Z1106⟩,⟨(R u71 Z2010 71),Z5818,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2758,Z7302,Z2758,Z2758⟩⟩,⟨⟨Z550,Z4334,Z550,Z550⟩,⟨(R (R Z1388 u89 89) u95 95),Z5460,(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨Z2180,Z6779,Z2180,Z2180⟩,⟨(R u57 Z2939 57),(R Z7639 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z685,(R Z4682 u114 114),Z685,Z685⟩,⟨Z1706,Z5598,Z1706,Z1706⟩,⟨(R u62 Z2351 62),Z6912,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3651,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z4968,Z958,Z958⟩,⟨Z1905,Z5743,Z1905,Z1905⟩,⟨Z2585,(R Z7193 u95 95),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z428 65),Z3859,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),Z5264,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2055,(R Z5841 u114 114),Z2055,Z2055⟩,⟨(R u62 Z2789 62),Z7437,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z577,Z4450,Z577,Z577⟩,⟨Z1455,Z5481,Z1455,Z1455⟩,⟨Z2232,(R Z6814 u108 108),Z2232,Z2232⟩,⟨(R u57 Z3021 57),(R Z7719 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4777,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u114 114),Z5617,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u126 Z2390 126),(R Z6982 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),(R Z4807 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,Z5623,Z1770,Z1770⟩,⟨Z2401,(R Z7004 u95 95),Z2401,Z2401⟩⟩,⟨⟨Z270,Z3675,Z270,Z270⟩,⟨(R Z968 u84 84),Z4977,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1922 u69 69),Z5753,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2632,Z7199,Z2632,Z2632⟩⟩,⟨⟨Z447,Z3866,Z447,Z447⟩,⟨(R u7 Z1149 7),Z5270,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,Z5850,Z2061,Z2061⟩,⟨(R u126 Z2807 126),(R (R Z7449 u28 28) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z586,Z4462,Z586,Z586⟩,⟨Z1472,(R Z5488 u114 114),Z1472,Z1472⟩,⟨(R Z2239 u108 108),(R (R Z6839 u28 28) u95 95),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R (R Z7737 u28 28) u95 95) u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z785,Z4857,Z785,Z785⟩,⟨Z1814,Z5650,Z1814,Z1814⟩,⟨(R u127 Z2435 127),(R Z7059 u95 95),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3719,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1049,Z5013,Z1049,Z1049⟩,⟨Z1955,Z5772,Z1955,Z1955⟩,⟨(R u52 Z2669 52),Z7243,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z484,Z4010,Z484,Z484⟩,⟨Z1212,Z5294,Z1212,Z1212⟩,⟨Z2081,(R Z6335 u108 108),Z2081,Z2081⟩,⟨(R u127 Z2860 127),Z7495,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z631,Z4538,Z631,Z631⟩,⟨(R Z1578 u63 63),Z5518,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2256,Z6875,Z2256,Z2256⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7819 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z805,(R Z4877 u114 114),Z805,Z805⟩,⟨(R u52 Z1830 52),Z5702,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2477 u64 64),(R Z7124 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z3763,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R Z5042 u114 114),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5799,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z7267,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨Z531,Z4102,Z531,Z531⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5435,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2131,(R Z6744 u108 108),Z2131,Z2131⟩,⟨Z2914,(R (R Z7588 u28 28) u95 95),Z2914,Z2914⟩⟩,⟨⟨Z657,Z4631,Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5566 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2325,Z6898,Z2325,Z2325⟩,Z3319⟩⟩,⟨⟨⟨Z163,Z3615,Z163,Z163⟩,⟨(R Z859 u89 89),Z4926,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5728,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2544 121),Z7173,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3824,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1118,Z5233,Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R Z5824 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2769 u125 125),(R Z7379 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z559,Z4354,Z559,Z559⟩,⟨(R u90 Z1421 90),(R Z5467 u114 114),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6789 u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u57 Z2946 57),Z7681,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z696,Z4702,Z696,Z696⟩,⟨Z1729,Z5603,Z1729,Z1729⟩,⟨(R u62 Z2362 62),(R Z6928 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3445,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),Z4824,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z5630,Z1788,Z1788⟩,⟨Z2406,Z7021,Z2406,Z2406⟩⟩,⟨⟨Z289,Z3690,Z289,Z289⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4985 u114 114),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1927,Z5757,Z1927,Z1927⟩,⟨Z2656,(R Z7211 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z462,Z3875,Z462,Z462⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R Z5857 u114 114),Z2069,Z2069⟩,⟨(R Z2821 u114 114),Z7468,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R Z595 u108 108),Z4482,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),(R Z5495 u114 114),(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,⟨Z2244,(R (R Z6844 u28 28) u108 108),Z2244,Z2244⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7750 u28 28) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z791,(R Z4862 u114 114),Z791,Z791⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨(R u127 Z2441 127),(R Z7073 u95 95),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3735,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1058,Z5019,Z1058,Z1058⟩,⟨Z1963,(R Z5777 u114 114),Z1963,Z1963⟩,⟨(R u52 Z2674 52),(R (R Z7248 u28 28) u95 95),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z493,(R Z4026 u114 114),Z493,Z493⟩,⟨Z1224,(R Z5299 u114 114),Z1224,Z1224⟩,⟨(R u57 Z2089 57),Z6718,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z2868 127),(R Z7508 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z638,Z4562,Z638,Z638⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5536 u114 114),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2260,Z6886,Z2260,Z2260⟩,⟨(R u62 Z3191 62),(R Z7827 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z809,Z4886,Z809,Z809⟩,⟨(R u52 Z1834 52),Z5709,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2484,(R Z7140 u95 95),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z341 7),Z3778,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1093,Z5049,Z1093,Z1093⟩,⟨(R u7 Z1990 7),(R Z5805 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2735,Z7278,Z2735,Z2735⟩⟩,⟨⟨Z541,Z4194,Z541,Z541⟩,⟨(R Z1363 u28 28),Z5447,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2157,(R Z6754 u28 28),Z2157,Z2157⟩,⟨(R Z2928 u128 128),(R Z7608 u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z675,Z4654,Z675,Z675⟩,⟨(R u65 Z1694 65),(R Z5574 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2336,Z6903,Z2336,Z2336⟩,Z3337⟩⟩,⟨⟨⟨Z189,Z3620,Z189,Z189⟩,⟨(R u90 Z907 90),Z4935,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1879,Z5733,Z1879,Z1879⟩,⟨(R u121 Z2551 121),(R Z7179 u95 95),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3833,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),Z5256,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2030,Z5830,Z2030,Z2030⟩,⟨(R u62 Z2774 62),(R Z7407 u108 108),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z569 u28 28),Z4382,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1430,Z5473,Z1430,Z1430⟩,⟨Z2198,Z6801,Z2198,Z2198⟩,⟨(R u121 Z2961 121),(R Z7698 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4742,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,Z5609,Z1743,Z1743⟩,⟨(R u62 Z2368 62),Z6941,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R Z4832 u114 114),Z758,Z758⟩,⟨Z1792,Z5636,Z1792,Z1792⟩,⟨Z2423,Z7040,Z2423,Z2423⟩⟩,⟨⟨(R Z294 u69 69),Z3696,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u20 Z982 20),Z4995,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1936,(R Z5762 u114 114),Z1936,Z1936⟩,⟨(R Z2660 u116 116),(R Z7223 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z473,Z3879,Z473,Z473⟩,⟨(R u20 Z1187 20),Z5282,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2073,Z5866,Z2073,Z2073⟩,⟨(R Z2851 u63 63),Z7474,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z599,Z4494,Z599,Z599⟩,⟨(R u62 Z1515 62),Z5500,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2248,Z6856,Z2248,Z2248⟩,⟨(R u121 Z3060 121),(R (R Z7783 u95 95) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z797,Z4866,Z797,Z797⟩,⟨Z1822,Z5670,Z1822,Z1822⟩,⟨Z2449,(R Z7078 u108 108),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z329 71),Z3750,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1067,(R Z5030 u114 114),Z1067,Z1067⟩,⟨Z1969,Z5786,Z1969,Z1969⟩,⟨(R u52 Z2678 52),(R (R Z7253 u28 28) u108 108),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z515,Z4038,Z515,Z515⟩,⟨(R Z1231 u84 84),Z5307,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2115 121),(R Z6727 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u52 Z2884 52),(R Z7542 u108 108),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z647 u69 69),Z4582,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5546,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2295,Z6890,Z2295,Z2295⟩,⟨(R u126 Z3207 126),(R Z7845 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3594,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z817 1),(R Z4891 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1838 52),Z5715,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7152,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z3801,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1102,Z5212,Z1102,Z1102⟩,⟨(R u7 Z1996 7),Z5812,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2744,(R Z7287 u108 108),Z2744,Z2744⟩⟩,⟨⟨Z546,Z4322,Z546,Z546⟩,⟨Z1376,Z5456,Z1376,Z1376⟩,⟨Z2162,Z6764,Z2162,Z2162⟩,⟨(R u57 Z2936 57),(R Z7623 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z680,(R Z4674 u114 114),Z680,Z680⟩,⟨(R u65 Z1701 65),Z5582,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2345 u125 125),(R Z6908 u95 95),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3645,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z926 20),Z4962,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1898,(R Z5739 u114 114),Z1898,Z1898⟩,⟨Z2566,Z7190,Z2566,Z2566⟩⟩,⟨⟨(R u65 Z418 65),Z3841,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5261,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,(R Z5838 u114 114),Z2047,Z2047⟩,⟨(R u62 Z2783 62),(R Z7424 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z573,Z4414,Z573,Z573⟩,⟨Z1439,Z5477,Z1439,Z1439⟩,⟨Z2226,(R Z6808 u28 28),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7713,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4749,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,Z5613,Z1756,Z1756⟩,⟨(R u126 Z2384 126),(R Z6967 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z777,Z4840,Z777,Z777⟩,⟨Z1799,(R Z5641 u114 114),Z1799,Z1799⟩,⟨Z2429,Z7047,Z2429,Z2429⟩⟩,⟨⟨(R Z298 u69 69),Z3712,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1023,Z5005,Z1023,Z1023⟩,⟨Z1949,(R Z5768 u114 114),Z1949,Z1949⟩,⟨(R Z2664 u116 116),(R Z7234 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u90 Z480 90),Z3990,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u20 Z1199 20),Z5289,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2077,Z6043,Z2077,Z2077⟩,⟨Z2855,(R Z7485 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z625,Z4518,Z625,Z625⟩,⟨Z1558,Z5506,Z1558,Z1558⟩,⟨Z2252,(R Z6865 u108 108),Z2252,Z2252⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z7791 u95 95) u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z801,Z4871,Z801,Z801⟩,⟨(R u52 Z1826 52),(R Z5693 u114 114),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2463,Z7113,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3758,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1074 u69 69),Z5037,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1974,Z5793,Z1974,Z1974⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z7260 u95 95),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨Z520,Z4082,Z520,Z520⟩,⟨(R u57 Z1248 57),Z5427,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z6738 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u52 Z2897 52),Z7572,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z652,Z4603,Z652,Z652⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5557,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2319,Z6894,Z2319,Z2319⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),Z4899,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,Z5723,Z1857,Z1857⟩,⟨Z2507,Z7158,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z365 71),Z3808,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1108,Z5220,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5819,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2761,(R Z7303 u108 108),Z2761,Z2761⟩⟩,⟨⟨Z551,Z4338,Z551,Z551⟩,⟨(R (R Z1389 u89 89) u95 95),Z5462,(R (R Z1389 u89 89) u95 95),(R (R Z1389 u89 89) u95 95)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6780,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u57 Z2940 57),(R Z7646 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z687,(R Z4683 u114 114),Z687,Z687⟩,⟨Z1712,Z5599,Z1712,Z1712⟩,⟨(R u62 Z2354 62),(R Z6913 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3373⟩⟩,⟨⟨⟨Z247,Z3663,Z247,Z247⟩,⟨Z961,Z4969,Z961,Z961⟩,⟨Z1914,Z5745,Z1914,Z1914⟩,⟨Z2613,Z7195,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z431 65),Z3860,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),Z5265,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2056,Z5843,Z2056,Z2056⟩,⟨(R u62 Z2790 62),Z7439,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z578,Z4451,Z578,Z578⟩,⟨Z1461,(R Z5482 u114 114),Z1461,Z1461⟩,⟨Z2233,Z6815,Z2233,Z2233⟩,⟨(R u57 Z3022 57),(R Z7723 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4778 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u114 114),Z5618,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u126 Z2391 126),Z6985,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3437,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z4808,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1771,Z5625,Z1771,Z1771⟩,⟨Z2402,(R (R Z7005 u95 95) u108 108),Z2402,Z2402⟩⟩,⟨⟨Z271,Z3677,Z271,Z271⟩,⟨Z969,Z4980,Z969,Z969⟩,⟨(R Z1923 u69 69),Z5754,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2651,Z7202,Z2651,Z2651⟩⟩,⟨⟨Z453,Z3868,Z453,Z453⟩,⟨(R u71 Z1158 71),(R Z5271 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2062,(R Z5853 u114 114),Z2062,Z2062⟩,⟨(R u126 Z2812 126),(R Z7456 u95 95),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z589,Z4470,Z589,Z589⟩,⟨(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z5489,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125)⟩,⟨(R Z2240 u108 108),(R Z6840 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3046 121),(R Z7741 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z787,Z4859,Z787,Z787⟩,⟨Z1815,Z5656,Z1815,Z1815⟩,⟨(R u127 Z2437 127),Z7063,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3722,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1051,Z5014,Z1051,Z1051⟩,⟨Z1957,(R Z5774 u114 114),Z1957,Z1957⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z7244 u108 108),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u90 Z485 90),Z4014,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1217,Z5295,Z1217,Z1217⟩,⟨Z2082,Z6713,Z2082,Z2082⟩,⟨(R u127 Z2862 127),Z7496,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z632,Z4546,Z632,Z632⟩,⟨(R Z1579 u63 63),Z5519,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2257,(R Z6878 u108 108),Z2257,Z2257⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7822,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z806,Z4881,Z806,Z806⟩,⟨Z1831,Z5703,Z1831,Z1831⟩,⟨(R Z2478 u64 64),Z7127,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3764,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1081,(R Z5043 u114 114),Z1081,Z1081⟩,⟨(R u7 Z1984 7),Z5800,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2719,(R Z7268 u108 108),Z2719,Z2719⟩⟩,⟨⟨Z535,Z4103,Z535,Z535⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5437 u114 114),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2136,Z6750,Z2136,Z2136⟩,⟨Z2920,(R Z7590 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z658,Z4638,Z658,Z658⟩,⟨(R u1 Z1672 1),Z5570,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2330,Z6900,Z2330,Z2330⟩,Z3321⟩⟩,⟨⟨⟨Z182,Z3616,Z182,Z182⟩,⟨Z864,Z4929,Z864,Z864⟩,⟨(R (R Z1869 u108 108) u116 116),Z5729,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2547 121),Z7176,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3825,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1121,(R Z5241 u114 114),Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R Z5825 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2770 u125 125),(R Z7384 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z561,Z4358,Z561,Z561⟩,⟨(R u90 Z1423 90),Z5468,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2189,Z6793,Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R Z7690 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4703,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1735,Z5605,Z1735,Z1735⟩,⟨(R u62 Z2364 62),(R Z6936 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),Z4828,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1789,(R Z5632 u114 114),Z1789,Z1789⟩,⟨Z2408,Z7030,Z2408,Z2408⟩⟩,⟨⟨Z291,Z3691,Z291,Z291⟩,⟨(R u20 Z976 20),Z4986,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1928,Z5758,Z1928,Z1928⟩,⟨Z2657,Z7215,Z2657,Z2657⟩⟩,⟨⟨Z467,Z3876,Z467,Z467⟩,⟨(R u71 Z1171 71),Z5277,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,(R Z5858 u114 114),Z2070,Z2070⟩,⟨Z2825,Z7469,Z2825,Z2825⟩⟩,⟨⟨(R Z596 u108 108),Z4486,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u62 Z1504 62),(R Z5496 u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2245,(R Z6845 u28 28),Z2245,Z2245⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7755 u28 28) u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z794,Z4863,Z794,Z794⟩,⟨Z1819,Z5663,Z1819,Z1819⟩,⟨(R u127 Z2443 127),Z7075,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3737,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1060,Z5026,Z1060,Z1060⟩,⟨Z1965,Z5779,Z1965,Z1965⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z7250 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨Z499,(R Z4027 u114 114),Z499,Z499⟩,⟨Z1228,(R Z5300 u114 114),Z1228,Z1228⟩,⟨(R u57 Z2095 57),Z6720,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z2869 127),Z7515,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z641,(R Z4566 u114 114),Z641,Z641⟩,⟨(R (R Z1629 u28 28) u64 64),Z5537,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2261,Z6887,Z2261,Z2261⟩,⟨(R u62 Z3192 62),Z7836,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨Z810,Z4887,Z810,Z810⟩,⟨(R u52 Z1835 52),Z5710,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2489,(R (R Z7141 u95 95) u108 108),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z342 7),Z3780,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1098,Z5052,Z1098,Z1098⟩,⟨(R u7 Z1992 7),Z5808,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2740,(R Z7279 u108 108),Z2740,Z2740⟩⟩,⟨⟨Z543,Z4206,Z543,Z543⟩,⟨(R Z1364 u28 28),Z5450,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2159,Z6757,Z2159,Z2159⟩,⟨(R (R Z2929 u116 116) u128 128),Z7613,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z676,Z4655,Z676,Z676⟩,⟨(R u65 Z1695 65),(R Z5575 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2339,Z6904,Z2339,Z2339⟩,Z3339⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3635,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z913 u84 84) u114 114),Z4955,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1893,Z5734,Z1893,Z1893⟩,⟨(R Z2556 u114 114),Z7182,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u1 Z392 1),Z3835,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),Z5258,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2041,Z5832,Z2041,Z2041⟩,⟨(R u62 Z2777 62),Z7412,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z570 u28 28),Z4386,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u90 Z1432 90),Z5474,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2207,(R Z6802 u108 108),Z2207,Z2207⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7700 u95 95),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4745 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1749,Z5610,Z1749,Z1749⟩,⟨(R u126 Z2377 126),(R Z6942 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z770,Z4835,Z770,Z770⟩,⟨Z1794,(R Z5638 u114 114),Z1794,Z1794⟩,⟨(R Z2426 u63 63),Z7042,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R Z295 u69 69),Z3707,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u52 (R u20 Z983 20) 52),Z5002,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1937,Z5764,Z1937,Z1937⟩,⟨(R Z2661 u116 116),Z7224,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u90 Z476 90),Z3881,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u20 Z1193 20),Z5283,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2074,Z5869,Z2074,Z2074⟩,⟨Z2852,(R Z7475 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z609,Z4502,Z609,Z609⟩,⟨(R u62 Z1516 62),Z5501,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2249,Z6858,Z2249,Z2249⟩,⟨Z3071,(R (R Z7787 u95 95) u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z798,Z4868,Z798,Z798⟩,⟨Z1823,Z5673,Z1823,Z1823⟩,⟨Z2454,Z7096,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z330 71),Z3754,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1070 u69 69),Z5033,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1971,Z5789,Z1971,Z1971⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z7254 u28 28),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨Z517,Z4042,Z517,Z517⟩,⟨Z1232,Z5308,Z1232,Z1232⟩,⟨(R u121 Z2117 121),Z6731,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u52 Z2885 52),Z7547,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z649 u69 69),Z4590,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1649,Z5549,Z1649,Z1649⟩,⟨Z2310,(R Z6891 u28 28),Z2310,Z2310⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7847,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3595,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),(R Z4892 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,Z5718,Z1845,Z1845⟩,⟨(R Z2504 u128 128),Z7153,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z3803,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,Z5214,Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z5814,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2749,(R Z7297 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z547,Z4326,Z547,Z547⟩,⟨Z1377,(R Z5458 u114 114),Z1377,Z1377⟩,⟨Z2169,Z6772,Z2169,Z2169⟩,⟨(R u57 Z2937 57),(R Z7627 u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z682,(R Z4675 u114 114),Z682,Z682⟩,⟨(R u65 Z1703 65),Z5584,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2346 u125 125),Z6909,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3647,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z928,Z4964,Z928,Z928⟩,⟨Z1902,(R Z5740 u114 114),Z1902,Z1902⟩,⟨(R u52 Z2572 52),Z7191,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u65 Z422 65),Z3854,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R Z5262 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R Z5839 u114 114),Z2052,Z2052⟩,⟨(R u62 Z2786 62),Z7429,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z574,Z4434,Z574,Z574⟩,⟨(R Z1445 u84 84),Z5478,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2228,Z6811,Z2228,Z2228⟩,⟨Z3018,(R Z7714 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z713 7),Z4774,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1759 u114 114),Z5614,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u126 Z2386 126),(R Z6972 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z779,Z4842,Z779,Z779⟩,⟨Z1805,Z5645,Z1805,Z1805⟩,⟨(R u127 Z2430 127),Z7048,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3713,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R Z5006 u114 114),Z1032,Z1032⟩,⟨Z1951,Z5769,Z1951,Z1951⟩,⟨Z2665,(R Z7238 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z481,Z3994,Z481,Z481⟩,⟨(R u20 Z1200 20),Z5290,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2078,Z6269,Z2078,Z2078⟩,⟨(R u127 Z2856 127),Z7489,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z626,(R Z4530 u114 114),Z626,Z626⟩,⟨Z1559,Z5511,Z1559,Z1559⟩,⟨Z2253,Z6866,Z2253,Z2253⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7798,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z802,Z4873,Z802,Z802⟩,⟨Z1827,(R Z5695 u114 114),Z1827,Z1827⟩,⟨Z2469,(R Z7119 u95 95),Z2469,Z2469⟩⟩,⟨⟨Z334,Z3759,Z334,Z334⟩,⟨(R Z1075 u69 69),Z5038,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1975,Z5794,Z1975,Z1975⟩,⟨(R u52 Z2683 52),(R (R Z7261 u95 95) u108 108),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z523,Z4086,Z523,Z523⟩,⟨(R u90 Z1328 90),Z5429,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2125 121),Z6740,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2902 u64 64),(R Z7578 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z653,Z4610,Z653,Z653⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5560 u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2320,Z6895,Z2320,Z2320⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3611,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),Z4901,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5725,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z2509 57),(R Z7159 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z366 71),Z3809,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1109,Z5222,Z1109,Z1109⟩,⟨(R u71 Z2013 71),Z5820,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2764,Z7326,Z2764,Z2764⟩⟩,⟨⟨Z553,(R Z4346 u114 114),Z553,Z553⟩,⟨(R (R Z1390 u89 89) u95 95),Z5464,(R (R Z1390 u89 89) u95 95),(R (R Z1390 u89 89) u95 95)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6782,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u57 Z2941 57),(R (R Z7648 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z689,(R Z4686 u114 114),Z689,Z689⟩,⟨Z1723,Z5600,Z1723,Z1723⟩,⟨(R u62 Z2356 62),(R Z6923 u95 95),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3375⟩⟩,⟨⟨⟨Z267,Z3665,Z267,Z267⟩,⟨(R Z964 u84 84),Z4971,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1919 u69 69),Z5747,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u52 Z2619 52),Z7196,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R Z436 u89 89),Z3861,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2057,Z5844,Z2057,Z2057⟩,⟨(R u62 Z2792 62),(R Z7440 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z580,Z4457,Z580,Z580⟩,⟨Z1464,Z5483,Z1464,Z1464⟩,⟨(R Z2236 u108 108),(R Z6829 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3032 57),Z7726,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4782,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1763 u114 114),(R Z5619 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z2393 126),Z6987,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34245 ok34245)
